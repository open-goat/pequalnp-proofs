import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123648__k11.Library

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := ((((0xffff <<< 64) ||| 0xffffffffffffffff) <<< 64) ||| 0xffffffffffffffff)

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := ((((0x10 <<< 64) ||| 0x100100100100100) <<< 64) ||| 0x1001001001001001)

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem allMenuNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      (dagTrace mask stock fuel forest) moves links sample tags i) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerMenuDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    {menus : Nat → List (Nat × List Nat × Nat × Nat)}
    (subset : ∀ i v, v ∈ menus i → v ∈ bounds)
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (menus i))
      count (dagTrace mask stock fuel forest) moves links sample tags i) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have menuOpen (i : Nat) (s : (Nat × List Nat × List (Nat × Nat × Nat))) (v : WordViable mask goal s) :
      dagKnownCloses goal (menus i) s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound (fun b hb => known b (subset i b hb))
      (fun b hb => submasks b (subset i b hb)) v
  have finish := allMenuNodes maskBounds goalMask chartOK menuOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

end PEqualNP.Outside.V_meta_123648__k11.Library

namespace PEqualNP.Outside.V_meta_123648__k11.Certificate

open PEqualNP.Outside.V_meta_123648__k11.Library

abbrev LimbBank := Array (Array Nat)

def atLimb (bank : LimbBank) (i : Nat) : Nat :=
  (bank.getD (i/64) #[]).getD (i%64) 0

def limbRead (bank : LimbBank) (width index : Nat) : Nat :=
  let bit := width * index
  let slot := bit / 64
  let shift := bit % 64
  let low := atLimb bank slot
  let high := atLimb bank (slot+1)
  ((low >>> shift) ||| (high <<< (64-shift))) &&& ((1 <<< width)-1)

def limbLinks (index data : LimbBank) (indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat)
    (parent token : Nat) : Option (Nat × Nat) :=
  let entry := limbRead index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits)-1)
  let first := entry >>> sizeBits
  let width := tokenBits+destinationBits+autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := limbRead data width mid
        let key := code &&& ((1 <<< tokenBits)-1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits)-1),
            code >>> (tokenBits+destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) first (first+size)

abbrev CellMove := List (List (Nat × Nat) × List (Nat × Nat))
abbrev CertifiedMove := CellMove × (Fin 25 → Fin 25) × (Fin 25 → Fin 25)

def permutationMove (forward backward : Nat) (left right : List (Nat × Nat)) : CertifiedMove :=
  ([(left,right)], fun i => Fin.ofNat 25 (unpack backward 5 i.val),
    fun i => Fin.ofNat 25 (unpack forward 5 i.val))

structure SearchCertificate where
  mask : Nat
  roots : List Nat
  fuel : Nat
  count : Nat
  parentWidth : Nat
  tokenWidth : Nat
  indexWidth : Nat
  sizeWidth : Nat
  forest : LimbBank
  linkOffsets : LimbBank
  linkEntries : LimbBank
  sampleWidth : Nat
  samplePairs : Nat
  positiveTags : Nat
  negativeTags : Nat
  autoWidth : Nat
  symmetries : List CertifiedMove

def resultWord (d : SearchCertificate) := 9706659 &&& d.mask

def cutFact (d : SearchCertificate) : Nat × List Nat × Nat × Nat :=
  (d.mask,d.roots,d.fuel+1,resultWord d)

def trail (d : SearchCertificate) (i : Nat) : Nat × Nat :=
  let entry := limbRead d.forest (d.parentWidth+d.tokenWidth) i
  (entry &&& ((1 <<< d.parentWidth)-1), entry >>> d.parentWidth)

def nodeStates (d : SearchCertificate) := dagTrace d.mask d.roots d.fuel (trail d)

def edgeLinks (d : SearchCertificate) :=
  limbLinks d.linkOffsets d.linkEntries d.indexWidth d.sizeWidth d.tokenWidth
    d.parentWidth d.autoWidth (d.sizeWidth+1)

def nodeTags (d : SearchCertificate) :=
  dagTraceTags d.mask d.sampleWidth (dagTagBases d.roots d.positiveTags d.negativeTags
    d.sampleWidth) d.fuel (trail d)

def nodeMoves (d : SearchCertificate) := dagMoves d.symmetries

def selectedChart (d : SearchCertificate) : Option ({ rows : List Nat // rows.length = 24 }) :=
  if d.mask = 33554431 then some ⟨[0, 1, 5, 7, 10, 11, 12, 18, 20, 23, 0, 0, 2, 3, 6, 8, 9, 14, 15, 16, 17, 21, 22, 24], rfl⟩ else
  if d.mask = 16236015 then some ⟨[0, 1, 5, 7, 10, 11, 12, 18, 20, 23, 0, 0, 2, 3, 6, 8, 13, 15, 16, 17, 21, 22, 2, 2], rfl⟩ else
  if d.mask = 16220655 then some ⟨[0, 1, 5, 7, 18, 20, 23, 0, 0, 0, 0, 0, 2, 3, 6, 8, 15, 16, 17, 21, 22, 2, 2, 2], rfl⟩ else
  if d.mask = 16235535 then some ⟨[0, 1, 10, 11, 12, 18, 20, 23, 0, 0, 0, 0, 2, 3, 13, 15, 16, 17, 21, 22, 2, 2, 2, 2], rfl⟩ else
  none

set_option maxRecDepth 100000 in
def menuIndex0 : LimbBank := #[#[0x140801018080200,0x4180b05024100703,0x81309044200f0703,0xb0d06430170b0542,0x8803e0d0f074381,0x9446231208c46221,0x5429118a04627130,0x31180bc5c2d160ac,0x190d05832198c864,0x8ec74391c0dc6c35,0x882401f8f87a3c1a,0x6472311488431610,0xc2192c9447249208,0x790c9c470710c9a4,0x50a6522894098442,0xb45921960ae562a9,0x5f29978a65d2e16c,0x32990c6623098086,0x9b0d66a349a0ce66,0xa66f2190c866e36,0x44e3890c864e299c,0x73b1d4e8732194ce,0xf1f4f87b3d1e4f07,0xc86824090d007f3,0x86534214c864321a,0x8443a190a4e2610c,0x46a31168a4490d10,0xa51269248a411e8e,0xd2e88422592a5321,0x67a4d26530194210,0x15027d3c9d4e26ca,0xfa994aa45190d44a,0xad56aa102a550a70,0x62b057aad5cad562,0x43112d96ab459ac9,0x5c2e486b85b90d68,0xaf97abc5da217434,0x523461b0982c05f,0x2c8638e58c4362b1,0xc65b2888c8150e59,0xa0d59ece190c99ac,0x4da437688d464d01,0xb2d86bb59aad4593,0x346e2e862c16db69,0x6f21086dd6c10db8,0xb8088436fb1068df,0xc88e3218b872e270,0x8c17230582447010,0x61c8e5ca3960b046,0x88c5d43474ba1cee,0xc462ed1a3b1d6301,0xe02e220e5dee2770,0xf421bcdb4f21fbc5,0x1931086f621bd582,0x90c64341a0b06443,0x1f6fa7c8ddf0f71a,0x501803fdfcfd1abf,0x3838b20d058240e0,0x4c206443620d0644,0xd06843160d058348,0x90a218d486c4218,0x378638c890885bed,0x88902210f86c3a1a,0x8ee283a89bea2434],#[0x6310d8b9122c448a,0x11f8f476391b8d46,0x32190c8718908b24,0x190c86432190c864,0xc88432190c86432,0x8722219108644221,0x439190c94432190c,0x2610c86432711c86,0x10c86432190c8643,0xc87252610e48435d,0x7262210c88432190,0x72191c86432190c8,0x412090432190c864,0xa098439390d74482,0x524821920864321c,0x43219288e472190e,0x2190c86432210c86,0x90c90432190e5443,0xa4944211c86ba21,0xc444210c864721a1,0x2413c86432410c9,0x191e545021838a05,0xe5b2c9590d74522,0x86432190c8643219,0x8421cc0872f29cb8,0x9a14e67322190e62,0x90c86532190c864e,0xc86762194ced3521,0x6889b21486534210,0xb9d4e67137219408,0x1cfe7d3d9e4e4893,0xc9c50a010c86432,0x8643285089d41219,0x432610c874321910,0xa22149c4c2190c98,0x90c864321d148643,0xc867aa310c864321,0xc8529a1086432190,0xa2190c86434410c9,0x190c87472190c86b,0xe90432190c86432,0x1a432190c8643261,0x4a2190c864328526,0x4410c864321d2d11,0x90c864321c248643,0xc86434290c868421,0x74fa748d1f4da610,0x1a810c8643a690c8,0x190c86435190e475,0x8d08844b10c86432,0x46435190d30a321a,0x4352d4886435190d,0x2190d5153218d086,0x90c87542190ea843,0xeac432190eaa4321,0x434acabab0434255,0xe2190c69572190d7,0x190c8684ad10c86a,0xe886437990c86b22,0x74345d10c864321a,0x4321d6d883421a21,0x60b08695c4221182,0x90ebc341a10c875d,0xc8643a510d884321],#[0x443af90c863421d7,0x71a586c0fa1cbe9f,0x991190fa2190ec4c,0x4c88fa22592c6446,0xcc341a5948844b23,0xcb1a5a6d1672190e,0x1a10c876a218d086,0x34c68341a0d2d634,0xada43b75b5a634b6,0x57021aea956f5d2e,0x2aadc574ba5d2c97,0x190ee6345d2e9757,0xee634420d06a322,0x8977bb3e2eb74219,0x7bbd5b5fd79bc2c8,0xbf36db4d96c5f6f9,0x5fc86341a0c90843,0xf0234c00d0870984,0x8d06810c68342190,0x3c110c87812190c6,0x20d08644b260d644,0xd2db8521db48643c,0x11862191164b2220,0x8a956250988c3d92,0x422110843c5dedb7,0x90c8643c6b071843,0x29443622e8864321,0x68421b65b043623e,0x821a131043c72108,0x1b10684321e3d08f,0x10884321d2886432,0xf5902210c8644221,0x92aa90c890d21e45,0xca64c86448690c89,0x90df595219108644,0xf2c448690c884471,0x63460a1108a32265,0x47d3eb3084422108,0x2211824321911088,0x65f4844221086344,0x888486be8879a86e,0xed21e6c86434210c,0x21db4864421bb486,0x90f3ac12190f3844,0xf3a34218d33c3121,0x5a0ca8d33eeb2190,0x3d23ff47a2d0911f,0x3bcdb523d3696da4,0xa086c11a0c48643d,0x5434d4bb487091a6,0xed7690c68342190f,0xd590c879d2190d82,0x90c8644cbeb08884,0xeda43d72121c43d6,0x9af2191088447d38,0x3c53ce3e43d8ec06,0x20d0864321ecadaf,0x1087b3218d210434,0x8643844a88634952,0x431a10c864321d28,0x2190c864321c1c68,0x10e54ff5d10f6843,0xc68432190c684326,0xa43a3ed61a341a10],#[0x421a136d4a21d2a1,0x19128f15626e36e8,0xe54ff2610c86432,0x86431a0d08643261,0x4321aea0e4321ae8,0x21d288643620d086,0xca886431a10c8634,0x486431a10c684321,0xa34226e5f68421c3,0x386c361aa351eea1,0x790d0988c790d084,0x84684321bfc8715c,0x86432190c86431a2,0x432190c86432190c,0x2190c86432190c86,0x90c86432190c8643,0xc86432190c864321,0x6432190c86432190,0x32190c88432190c8,0x190c86432210c864,0xc9c4721c8c864a2,0x86432190c864c219,0x432190c86432190c,0x2190c86432190c86,0x90c86432190c8643,0xc86432190c864321,0x6432190c86432190,0x42190c872a2190c8,0x190c86432190d744,0xc88432190c86432,0x86ba2190c8643951,0x432190c86432190c,0x2190c86432190c86,0x90f7648241209048,0xb78432190d744321,0x6432190c864321ae,0x32190c86432190c8,0xe90c86ba2410c904,0xc86432190c8643d,0x74432190c8648241,0x432190c86432190d,0x2410c86432190c86,0x90d0884421209043,0x86432190c864321,0x6432190c86432412,0x32190c86432190c8,0x190c9dbf2190f7c4,0xc86432190c86432,0x86432190c8643219,0x4e2190c86432190c,0x2190c86434410c86,0x10c864321a148643,0x86432710c864327,0x6432193898432613,0x32190c864e4290c8,0x190c86432190c864,0xc86432190c86432,0x86432190c8643869,0x432190c86432190c,0x1a10c864351c8ea2,0x90c86432190c8643,0xc86432190c864321,0x6432190d74432190,0x42190d74432190c8],#[0x190c68432190d743,0x2886432190c86432,0x803442210864321d,0x4321b0486432190f,0x2190c86432190d08,0x90c86432190c8643,0xc68432190c863421,0x843e090df4fa2190,0x32190c69c22190c6,0x190c86341a10c864,0xc86341a11088442,0x86432190c8643219,0xc12190c8643e210f,0x8471486432190c86,0x90c87c62190c8643,0x182432190c863421,0x8342190c864321be,0x421f1c86432190c6,0x18d086432190c864,0x1086432190c68432,0x86432190c87c8219,0x432190d74432190c,0x2190eaa432190c86,0x90c86f321bcc872a,0xc86432190d744321,0x6ba2190c87552190,0x3953cc86437990c8,0xa10c86432190c864,0xc8643e48d086431,0x68432190c8643421,0x4c21caadaba2190f,0x21db48643218d086,0x90c86432190c6834,0x88b22190c864321,0xa4c2190c86432191,0x3b690c864c21caad,0x1aeb944321ae8864,0xc68344210c86432,0x86342190c8643219,0x439510c86431a10c,0x2190c68431a10c86,0x91164432190c8643,0xc86432190c864321,0x643b690c86432190,0x34210c8643265b48,0x18d086841a10d084,0xc86344210c86432,0x84c2190c8643219,0x442210c864c42131,0x2190c88432190c86,0xd5486442190c8644,0x48644aa9121a43aa,0x8a35191086442243,0x321a1108432190d0,0x190d084342211084,0xc876d2190c86432,0x8643b6db48644219,0xed2190c86432190c,0x2191086432190c86,0x90c876d2190c8643,0xc86432190d0843b6,0x64321f2c86431a10,0x42190c86432190c8,0x190c86ff2190c87b],#[0xeda432190c68432,0x843aad5486341a1,0x552243486434210d,0x2610c86432190c89,0x90c86432190c86ff,0xd7443b6db4864321,0x6432190d75cc2190,0x42190c86c11a10c8,0x190c68ed2190c868,0xc68432190c86432,0x1a432190c86431a1,0xa321a8c864322112,0x21bfc86842190d08,0x90c8643b690eda43,0xc86439510e544321,0x643aa90c86432190,0x32190c86431a0d08,0xa0d086432190c864,0xc86432190c86431,0x86432190c8643219,0x432190c86432190c,0x2190c86432190c86,0x90c86432190c8643,0xc86432190c864321,0x6432190c86432190,0x32192086432190c8,0x190c8643e690e124,0xf78432190c86432,0x86432190c8643219,0x432190c86482190c,0x2190c86432190c86,0x90c9c432190c9043,0xc86432190c864321,0x6432190c86432190,0x32190c86432190c8,0x190c86432190c864,0xc86432190c86432,0x86432190c8643219,0x432190c86432190c,0x2190c86432190c86,0x90c86432190c8643,0xc86432190c864321,0x6432190c86432190,0x32190c86432190c8,0x190c86432190c864,0xc86432190c86432,0x86432190c8643219,0x432190c8643b690c,0x2190c864321db486,0x4321ecc8643]]
set_option maxRecDepth 100000 in
def menuData0 : LimbBank := #[#[0xd245890,0xd242890,0x87210,0x182222,0x275d67c7161,0x3ce547161,0x349150853,0xd97587150,0xf387150,0x5d6262150,0x5d6462150,0xe345050,0x17381150,0xf38d890,0x113ce,0x3ce245890,0xf2c1150,0x2215a,0xda89cd89a,0x2453ce,0x38d896,0x349890,0x349401093,0xf392890,0xf2c1490,0x9076,0xd076,0xf382,0x38d8a9,0x90e352050,0x2890,0x7c7188,0x1a547188,0x1a147090,0x7188,0x7408,0xa408,0x28b408,0x81a176,0x236,0x4216,0x1729f888,0x44f295888,0x111850a2,0xa888,0x172901c8,0x203ca1c8,0x44fb47,0x80f1850a2,0x3ca1c8,0x5ca888,0x1880a2,0xa,0x3ca888,0xf2ca888,0x28c888,0xc8e2,0x113ca,0x811168,0x228,0x419,0x2c5888,0x906222,0x118e2],#[0xb57,0x1217,0x3c244a,0x0,0x11,0x349421093,0x113421e1,0xd,0x1a,0x1a3421d0,0x91c6,0x442890,0x5,0x381090,0x9,0x691,0xe,0xe349890,0x8,0x3ce,0x9d759f7a2161,0x9d77d3845,0x275d67e1153,0x9d67c7161,0x27587845,0xf395507161,0xf553845,0x3ce547146,0x3ce561,0xf381553,0xf2d5161,0xeb014c5,0x349153890,0x365904c5,0x3904c5,0x5894014c5,0x5914014c5,0x390845,0x540d053,0x44e,0x389401153,0x2d0845,0x40115a,0x36a2740d05a,0x914e,0x40d056,0xd250053,0x3ce150,0x3cb150,0x5d6,0x5d13a2150,0x5e81a2,0xf385050,0x5cb050,0x1d,0x74e305050,0xa05450,0xa0d450,0x38f,0x5ce050,0x1e,0x7450e2,0xb144,0xd857],#[0xd050,0xf381150,0x113c7,0x17468,0xf,0x2c5,0xc2c1150,0x5860,0xb,0xc896,0xf896,0x3494c1090,0xe401493,0x2d04a1,0x10267,0x10367,0x382,0x40d069,0x401093,0x240d053,0x3ce050,0xc2c1090,0xe8,0x74f24b050,0x3a8,0x38d076,0x3ce076,0xf8a9,0xd8a9,0x2a91c1a2,0x75c,0x7647120e2,0x2050,0x705,0xa9cb90,0x1c,0x1f787188,0x6d67c7188,0x29f4c8,0x15507188,0x68e547188,0x68a2d5188,0x81b207402,0x5c7188,0x5ca188,0x3ca4c8,0x6cf,0x3c7188,0x68f28b188,0x28c4c8,0x80f,0x1a3c7188,0x3097,0x7090,0x3c6,0x3c4,0xa210,0x408,0x7,0x30b408,0x68a176,0x81a236,0x5b6,0xa96],#[0x5ca41f1c8,0x3ca,0x94f29f1c8,0x29f888,0x5ca,0x1729f048,0xf2951c8,0x44f2951c8,0x44f295048,0x113cb295048,0x9572901c8,0x8113ca1c8,0x44f1ed,0x9603c8087,0x7d11850a2,0x5ca048,0x94f,0x44f2ca048,0xc1ed,0x44a,0x113ca888,0x199,0x111a4222,0x111ed,0x1097,0x3c2,0x190a2,0x3e1,0xa048,0xf282,0x10,0x1740a1c8,0x2028f108,0x80f2ca1c8,0x2028c1c8,0x30a,0x44f12d,0x3ccb47,0x84f119,0x445,0x84f810,0x151,0x9594480a2,0x3ca108,0xa1c8,0x25,0x80f2ca108,0x3cc8c7,0xf419,0x80f1a4222,0x642,0x4,0x297108,0x2aa108,0x2a3,0x1d2d70a2,0x4a,0x74c12d,0x44f,0x2044a168,0xa228,0xa170a2,0xa147,0x119],#[0x762,0xb4a,0x55e2,0x1112d,0x1786a,0x5c806a,0xf091,0x888,0x281,0x6,0x30b888,0x2d3ca888,0x80a168,0xc,0xc119,0x305,0xc1a2,0x3c5,0x28f,0x811228,0x5228,0x5e8,0x3d9,0x2c2057,0xa9c922,0x8281,0x1c281,0x111a2,0x2a857,0xa88057,0x3d1,0x24119,0x22,0x1c04a,0x349053402,0x2,0x21e1,0x110a1,0x11361,0x21d0,0x1a090,0x1a350,0x1,0x9d77d3405,0x277d3845,0x9d3845,0xf394561,0xeb14162,0xf553185,0xb13045,0x3ce546,0x3ce553,0x3ac153,0x1d3cb561,0xb0b161,0xd93405,0x13405,0x94d0045,0x114d0045,0x5353401,0x4d0445,0x36a27353411,0x245,0x94d004d],#[0xb405,0x16,0x11390161,0x468,0x10151,0x10056,0xe310,0x28,0x2c5050,0x28821,0x17,0x857,0x4d0052,0x427,0x4c1402,0x2353401,0x103a7,0x27,0x6d629f1c8,0xb286548,0x1b,0x20,0x5ca206,0x3ca213,0xf0c8,0x5ca210,0x30b0c8,0x1740a7c8,0x2529f1c8,0x253ca7c5,0x1f048,0x3ca548,0x113ca548,0x44f2ca548,0x113ca545,0x2d44f295048,0x11281,0x95740a1c8,0x255ca4c5,0x2044a3c8,0x8112cf288,0x1130a1c8,0x2044a3c5,0x113ed,0xcb47,0x19,0x113e1,0x202045c2,0x947,0x807,0x2580812a,0x5ca045,0x3ca048,0x757081,0x28c048,0x1d32d,0x113ca048,0x457042,0x741,0x141,0x5d1162,0x46d,0xf888,0x5ca885],#[0x3ca222,0x3ca045,0x2cc048,0xb513ca045,0x28c045,0x321,0xa9346e,0x461,0x2a057,0x919,0x662,0x2a46e,0x297048,0x2aa048,0xa8a,0x2a,0x80c108,0x203ca108,0x203ca,0xb603ca1c8,0x20281,0x2028c108,0x1c3ca,0x80a,0x3cc12d,0x3cc,0x84f304,0x19448042,0x25651201,0x3ca105,0xa207,0x74f084,0x1d3cc090,0x203ca215,0x80f087,0x288,0x744,0x80f162,0x11090,0x1c8,0x3ca885,0xa222,0xa105,0x2cc108,0xb603ca105,0x2028c105,0xf310,0x70f922,0x70a,0x450,0x70f087,0x23,0x285,0x828,0x1706a,0x2044a228,0x2044a,0x20291,0x20168,0x1c6,0x24,0x690,0xb2b045,0x2c4c5],#[0x256c5,0x113ca215,0xb513ca545,0x11302,0x2044f288,0xb6044a3c5,0x44c285,0x32d,0x84c,0xf141,0xf885,0x144,0x885,0x906]]
set_option maxRecDepth 100000 in
def menuIndex1 : LimbBank := #[#[0x8180a04018080200,0x81a0c05828120803,0x4110984822100783,0x90c05c2c150a0482,0xf8783a1c0a86c341,0x94482311084401f0,0x5420110a45027130,0x30178a45c2d160ac,0x1a8d06629188c862,0xec743a1c8e06e36,0xc803f1f0f4783a1d,0x82c218fc842f208f,0xa249208e461b9148,0x592c9c4d2612c384,0x50a65228940964f2,0xb4592c15cac55289,0x5f2e170bc5d2e16c,0x3218cb8622e184c0,0x9a4d0641619ccc65,0xc58630e98cd44231,0x66d361ac8464320f,0x3391c4e06f37120d,0xc940f0773b1d4e87,0xbc522f3d990d67a3,0xfc2c3e998f866358,0x64410a90280209fc,0x1f8c50a2a2121106,0x1910c643218cda2a,0xd14411fa25108742,0xe8c198fc7e8b208f,0xf468482412472347,0x190824901f8e4468,0xac2a1549a4824911,0xda9627255286b0f9,0x9c4da68d6994c25c,0x4fa386a6b4f1413a,0x9ad422350055286b,0xc7e6b3228c46a211,0xaa41f88c843f1f9a,0x5552a550a71fa994,0x90fc7e3f56ab1561,0xb47e2a150fc7eae0,0x12b258ac07e2e579,0x42160fc7eb3341a1,0x318b9683f210fc7e,0x1916c3f1fad4d03f,0xd6e63318a4524244,0xe3f1f9087eb83218,0x7472ed74b91f8a47,0xd0e95cbd1c235783,0xfc7ebd5fa34aebe1,0xc6411fb007e3f1f8,0x3f1f8fc7e421f908,0x370fc7e6e35b047e,0xfd886b35b0986c2,0xd8e53263198a4e57,0x24e280fc96c82b95,0xb628fcae4d650fd9,0x7b199ccd6612d98c,0x3096576823198516,0xa6cc6914ca24c68b,0xd86bb59aa582c351,0x65b35b6da35b649c,0x180bc3f2f375b83f],#[0xc8641f98c7e3f6f,0x8a1fb7c7e3f3219,0xf70990c8423198dc,0x10b0cc661f8fc7e3,0xfcda1d318fcd6637,0x7e64320fc7e42208,0x63320fc7e3f211a0,0x3218c843f1f8fc7e,0x8fc7e3f31a247e64,0xc83f320b0c83f31,0xe6e1c0fc3a6b0e99,0x52b8fdc871718fc7,0xaba1ce507331496e,0xad12297515c54e93,0x7eed1fbb05e6817b,0xc544990526b1f8a4,0x178a85e3f331a0c6,0x99058ee1f8fc523f,0xc823f323bc82681f,0x42a15104823f320f,0x81f8fc543f210a85,0x219110f1343c1e08,0xfd18f21f8fcc8643,0xe864798fcc888150,0x3f1f8fd086834221,0x7a9918a63150fc54,0x9087e3f1fb147e64,0x4542a150fc7e3f1f,0x28834190c8641f90,0xf320fc7e411f8fc8,0xf8fcfc3f1f8fc7e3,0xfc7e8a1fa287e3f1,0x7e3f6d0fc7e3f1f8,0x424a8fdec8e09238,0x358547e3f3f3dd2a,0x368dac51f9ac7e6b,0xd125044145f23f7c,0xe3f359ac7e3f7d1a,0xf1f8fc7e3f1f8fc7,0xf8fc7e3f1f8fc7e3,0xa8d62c368fc7e2a1,0x7e3f1f9a07e3f7d8,0x6d1f8fdf83f1f9a0,0x1f8fc7e3f1f8fcd6,0x8a4d63f170fc7e3f,0xc7e63210fc583f1f,0xad05d0fc7e3f1f8f,0xf1f8fd1cbc680d1f,0xf908843f208fc7e3,0x5d8ac9648fc7e3f1,0x8afe1fb419ac51f9,0xc5680fc7e57680fd,0x1f8fdfe3f658fc7e,0xbfc7e3f1f8fc7ecb,0xc7ecc6b0fdfc3f1f,0xe3f321907e3f1f8f,0xf1f8fc7e421f8fc7,0xf9907e421f8fc7e3,0xfcc842318fc7e631,0x7e891f8fc7e3f1f8,0x641f8fc7e3f1f8fc,0x1fb419ac5681907e,0x8fc7e3f629098a3f,0xd126b1fc007e2f1f],#[0xe3f1798c7e3f628f,0xf160bd8a68340fc7,0xf8fc826480904d63,0xfc7e3f150fc7e411,0x7e3f1f8fc543f1f8,0x3f1f8fc7e3f32190,0x1f992043f62a207e,0x8fc7e3f1f8fd10c5,0xc7e3f320fc7e3f1f,0x8c5150fc7e681f8f,0xf1f8fc7e3f1f8fcc,0xf8fc7e3f1f8fc7e3,0xfc7e3f470fc7e3f1,0x7e3f1f8fc7e3f1f8,0x3f1f8fc7e3f1f8fc,0x1f8fc7e3f1f8fc7e,0x8fc823f1f8fc7e42,0xc7ec51f8fc7e3f20,0x1f8fc7e3f1f8f]]
set_option maxRecDepth 100000 in
def menuData1 : LimbBank := #[#[0x39b38,0xd39859,0x6a738,0x18b52738,0x38b31,0x30c92,0x2d538b31,0xd39052,0x3892,0x3852,0x2cd39052,0x68b31,0x40c92,0x2d568b31,0x18b50b31,0x18a48c92,0x20a51,0x213,0x193,0x388b3,0xd4c54,0x2c54,0x4ed4,0x163b4d9,0x72cf4,0x99c54,0x169a854,0xd59054,0x5b459,0x16a,0x59c54,0xc54,0x1a6904a,0x1ccb,0x5b493,0x54,0xa4d3a,0xa4e0f,0x105b498,0xa2e0f,0xc5b738,0x18b,0x15,0x1562f38,0x7,0x145a859,0xe6,0x2d5,0x18b52498,0x9,0x2738,0x1c82,0x146,0x166,0x1c52,0x19a,0x58b,0xda,0x234,0x874,0x3834,0xb9879,0x4c74,0x0],#[0x2d579f12,0x1,0x6,0x5ab079f38,0x5882c,0x1882c,0x349a,0x161,0x6902b,0x1ab3c859,0x82c,0x20e,0x298e,0x28d2,0xae,0xa048e,0x114,0x1d4,0x18e,0x29d4,0x32e,0xc8e,0x488e,0x34,0x2ce,0xb2912,0x50ae,0x28ae,0x144e,0xb144e,0x4e,0xc4e,0x34e,0x2b4e,0x113,0x16,0xa,0x2cd52052,0xd,0x5a0a41c92,0xc,0x51052,0x1659052,0xb,0x59ab3cb22,0x8,0x9a,0x338,0x3738,0x11a,0xca8,0xd16,0x82091,0xe08,0x3a08,0xd10,0x71068,0xf28,0x3355d851,0x1659051,0x16ab738,0x18b51052,0x141,0x18b54898],#[0x6b38,0x314b,0xd3072,0xc26872,0x18a,0x1cc52491,0x55239,0xc54891,0x4,0x5,0x2,0x41,0x3,0xb3,0x13,0x28e6,0x68b3,0x2a3,0xd5a74,0x4c34,0x2d4,0x353,0x9a0f4,0x165c1a4,0xb2d14,0x43579,0x5974,0x3967,0x2d06,0x6ac93,0x3974,0x165a854,0xb0c54,0x5904a,0x83,0x145,0x93,0xa4dfa,0x4dfa,0xb5070,0x5218,0x1850,0xc4,0x2c98,0x62e0f,0x185,0x1a,0x155a183,0x1562c45,0x2a5,0x30b8,0x106,0x2a8b,0x30a2,0xe4,0x1882,0x20b,0x68e1,0x4cfa,0x9b02b,0x1e1,0x74,0x3c74,0xcf],#[0x2d583d91,0x5c84c,0x2c9a,0x117a,0x484c,0xe,0x2a8e,0x62a4e,0x2a81,0x314e,0x3954,0x24e,0x8e,0x28e,0xc34,0x106e,0x14,0x49d4,0x4954,0x124e,0x254,0x40ae,0x10,0x5a0e,0x10ae,0x281,0x174,0x296e,0x286e,0x584e,0x291a,0x2052,0x1652022,0x2cd52242,0x5a0b52092,0x391a,0x3868,0x5091,0x5070,0x70c88,0x208,0x3910,0x6716ab161,0x32e62c41,0x16c,0xcd6d8,0x5b341,0xc51242,0xf,0xf66a43,0xe62891,0x66872,0x66a43,0xe55064,0xd6,0x2c5,0x1c4,0x168,0x10b,0x62d03,0x1eb,0x27a,0x154,0x14e],#[0xce2d5,0x153,0x73143]]
set_option maxRecDepth 100000 in
def menuIndex2 : LimbBank := #[#[0x8180a04018080200,0x81a0c05828120803,0xa140984822100783,0xc0d86832180b8582,0x188842200f8783a1,0xa85228138984a241,0x5e2e1680c4c2c158,0x361a8d06632188c0,0x1e8f0763a1c8e06e,0x9088240200707e3e,0xc9248239188a4421,0x4f27134984b2502,0x72b154a85329144a,0xe890b85b2d164b05,0x78c66230980be5e2,0xd26833998ca48321,0x70379b8da6c359a8,0x1f1d4e857399c8e2,0x9ecf4793c1e0ee76,0x5007f3f1f4f85f21,0x8864295d08834120,0xc2b22d14894421c6,0x9245208f47234348,0x612e964925528934,0x3a4a4e26ca49a4ca,0x9751285409f2b279,0x5328d4a905228d42,0x2ad54a9540d4aca7,0xd64b1582bd5cad56,0x6975195ca41f5987,0x85bad96ab41a95d6,0xf2f578bb132e972b,0xd78c257b0580bf5,0x16c8639598cc5623,0x8b0f8d516a350a8d,0x1a33598cb6528592,0x34da4a468b419ece,0x1aca31a28daaa36a,0x68b45a2db0d7508d,0x36da8c6aa36d3654,0x18d546a31a8d548a,0xd46a3551b71b8355,0xbe562bb79bc576e8,0xa32b385c0a32b949,0x7238d46e22ba8d46,0x3a5d0e77335942e5,0xd065205bad3c0b75,0xc5276a8ca4a37628,0x351958aef077bb8a,0x9a9546f278a4146a,0x5946a32b959e8b57,0xa6a351a8d4656519,0xa32b28d465351a8c,0x29148ae5351a8d46,0x9d1f0f77b3d546a3,0x116fd7e321f6fa7c,0x70280c01fefe7029,0x54594cd50450ace0,0x542610568399e0d0,0x8ca6a34f42ca6678,0x210f874354253862,0xa32414d046889446,0x51c5a2b143444df4,0x28546a381a911717],#[0xe32a33694d468b8c,0x68b50c7236f38d28,0x429a8d46a350a854,0x24823f1e6e47548a,0x84e1038194d46a45,0x46a351a8e472251c,0x561a49a4a572b491,0x2bc9d16572bb8546,0x95c912a7cca54328,0x142575195d209095,0x283874c25f2e96cb,0x31a22e66a351cca6,0xba8d168b51cd668a,0x8d46a32b28d46342,0x473751a8d46b39b2,0xa351a8cac5651a8d,0x2b15a70a29937146,0xce520572b28caea3,0xdf2f948291469029,0x6b39d2cd66a350ac,0xb2bbcde6a34f2cd1,0xe278a6a34f28d3d3,0x78a6a351a7a7d3d9,0x3c5751a8d429e9fa,0xa32b28dc0a3a0291,0x2b28d46a351a8546,0xa8d46a351a8d46a3,0xd46a35195946a351,0x6a351a8d46a351a8,0x15228d485651a8d4,0x98d546a351a846b4,0x8d46a35228d46b35,0x868b7fd0946a351a,0x8b45d15474457a8e,0x51d19468b51a8516,0xa8d463551a8d46a3,0xd46a351a8d46a351,0x6a351a8d66a351a8,0xb50a8caea351a8d4,0xaa8d46a35828d168,0x8d46a351a9147471,0x463551a8d46a351a,0xa351a8d465651a8d,0x4828d46a351a9146,0xa8d46a351a8d46a3,0x146a351959465751,0x6a379bc946a351a4,0x351a8d46a351a914,0x428d42b3523e546a,0x4e26a3a4a8d46a3a,0x42a351a8d474ba51,0xa351a7946a351a8d,0x50a8e9aa32994e98,0xb55b8a3a738146a3,0xd46a15228d46a351,0xea351a8d46a351a8,0x35228d46af51d3a9,0x1a8d46a32b28d46a,0x4120a351a8d46a35,0x46a351a8d46a151a,0xa351a9142a3a828d,0x51a8d469751b7142,0x95946a351a8d46a3,0xd465751a8d46a351],#[0x6a341a8548a36e28,0x151a8db8a3a015d4,0x1a8d469e51a8d475,0x8546a351a8d469e5,0x46a351a8d48a351a,0xa351a8d46a351a8d,0x51abd46a351a8d46,0xa8d16a351a8d468b,0xd46a351a8d46a351,0x6a329a8d474a51a8,0x351a8d474051a8d4,0x28d46a351a8d46a]]
set_option maxRecDepth 100000 in
def menuData2 : LimbBank := #[#[0x20606,0x1130,0x1a30,0xd31,0x62d43090d0,0x290e6,0x18928,0x18628,0x240e6,0x2a487,0x24f0,0x10f0,0x49207,0x29911,0x120d0,0x2230,0x41a30,0x18f1,0x11c69,0xcf1,0x38e29,0x316a290c7,0x316a10d09,0x2d4208d11,0x38a0e6,0x31030,0x1069,0x1852490,0x51489,0x4906b,0xd2d,0x98,0x2d43,0x5471,0x3466,0xf61a30,0x618b1,0x3106b,0x3098,0x1892,0x3163,0x50cd1,0x63c89,0x62931,0x186d,0x3143,0xc52471,0x16a32490,0xc68466,0x18b51206,0x18b51209,0x9206,0x18a,0x3,0x31487,0x40c49,0x40c31,0x31207,0x41a026,0x2497,0x1d2d,0xa3a124,0x1c8c,0x2d47],#[0xf0,0x2477,0x1d32,0xf8,0x2d46,0x59067,0x510f0,0x5a8f0,0x1077,0x1c92,0x2d44,0x1207,0x1067,0xe5a607,0x51d30,0x2d41,0xb82487,0x51128,0x16a,0xb,0xca,0xa39130,0x1,0xa,0x39897,0x208c,0x1361911,0x190d,0x62ce5,0x155a0d0,0x5a050,0x1877,0x1918,0x20d2,0x62cc2,0xd5a230,0x3c88,0xa090,0x4c90,0x206d,0x164,0x1658d11,0x162,0x1cb10d06,0xc8a0d0,0x3162,0xb81911,0x26c290c8,0x3165,0xeb,0xcc,0x16610d0,0x185,0x18ed,0x1897,0x3147,0x131,0xa498e3,0x50867,0x18f2,0x3146,0x51c71,0x50c47,0x3c87],#[0x10f2,0x28c87,0xc97,0x144,0xa48cf1,0x50ce6,0xc89867,0x518f1,0x1361e29,0x3141,0xea,0xc,0xe29,0x16a29887,0x316a39106,0x18b52089,0x7,0xb29c86,0x316a,0x18b51867,0x316a48cc8,0xc12468,0x18a12069,0x9,0xb50e27,0xb50e28,0x8e28,0xb90488,0xa41c71,0xb51c90,0x4,0x11,0x1c66,0x2,0x41,0x0,0x5,0xa1,0x1888,0x10,0x3430,0x1a9,0x34b8,0x25,0x4523,0x62,0x3532,0x18,0x143,0x898,0x52d24,0x6,0x2492,0x146,0x60a15,0x2b37b1c4,0x191,0x61075,0x6c,0x5492,0x183,0x20d,0x1a6,0xc186d],#[0x986d,0x61,0x34d2,0x253,0x1309a56,0x6188b,0x1ad2,0x1a4d,0x16c,0xc0cd1,0x40c4,0xc5,0x2898,0xcd1,0x93c33,0x40d6,0x648cd,0x4936,0xc89,0x14c,0x181,0x142,0x1b8,0x1362881,0x3031,0x69823,0x304a4,0x3426,0x13,0x24ed,0x52497,0x1d84,0x17,0x28f8,0x26f2,0x69067,0x307,0x44f0,0x5b4f2,0xc1067,0x14b,0x44e3,0x2877,0xe2,0x161,0xeed,0x4087,0x3888,0x1c90,0xe3,0x1c1,0xe,0x1cb51d23,0x110c,0x187,0x61897,0xc31497,0x8,0x5e93,0x50cd,0x2e5,0xb9a93,0x62075,0x182],#[0x32b6,0x2178,0x5512,0x18b,0x5a058,0x2f8,0x166,0xe0a06d,0x61ae,0x1858510,0xe6ae63,0x1e8,0x2f0,0x40656,0x97,0x272,0x81,0x232,0x490d,0x506d,0x2ed,0xbd213,0x2c2,0x2d35b088,0x1ac,0x1c2,0x45,0x186,0x16c5c66,0x20b,0x167,0xa2,0x265,0x2c5,0x262,0x1dac,0x2931,0x1d58,0x26e3,0x298,0x1c71,0x14e3,0x514e3,0x1e7,0x40f6,0x48ed,0x90ac7,0xa4,0x4836,0x1c6d,0x147,0x26c524e4,0x2471,0x124,0x4c66,0x4469,0x261,0xb304a4,0xc40443,0xe5a861,0x3c28,0x40462,0x4c30,0x92024],#[0xd,0x630,0x3115,0x3095,0x4956,0x564d,0x1498,0x34c1,0x286d,0x2cd4,0x1ab,0xa2c73,0x165,0x26b,0x2ca,0x145,0x611,0x3d01]]

def cutMenu (d : SearchCertificate) (i : Nat) : Option (Nat × Nat) :=
  if d.mask = 33554431 then some (6, atLimb menuData0 (limbRead menuIndex0 9 i)) else
  if d.mask = 16220655 then some (5, atLimb menuData1 (limbRead menuIndex1 9 i)) else
  if d.mask = 16235535 then some (5, atLimb menuData2 (limbRead menuIndex2 9 i)) else
  none

def fromMenu {α : Type} (pool : List α) (width code : Nat) : List α :=
  if code = 0 then [] else
    (List.range (code.log2 / width + 1)).filterMap (fun i => pool[(unpack code width i) - 1]?)

def localCuts (d : SearchCertificate) (pool : List (Nat × List Nat × Nat × Nat)) (i : Nat) :=
  match cutMenu d i with
  | none => pool
  | some (width,code) => fromMenu pool width code

theorem localCuts_mem (d : SearchCertificate) (pool : List (Nat × List Nat × Nat × Nat))
    (i : Nat) (v : Nat × List Nat × Nat × Nat) (mem : v ∈ localCuts d pool i) : v ∈ pool := by
  unfold localCuts at mem
  split at mem
  · exact mem
  · unfold fromMenu at mem
    split at mem
    · simp at mem
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp mem
      exact List.mem_of_getElem? hj

def checkNode (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) (i : Nat) :=
  dagCheckNode d.mask (resultWord d) (selectedChart d) (dagKnownCloses (resultWord d) (localCuts d cuts i)) d.count
    (nodeStates d) (nodeMoves d) (edgeLinks d) (d.samplePairs,d.sampleWidth) (nodeTags d) i

def checkRoot (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) (token : Nat) :=
  let state := rootState d.roots d.fuel token
  !dagAllowedRoot [] state.2.1 ||
    dagLocal d.mask (resultWord d) (selectedChart d) (dagKnownCloses (resultWord d) cuts) state ||
    dagRef d.count (nodeStates d) (nodeMoves d) (edgeLinks d) 0 token state

def descriptorOK (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) : Bool :=
  (d.mask &&& fullMask 25 == d.mask) && (resultWord d &&& d.mask == resultWord d) &&
    (resultWord d != 0) && (resultWord d != d.mask) &&
      (d.roots.all (fun w => w &&& d.mask == w)) && decide d.roots.Nodup &&
      cuts.all (fun c => d.mask &&& c.1 == c.1) && chartCheck (resultWord d) (selectedChart d)

set_option maxRecDepth 100000 in
theorem certificateLower (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat))
    (known : Known cuts) (ok : descriptorOK d cuts = true)
    (sym : d.symmetries.all (dagMoveRecordOK d.mask (resultWord d)) = true)
    (roots : treeBlock 0 (2^d.roots.length) (checkRoot d cuts) = true)
    (nodes : treeBlock 0 d.count (checkNode d cuts) = true) :
    Lower d.mask d.roots (resultWord d) (d.fuel+1) := by
  simp only [descriptorOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨shaped,chartOk⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨mask,goal⟩,nz⟩,nm⟩,stock⟩,nd⟩,sub⟩ := shaped
  apply lowerMenuDag (menus := localCuts d cuts) (mask := d.mask) (goal := resultWord d) (stock := d.roots) (width := 25)
    (fuel := d.fuel) (count := d.count) (bounds := cuts) (witnesses := [])
    (forest := trail d) (moves := nodeMoves d) (links := edgeLinks d) (tags := nodeTags d)
    (sample := (d.samplePairs,d.sampleWidth)) (chart := selectedChart d)
    (localCuts_mem d cuts) mask goal ⟨nz,nm⟩ _ (dagMovesOfCheck sym) (stockMaskedOfCheck stock) nd _ known _ roots nodes
  · exact chartOfCheck chartOk
  · rfl
  · intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp sub b hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0 : SearchCertificate := ⟨295209,[9, 288, 32801, 262408, 294912],3,11,4,10,8,4,#[#[0x80054014002c0070,0xc10204041c006401,0x85020]],#[#[0xf0f0d2d0b2a19109,0xf0f0f0f0]],#[#[0x6182a20502058007,0x1ca834506480c4c1,0xf1448108040e0818,0x8c514041]],9,((((0x6050400 <<< 64) ||| 0x1e1204048061207) <<< 64) ||| 0x8141005078000600),0x703863e1883,0x4ada9294911,1,[permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a9233980440825) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a9233980440825) [(0x48000,0),(0x9,5)] [(0x120,5)]]⟩
def c0 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r0At0 : treeBlock 0 32 (checkRoot d0 c0) = true := by decide +kernel
theorem r0 : treeBlock 0 32 (checkRoot d0 c0) = true := r0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n0At0 : treeBlock 0 11 (checkNode d0 c0) = true := by decide +kernel
theorem n0 : treeBlock 0 11 (checkNode d0 c0) = true := n0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0 : Lower d0.mask d0.roots (resultWord d0) (d0.fuel+1) :=
  certificateLower d0 c0 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r0 n0

def d1 : SearchCertificate := {d0 with mask := 360459, roots := [11, 32769, 65538, 262152, 360448]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1 : Lower d1.mask d1.roots (resultWord d1) (d1.fuel+1) :=
  dagShiftLower (width := 25) (mask := d1.mask) (stock := d1.roots)
    (goal := resultWord d1) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x40001,0),(0x8,12),(0x2,4)],[(0x8000,12),(0x10000,8)])] b0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2 : SearchCertificate := ⟨360811,[11, 352, 32801, 65602, 262408, 360448],5,47,6,12,12,5,#[#[0xf0006c00170003c0,0xdc0036000d4001,0x44103f000ec003a0,0x201d080442328040,0x281007430110d880,0x1404450101402053,0x78601c18048601e,0x701c1cca8631418,0x1c2407886341cca,0x428ca0a034298d09,0x70d620330f0a33,0x51801e6002180085,0x363488cd2232874c,0x24c2]],#[#[0x93412e3264203010,0x866425c456348736,0x7a07817617417406,0x7a37a07a07a07a0,0x6186080380080080,0x8e18c18a18a08818,0x1961941902900900,0xa09a09a09a09a098,0x9a09a09a09a09a09]],#[#[0x3e0806c080b8000f,0xc0be10174102d060,0x4301b850360806b0,0x1e8803b0e075140e,0xa0111207f200fa30,0xd18023298a459940,0x232a4b073100d01,0x44ca073151001d1e,0x48a0089301024010,0x995523142a03d500,0x160121925931882a,0x142405460078b80e,0x60393d880d195193,0x478078eb1a1c3283,0x72f1951931eb205,0x11942103440c687c,0xe63940c2c808ccd1,0x104c03895881261,0x4cc4198c51380426,0x20a8c51480f28008,0xcc71599429010500,0x16b1a2c33450020a,0x2e328da668ba4c]],20,((((((((((0x304820050 <<< 64) ||| 0x18141e0104004200) <<< 64) ||| 0x40000c00080481) <<< 64) ||| 0xe120404806120781) <<< 64) ||| 0x4100503014200103) <<< 64) ||| 0x40601078000600),((0x80f0080f001801 <<< 64) ||| 0xc670e3600e01f01f),((0x54c922a345c583 <<< 64) ||| 0x8104828b26820105),1,[permutationMove ((0x18bdab49ca281b9a <<< 64) ||| 0xc5a93039824788a0) ((0x18bdab49ca281b9a <<< 64) ||| 0xc5a93039824788a0) [(0x40041,0),(0x2,4),(0x100,8),(0x8,12)] [(0x8000,12),(0x10000,8),(0x20,4)]]⟩
def c2 : List (Nat × List Nat × Nat × Nat) := [cutFact d0,cutFact d1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2At0 : treeBlock 0 64 (checkRoot d2 c2) = true := by decide +kernel
theorem r2 : treeBlock 0 64 (checkRoot d2 c2) = true := r2At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At0 : treeBlock 0 32 (checkNode d2 c2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At32 : treeBlock 32 15 (checkNode d2 c2) = true := by decide +kernel
theorem n2 : treeBlock 0 47 (checkNode d2 c2) = true := (@treeBlock_merge 0 32 15 (checkNode d2 c2) n2At0 n2At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2 : Lower d2.mask d2.roots (resultWord d2) (d2.fuel+1) :=
  certificateLower d2 c2 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b1) b0) (by decide +kernel) (by decide +kernel) r2 n2

def d3 : SearchCertificate := {d2 with mask := 473102, roots := [14, 14336, 67586, 135172, 270344, 458752]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3 : Lower d3.mask d3.roots (resultWord d3) (d3.fuel+1) :=
  dagShiftLower (width := 25) (mask := d3.mask) (stock := d3.roots)
    (goal := resultWord d3) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x6,4),(0x8,5),(0x40000,0)],[(0x30000,1),(0x1800,11),(0x2000,10)])] b2 (by decide +kernel)

def d4 : SearchCertificate := {d2 with mask := 473536, roots := [448, 14336, 67648, 135296, 270592, 458752]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4 : Lower d4.mask d4.roots (resultWord d4) (d4.fuel+1) :=
  dagShiftLower (width := 25) (mask := d4.mask) (stock := d4.roots)
    (goal := resultWord d4) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x50140,0)],[(0x20080,2),(0x1000,12),(0x2800,10)])] b2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d5 : SearchCertificate := ⟨473550,[14, 448, 14336, 67650, 135300, 270600, 458752],6,0,1,1,1,1,#[],#[],#[],35,((((((((((((((((((0xc1201048200c <<< 64) ||| 0x40300c0c0183022) <<< 64) ||| 0xb0402c060b0102c) <<< 64) ||| 0x20070681c0607088) <<< 64) ||| 0x41a010400422120) <<< 64) ||| 0x80481a1204048061) <<< 64) ||| 0x2088301a0c010302) <<< 64) ||| 0xb0682c0c0b0881) <<< 64) ||| 0xc10070301c040708) <<< 64) ||| 0x40c01018040401),((((((0x18001f00030003 <<< 64) ||| 0xe0001e1c038f003c) <<< 64) ||| 0x700e1e7f800fc000) <<< 64) ||| 0xe0007800038000f),((((((0x444989220566c <<< 64) ||| 0xe921212242891a82) <<< 64) ||| 0x40a580024448026) <<< 64) ||| 0x40440b2226404813),1,[permutationMove ((0x18bdab49ca117b9a <<< 64) ||| 0xb62923088a4418e0) ((0x18bdab49ca117b9a <<< 64) ||| 0xb62923088a4418e0) [(0x42000,0),(0x10800,1),(0x4,4),(0x8,5),(0x2,6)] [(0x80,6),(0x100,5),(0x40,4),(0x21000,1)]]⟩
def c5 : List (Nat × List Nat × Nat × Nat) := [cutFact d3,cutFact d4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r5At0 : treeBlock 0 128 (checkRoot d5 c5) = true := by decide +kernel
theorem r5 : treeBlock 0 128 (checkRoot d5 c5) = true := r5At0
theorem n5 : treeBlock 0 0 (checkNode d5 c5) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5 : Lower d5.mask d5.roots (resultWord d5) (d5.fuel+1) :=
  certificateLower d5 c5 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b4) b3) (by decide +kernel) (by decide +kernel) r5 n5

def d6 : SearchCertificate := {d5 with mask := 492015, roots := [15, 480, 32801, 65602, 131204, 262408, 491520]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6 : Lower d6.mask d6.roots (resultWord d6) (d6.fuel+1) :=
  dagShiftLower (width := 25) (mask := d6.mask) (stock := d6.roots)
    (goal := resultWord d6) (oldMask := d5.mask) (old := d5.roots) (oldGoal := resultWord d5)
    [([(0x40082,0),(0x8,13),(0x1,11),(0x4,4),(0x100,9),(0x20,7)],[(0x8000,2),(0x10000,13),(0x20000,9),(0x40,4)])] b5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d7 : SearchCertificate := ⟨23254,[22, 704, 2114, 4228, 16912, 22528],4,11,4,10,9,4,#[#[0x500bc02d005c00f0,0x81c50a102820d803,0x108ca1]],#[#[0x385a2b258285400a,0x8040200f178]],#[#[0xe105b106c20b800f,0x39286c40d4617c82,0xf1c385060a281d54,0x50209ca100e5]],20,((((((((((0x48300c0c0 <<< 64) ||| 0x2030120b0202c040) <<< 64) ||| 0xb0701c0807070041) <<< 64) ||| 0x20107030040c0702) <<< 64) ||| 0xc0c0b0481c0c0701) <<< 64) ||| 0x1c0c01020040401),((0xfc3c000000e333 <<< 64) ||| 0x81ccc70303800c07),((0x2a80bbea20410 <<< 64) ||| 0x940054d04742d10b),1,[permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xb62888088a9198e0) ((0x18bdab49ca307b9a <<< 64) ||| 0xb62888088a9198e0) [(0x4000,0),(0x800,1),(0x4,4),(0x10,5),(0x2,6)] [(0x80,6),(0x200,5),(0x40,4),(0x1000,1)]]⟩
def c7 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r7At0 : treeBlock 0 64 (checkRoot d7 c7) = true := by decide +kernel
theorem r7 : treeBlock 0 64 (checkRoot d7 c7) = true := r7At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n7At0 : treeBlock 0 11 (checkNode d7 c7) = true := by decide +kernel
theorem n7 : treeBlock 0 11 (checkNode d7 c7) = true := n7At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7 : Lower d7.mask d7.roots (resultWord d7) (d7.fuel+1) :=
  certificateLower d7 c7 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r7 n7

def d8 : SearchCertificate := {d7 with mask := 14057485, roots := [13, 425984, 1081345, 4325380, 8650760, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8 : Lower d8.mask d8.roots (resultWord d8) (d8.fuel+1) :=
  dagShiftLower (width := 25) (mask := d8.mask) (stock := d8.roots)
    (goal := resultWord d8) (oldMask := d7.mask) (old := d7.roots) (oldGoal := resultWord d7)
    [([(0x4,2),(0x1,1)],[(0x420000,8),(0x108000,9),(0x840000,11),(0x8,1)])] b7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d9 : SearchCertificate := ⟨231,[7, 33, 66, 132, 224],3,4,3,5,6,3,#[#[0x82685838]],#[#[0x38e31c06]],#[#[0x1c2b91a9b1345607]],8,((((0x101 <<< 64) ||| 0x40c000301c040703) <<< 64) ||| 0x140c01010040400),0xb83006c947,0x6c936c0093,1,[permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a92808804198e5) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a92808804198e5) [(0x4,4),(0x1,5),(0x2,6)] [(0x80,6),(0x20,5),(0x40,4)]]⟩
def c9 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r9At0 : treeBlock 0 32 (checkRoot d9 c9) = true := by decide +kernel
theorem r9 : treeBlock 0 32 (checkRoot d9 c9) = true := r9At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n9At0 : treeBlock 0 4 (checkNode d9 c9) = true := by decide +kernel
theorem n9 : treeBlock 0 4 (checkNode d9 c9) = true := n9At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9 : Lower d9.mask d9.roots (resultWord d9) (d9.fuel+1) :=
  certificateLower d9 c9 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r9 n9

def d10 : SearchCertificate := {d9 with mask := 9732105, roots := [9, 294912, 1081345, 8650760, 9437184]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10 : Lower d10.mask d10.roots (resultWord d10) (d10.fuel+1) :=
  dagShiftLower (width := 25) (mask := d10.mask) (stock := d10.roots)
    (goal := resultWord d10) (oldMask := d9.mask) (old := d9.roots) (oldGoal := resultWord d9)
    [([(0x1,1),(0x8,3)],[(0x100000,20),(0x8000,13),(0x800000,18),(0x40000,11)])] b9 (by decide +kernel)

def d11 : SearchCertificate := {d9 with mask := 11534347, roots := [11, 1048577, 2097154, 8388616, 11534336]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11 : Lower d11.mask d11.roots (resultWord d11) (d11.fuel+1) :=
  dagShiftLower (width := 25) (mask := d11.mask) (stock := d11.roots)
    (goal := resultWord d11) (oldMask := d9.mask) (old := d9.roots) (oldGoal := resultWord d9)
    [([(0x3,0)],[(0x8,1),(0x300000,15),(0x800000,16)])] b9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d12 : SearchCertificate := ⟨11894795,[11, 360448, 1081345, 2162690, 8650760, 11534336],5,43,6,12,11,5,#[#[0xf0006c00170003c0,0xbc002e000b4001,0x78103f000dc00350,0x201d080702629040,0x1d0d880232a08078,0x10ca0401c10c7030,0xca0631d18c745334,0x8011218d0732918,0x3428c70901c24c5,0xe34ca0b32828c70a,0xc51332844c50d01,0x7200108188190285]],#[#[0xf0b8360891901010,0x83512814848c300d,0xe61cc198301de1b,0x1c07806e1d45a834,0x740e81d0390f20e4,0xf07d0f43e81d03a0,0xe0fc1f83f07e0fc1,0xfc1f83f07]],#[#[0x3e0806c080b8000f,0x80bc28170402d060,0x4401bc40360e06a1,0x1ec303b80075040e,0xa01e1207f180fa40,0xe1a03a300705b148,0x2584188079950e01,0x44ca8918e1101d17,0xd0a1941301c20c55,0x1941731d2c63a54c,0x1b01134c6864ca4c,0x1cb6c5259880e18a,0x6387c0d0f18e1d0,0x888ca304a0213284,0x881218a2301e4403,0x318a253284602089,0x270104e05094c79,0x63454038a4041431,0xa80a1481469]],20,((((((((((0x805c1e170 <<< 64) ||| 0x805006140a8481e0) <<< 64) ||| 0x10a80020000a85c0) <<< 64) ||| 0x6170a8501e140804) <<< 64) ||| 0x81e12018482a0108) <<< 64) ||| 0x40601078000600),((0xf0f00c8ce00401 <<< 64) ||| 0xc33303080e00701f),((0xaa1010425aba9 <<< 64) ||| 0x844142e51ca10425),1,[permutationMove ((0x18059f498630ab9a <<< 64) ||| 0xc5a928398a418a57) ((0x18059f498630ab9a <<< 64) ||| 0xc5a928398a418a57) [(0x110008,0),(0x8000,6),(0x2,17),(0x1,23)] [(0x800000,23),(0x40000,17),(0x200000,6)]]⟩
def c12 : List (Nat × List Nat × Nat × Nat) := [cutFact d10,cutFact d11,cutFact d1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r12At0 : treeBlock 0 64 (checkRoot d12 c12) = true := by decide +kernel
theorem r12 : treeBlock 0 64 (checkRoot d12 c12) = true := r12At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n12At0 : treeBlock 0 32 (checkNode d12 c12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n12At32 : treeBlock 32 11 (checkNode d12 c12) = true := by decide +kernel
theorem n12 : treeBlock 0 43 (checkNode d12 c12) = true := (@treeBlock_merge 0 32 11 (checkNode d12 c12) n12At0 n12At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12 : Lower d12.mask d12.roots (resultWord d12) (d12.fuel+1) :=
  certificateLower d12 c12 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b1) b11) b10) (by decide +kernel) (by decide +kernel) r12 n12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13 : SearchCertificate := ⟨16220175,[15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640],6,133,8,12,12,4,#[#[0x6e0006d0002f00,0x1011010080106f0,0x4010350101e01012,0x280131d0131a0131,0x6200133601329013,0x2c38019360162901,0x202902009020080,0x10231d0231402036,0x36026340262a0233,0x11039350292c026,0x331d033140301d03,0x36360362a033350,0x604035040340492c,0x1e0431d0431c0403,0x3320432904328043,0x5942049400462904,0x9328080280801c0,0x40b3280b3300a328,0x1e0d3140d3280c33,0x92c0d62a0d6200d3,0x5328140301233410,0x1564015634150281,0x19334186341693c,0x341a3281a0101a33,0x92c1c6201c9341b3,0x8011280102801c20,0x2801d2801c280122,0x6286342831d28026,0x40293282931c2963,0x6402a01c2a0102a9,0xd3282c6362b31d2b,0x309402d6282d3282,0x30340303283031c,0x1c42336320243194,0x6304533444328440,0x2011523284a0104a,0x5401c5401c5332a5,0x5731a556345431c,0x34570345701c5701,0x634670186102a596,0xa028790107963468,0x3287b3287]],#[#[0x12dd21c13e04f004,0xe13d13b23b03b03a,0x4b14a14284113f23,0x45215114f24e14c2,0xb45a159159057253,0x6816716706075f15,0x6c06c06c06a2691,0xa47736da6d06c16c,0x8e28958548327e57,0xa309f4996954905,0x30a30a30a30a30a3,0xa30a30a30a30a30a,0x2a42a40a31a30a30,0xb2ab0aa1a91a81a6,0xaf0af0ae1ae0ad1a,0x3b23b11af2af0af0,0x23bf3bd2b94b81b5,0xc50c50c50c50c50c,0x1ca2c91c81c62c51,0x43d22d02ce2cd1cc,0xda0da0da0d82d71d,0xda0da0da0da0da0,0xc1da2da0da0da0da,0xe10e10df2de1dd1d,0xe30e30e30e21e11,0xe3]],#[#[0xf0206e0106d0002f,0x1205011040080306,0x314080350701e060,0xc3280b31d0a31a09,0xf6200e3360d3290,0x812c381193610629,0x3515029140091300,0x31d1731416036090,0xb6341a62a1933118,0x1e9351d92c1c6361,0xd1f0111600805c38,0x1413036040352001,0x62a233352231d213,0x6c382692c2563624,0x2903628035270340,0x82c31e2b31d2a31c,0x422f3322e3292d32,0x9423194030629143,0x5328340283301c32,0x3832837330363283,0x2330083a32839334,0x1e3b314360293401,0x92c3e62a3d6203c3,0xb31c3e6343a31c3f,0x410303501c403343,0x8423283f3283e334,0x3c45640446344302,0x3344763443008469,0xb3284a0104933048,0x4d934496284c3344,0x44701d4400942008,0x2c4d6294e6204831,0x1c4d6344e6344f9,0x2028330345001050,0x5301252011510104,0x6560265501d5401c,0x36586345731d4303,0x9405b3285a31c596,0x60245e01c5d0105c,0x5a029510285f6405,0x4616366031d5d02a,0x2853034623285203,0x286594064628633,0x431d5e02a5b02954,0x6231c55034456366,0x673286631c56034,0x346a024699406834,0x28643286331c570,0x531e5f02a5c02958,0x590286b336693266,0xc45340443346131c,0x1c6e3346d3286c01,0x6346e01c6f6306d0,0x1328700106d0086f,0x720117131c7031c7,0xc7501c7401c7332a,0x1a76011776347631,0x10740106e32a783,0xc6347b0347a01c79,0x770127601c750107,0x8730107d02a7c01a,0x187c0186e0346d02,0x287301c720287e0,0x6028750287e01874],#[0x7f63479028770287,0x47b028806347a028,0x347f31c7c0288063,0x6307d01c7e31c803,0x332882028810106f,0x8301084328843288,0x8401c8301c84028]],35,((((((((((((((((((0x22170805c1e17 <<< 64) ||| 0x105c22140805006) <<< 64) ||| 0x14010502c120a848) <<< 64) ||| 0x4120b0042201078) <<< 64) ||| 0x42c000a80022000) <<< 64) ||| 0x80002c170a85c061) <<< 64) ||| 0x70b0502a14078502) <<< 64) ||| 0x212080481e120184) <<< 64) ||| 0x82a0108004060101) <<< 64) ||| 0x41e00018000400),((((((0x1fe007e003c380 <<< 64) ||| 0xe3c0000000000001) <<< 64) ||| 0xc000f01e078e01c0) <<< 64) ||| 0x38003c0000fe007f),((((((0x1a66c1000800 <<< 64) ||| 0x20494cdd52409444) <<< 64) ||| 0x1524c0400802413b) <<< 64) ||| 0x33079209900409b),0,[]⟩
def c13 : List (Nat × List Nat × Nat × Nat) := [cutFact d8,cutFact d12,cutFact d10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r13At0 : treeBlock 0 128 (checkRoot d13 c13) = true := by decide +kernel
theorem r13 : treeBlock 0 128 (checkRoot d13 c13) = true := r13At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At0 : treeBlock 0 32 (checkNode d13 c13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At32 : treeBlock 32 32 (checkNode d13 c13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At64 : treeBlock 64 32 (checkNode d13 c13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At96 : treeBlock 96 32 (checkNode d13 c13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At128 : treeBlock 128 5 (checkNode d13 c13) = true := by decide +kernel
theorem n13 : treeBlock 0 133 (checkNode d13 c13) = true := (@treeBlock_merge 0 64 69 (checkNode d13 c13) (@treeBlock_merge 0 32 32 (checkNode d13 c13) n13At0 n13At32) (@treeBlock_merge 64 32 37 (checkNode d13 c13) n13At64 (@treeBlock_merge 96 32 5 (checkNode d13 c13) n13At96 n13At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13 : Lower d13.mask d13.roots (resultWord d13) (d13.fuel+1) :=
  certificateLower d13 c13 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b10) b12) b8) (by decide +kernel) (by decide +kernel) r13 n13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d14 : SearchCertificate := ⟨11895147,[11, 352, 360448, 1081377, 2162754, 8651016, 11534336],6,0,1,1,1,1,#[],#[],#[],36,((((((((((((((((((((0x8 <<< 64) ||| 0x5c1e170305c2014) <<< 64) ||| 0x40500c14018502a) <<< 64) ||| 0x12030482a0508014) <<< 64) ||| 0x6050780410010a8) <<< 64) ||| 0x2000040000c000) <<< 64) ||| 0xa85c10170185c2a1) <<< 64) ||| 0x4078502012078481) <<< 64) ||| 0x12018481e050401) <<< 64) ||| 0x40c050a804200103) <<< 64) ||| 0x40601078000600),((((((0xfe003e000e18039 <<< 64) ||| 0xe00000c0003c1e73) <<< 64) ||| 0xc61c3018001e0000) <<< 64) ||| 0x70001c0000fc003f),((((((0x142240200a1498 <<< 64) ||| 0x685b5e3650784008) <<< 64) ||| 0x2902d029039122c) <<< 64) ||| 0x84d04c8021008205),0,[]⟩
def c14 : List (Nat × List Nat × Nat × Nat) := [cutFact d12,cutFact d2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r14At0 : treeBlock 0 128 (checkRoot d14 c14) = true := by decide +kernel
theorem r14 : treeBlock 0 128 (checkRoot d14 c14) = true := r14At0
theorem n14 : treeBlock 0 0 (checkNode d14 c14) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14 : Lower d14.mask d14.roots (resultWord d14) (d14.fuel+1) :=
  certificateLower d14 c14 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b2) b12) (by decide +kernel) (by decide +kernel) r14 n14

def d15 : SearchCertificate := {d13 with mask := 16220640, roots := [480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15 : Lower d15.mask d15.roots (resultWord d15) (d15.fuel+1) :=
  dagShiftLower (width := 25) (mask := d15.mask) (stock := d15.roots)
    (goal := resultWord d15) (oldMask := d13.mask) (old := d13.roots) (oldGoal := resultWord d13)
    [([(0x948000,0),(0x210000,1)],[(0x420000,1),(0x120,5),(0x80,6),(0x40,4)])] b13 (by decide +kernel)

def d16 : SearchCertificate := {d14 with mask := 14057901, roots := [13, 416, 425984, 1081377, 4325508, 8651016, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16 : Lower d16.mask d16.roots (resultWord d16) (d16.fuel+1) :=
  dagShiftLower (width := 25) (mask := d16.mask) (stock := d16.roots)
    (goal := resultWord d16) (oldMask := d14.mask) (old := d14.roots) (oldGoal := resultWord d14)
    [([(0x4,4),(0x948000,0),(0x9,5)],[(0x80,6),(0x420000,1),(0x120,5)])] b14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d17 : SearchCertificate := ⟨459214,[14, 448, 65602, 131204, 262408, 458752],4,4,3,10,8,4,#[#[0x418504170078]],#[#[0xc0b1b09209]],#[#[0x242dc41b0417000f,0x8439e4364035642e,0xc102b1c0828803a]],18,((((((((0x304804120801c060 <<< 64) ||| 0x7088041001088482) <<< 64) ||| 0x120404806120881) <<< 64) ||| 0xc10070301c040708) <<< 64) ||| 0x40c01018040401),((0xc3c030f0030 <<< 64) ||| 0x3c0300f303c0300f),((0x2b22053424a <<< 64) ||| 0x246842c849914113),3,[permutationMove ((0x18bdab49c9037b9a <<< 64) ||| 0xc5a931388a481820) ((0x18bdab49c9037b9a <<< 64) ||| 0xc5a931388a481820) [(0x40082,0),(0x4,4),(0x100,9),(0x8,13)] [(0x10000,13),(0x20000,9),(0x40,4)],permutationMove ((0x18bdab499e227b9a <<< 64) ||| 0xc5a92890ca434020) ((0x18bdab499e227b9a <<< 64) ||| 0xc5a92890ca434020) [(0x20102,0),(0x8,3),(0x80,11),(0x4,14)] [(0x10000,14),(0x40000,11),(0x40,3)],permutationMove ((0x18bdab49c8687b9a <<< 64) ||| 0xc5a930098a4888e0) ((0x18bdab49c8687b9a <<< 64) ||| 0xc5a930098a4888e0) [(0x40044,0),(0x2,6),(0x100,8),(0x8,14)] [(0x20000,14),(0x10000,8),(0x80,6)],permutationMove ((0x18bdab4984d07b9a <<< 64) ||| 0xc5a9223c4a41a240) ((0x18bdab4984d07b9a <<< 64) ||| 0xc5a9223c4a41a240) [(0x10088,0),(0x4,6),(0x40,11),(0x2,17)] [(0x40000,17),(0x20000,11),(0x100,6)],permutationMove ((0x18bdab499d067b9a <<< 64) ||| 0xc5a931940a410c20) ((0x18bdab499d067b9a <<< 64) ||| 0xc5a931940a410c20) [(0x2,0),(0x4,1),(0x100,9),(0x40,10),(0x80,11)] [(0x40000,11),(0x10000,10),(0x20000,9),(0x8,1)],permutationMove ((0x18bdab49ca117b9a <<< 64) ||| 0xc5a923088a4418e0) ((0x18bdab49ca117b9a <<< 64) ||| 0xc5a923088a4418e0) [(0x40000,0),(0x10000,1),(0x4,4),(0x8,5),(0x2,6)] [(0x80,6),(0x100,5),(0x40,4),(0x20000,1)],permutationMove ((0x18bdab4984437b9a <<< 64) ||| 0xc5a9263a0a484640) ((0x18bdab4984437b9a <<< 64) ||| 0xc5a9263a0a484640) [(0x80,0),(0x40,2),(0x8,13),(0x4,15),(0x2,17)] [(0x40000,17),(0x20000,15),(0x10000,13),(0x100,2)]]⟩
def c17 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r17At0 : treeBlock 0 64 (checkRoot d17 c17) = true := by decide +kernel
theorem r17 : treeBlock 0 64 (checkRoot d17 c17) = true := r17At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n17At0 : treeBlock 0 4 (checkNode d17 c17) = true := by decide +kernel
theorem n17 : treeBlock 0 4 (checkNode d17 c17) = true := n17At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17 : Lower d17.mask d17.roots (resultWord d17) (d17.fuel+1) :=
  certificateLower d17 c17 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r17 n17

def d18 : SearchCertificate := {d17 with mask := 14680526, roots := [14, 448, 2097218, 4194436, 8388872, 14680064]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18 : Lower d18.mask d18.roots (resultWord d18) (d18.fuel+1) :=
  dagShiftLower (width := 25) (mask := d18.mask) (stock := d18.roots)
    (goal := resultWord d18) (oldMask := d17.mask) (old := d17.roots) (oldGoal := resultWord d17)
    [([(0x1ce,0)],[(0xe00000,5)])] b17 (by decide +kernel)

def d19 : SearchCertificate := {d0 with mask := 10813450, roots := [10, 327680, 2162690, 8650760, 10485760]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19 : Lower d19.mask d19.roots (resultWord d19) (d19.fuel+1) :=
  dagShiftLower (width := 25) (mask := d19.mask) (stock := d19.roots)
    (goal := resultWord d19) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x2,17),(0x8,12)],[(0x210000,13),(0x840000,18)])] b0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d20 : SearchCertificate := ⟨15139278,[14, 448, 458752, 2162754, 4325508, 8651016, 14680064],5,6,3,10,6,3,#[#[0x8f10a48224082158,0x287]],#[#[0x38e31a68301]],#[#[0xe18522044204002b,0x5040a14131]],32,((((((((((((((((0x885c20170305c04 <<< 64) ||| 0x170b0482a1203048) <<< 64) ||| 0x4120a81c2007018) <<< 64) ||| 0x1c2c010880410010) <<< 64) ||| 0xb05c2a170405c061) <<< 64) ||| 0x7088482012040480) <<< 64) ||| 0x6120b01c22070401) <<< 64) ||| 0xc0c070101c2a0108) <<< 64) ||| 0x40c01018040401),((((((0xf003c000 <<< 64) ||| 0xff03fc0000e003e0) <<< 64) ||| 0x1c001f0f003c00) <<< 64) ||| 0xe003e0001c001f),((((((0xc930210 <<< 64) ||| 0x24cc82991a2321) <<< 64) ||| 0x66c1105cc0483108) <<< 64) ||| 0x220488c411204423),2,[permutationMove ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) [(0x1ce,0),(0x70000,5)] [(0xe00000,5)],permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a923088a4418e0) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a923088a4418e0) [(0x840000,0),(0x210000,1),(0x4,4),(0x8,5),(0x2,6)] [(0x80,6),(0x100,5),(0x40,4),(0x420000,1)],permutationMove ((0x18942349deb67b9a <<< 64) ||| 0xc5a923088a4418e0) ((0x18942349deb67b9a <<< 64) ||| 0xc5a923088a4418e0) [(0x20004,4),(0x40008,5),(0x10002,6)] [(0x400080,6),(0x800100,5),(0x200040,4)]]⟩
def c20 : List (Nat × List Nat × Nat × Nat) := [cutFact d17,cutFact d18,cutFact d19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r20At0 : treeBlock 0 128 (checkRoot d20 c20) = true := by decide +kernel
theorem r20 : treeBlock 0 128 (checkRoot d20 c20) = true := r20At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n20At0 : treeBlock 0 6 (checkNode d20 c20) = true := by decide +kernel
theorem n20 : treeBlock 0 6 (checkNode d20 c20) = true := n20At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20 : Lower d20.mask d20.roots (resultWord d20) (d20.fuel+1) :=
  certificateLower d20 c20 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b19) b18) b17) (by decide +kernel) (by decide +kernel) r20 n20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d21 : SearchCertificate := ⟨15729135,[15, 480, 1048609, 2097218, 4194436, 8388872, 15728640],5,6,3,10,9,4,#[#[0x8e20d087602f00f8,0x1c9]],#[#[0x40200f178385840c]],#[#[0x83b4437042f001f,0x646e206da45e245d,0x687a287960768475,0x141c131c4f280c34]],36,((((((((((((((((((((0x3 <<< 64) ||| 0x5c0417040500c14) <<< 64) ||| 0x185004140a81c06) <<< 64) ||| 0x70b0142a0501814) <<< 64) ||| 0x4050b00410010b0) <<< 64) ||| 0x2a00040000c000) <<< 64) ||| 0xb05c2a170405c061) <<< 64) ||| 0x70b0502a140b01c1) <<< 64) ||| 0x70301c04070401) <<< 64) ||| 0x40c050a8040c0101) <<< 64) ||| 0x8040401018000400),((((((0xfc003f000c0003c <<< 64) ||| 0x30000f00000c) <<< 64) ||| 0x3c3cf3c30c303) <<< 64) ||| 0xf000fc0000fc003f),((((((0x2cb3382029248c <<< 64) ||| 0x48a449a229059241) <<< 64) ||| 0x51270000000000b0) <<< 64) ||| 0x4c86d04d300410f),3,[permutationMove ((0x183a0c59ca307b9a <<< 64) ||| 0xc5a936bd68410c20) ((0x183a0c59ca307b9a <<< 64) ||| 0xc5a936bd68410c20) [(0x3,0),(0x4,1),(0x100,14),(0x60,15),(0x80,16)] [(0x800000,16),(0x300000,15),(0x400000,14),(0x8,1)],permutationMove ((0x18bd6d49ca307b9a <<< 64) ||| 0xc5a92308804418e5) ((0x18bd6d49ca307b9a <<< 64) ||| 0xc5a92308804418e5) [(0x900000,0),(0x200000,1),(0x4,4),(0x9,5),(0x2,6)] [(0x80,6),(0x120,5),(0x40,4),(0x400000,1)],permutationMove ((0x18088609ca307b9a <<< 64) ||| 0xc5a9263a0a4adaf4) ((0x18088609ca307b9a <<< 64) ||| 0xc5a9263a0a4adaf4) [(0xa0,0),(0x40,2),(0x8,18),(0x5,20),(0x2,22)] [(0x800000,22),(0x500000,20),(0x200000,18),(0x100,2)],permutationMove ((0x1808c409ca307b9a <<< 64) ||| 0xc5a935bda84320e5) ((0x18399059ca307b9a <<< 64) ||| 0xc5a92208c04b56f4) [(0x8,3),(0x1,5),(0x6,6),(0x100,13),(0x20,15),(0xc0,16)] [(0x800000,22),(0x100000,20),(0x600000,19)],permutationMove ((0x18399059ca307b9a <<< 64) ||| 0xc5a92208c04b56f4) ((0x1808c409ca307b9a <<< 64) ||| 0xc5a935bda84320e5) [(0xc,19),(0x1,20),(0x2,22)] [(0xc00000,16),(0x100000,15),(0x200000,13),(0x180,6),(0x20,5),(0x40,3)]]⟩
def c21 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r21At0 : treeBlock 0 128 (checkRoot d21 c21) = true := by decide +kernel
theorem r21 : treeBlock 0 128 (checkRoot d21 c21) = true := r21At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n21At0 : treeBlock 0 6 (checkNode d21 c21) = true := by decide +kernel
theorem n21 : treeBlock 0 6 (checkNode d21 c21) = true := n21At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21 : Lower d21.mask d21.roots (resultWord d21) (d21.fuel+1) :=
  certificateLower d21 c21 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r21 n21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d22 : SearchCertificate := ⟨9732393,[9, 288, 294912, 1081377, 8651016, 9437184],4,39,6,11,10,4,#[#[0x58002b000b8003c0,0xa00340019800b400,0x18100808020f0006,0x1e100e880204020,0x1e118e88c7046282,0x818080d8a05c4023,0x1c0f0e07470103e2,0x7100ec7876323b14,0x8a22040dc484b282,0x838c71b020d31c59,0x1c800]],#[#[0x2584e8344c12c40b,0x208822080a0065d7,0x2508ca308c230886,0xc270986519425094,0xb02b1a8691a06719,0xb82e0b82e0b82c2,0xb82e]],#[#[0xb0102b0205c000f,0x2833880b8202d06,0x3c8e0d838350c0d,0x8160405010120404,0xec50701e1a074600,0x80931e22c74831c1,0xb6282a040a628278,0x1432078c01d2e020,0x3b880e31e36c64d3,0x2100103f890f328,0x1101044c710b1440,0x8104a041231c4604,0x48c71301c42c611]],15,((((((((0x1e1 <<< 64) ||| 0x7040500614018141) <<< 64) ||| 0x405c06170785) <<< 64) ||| 0x1e1204048061207) <<< 64) ||| 0x8141005078000600),((0x39c0437 <<< 64) ||| 0x791e01c04060403),((0x3f3 <<< 64) ||| 0x5819503293121911),1,[permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a9233980440825) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a9233980440825) [(0x948000,0),(0x9,5)] [(0x120,5)]]⟩
def c22 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r22At0 : treeBlock 0 64 (checkRoot d22 c22) = true := by decide +kernel
theorem r22 : treeBlock 0 64 (checkRoot d22 c22) = true := r22At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n22At0 : treeBlock 0 32 (checkNode d22 c22) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n22At32 : treeBlock 32 7 (checkNode d22 c22) = true := by decide +kernel
theorem n22 : treeBlock 0 39 (checkNode d22 c22) = true := (@treeBlock_merge 0 32 7 (checkNode d22 c22) n22At0 n22At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22 : Lower d22.mask d22.roots (resultWord d22) (d22.fuel+1) :=
  certificateLower d22 c22 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r22 n22

def d23 : SearchCertificate := {d0 with mask := 12976512, roots := [384, 393216, 4325504, 8651008, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b23 : Lower d23.mask d23.roots (resultWord d23) (d23.fuel+1) :=
  dagShiftLower (width := 25) (mask := d23.mask) (stock := d23.roots)
    (goal := resultWord d23) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x80,11),(0x100,7)],[(0x420000,14),(0x840000,18)])] b0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d24 : SearchCertificate := ⟨7569639,[7, 224, 229376, 1081377, 2162754, 4325508, 7340032],5,20,5,12,9,4,#[#[0x5d002d800dc003e0,0xb003a801cc00bc00,0x1b14098d02650107,0x80e164d086504934,0x94265010068831c3,0x1c89]],#[#[0xd42832288bc9a40d,0x381c0e06c74364a8,0x1d0e874383c0e070]],#[#[0x16c1037800bc001f,0x6206b10178305d08,0x75141ce306e901b,0x420ca0707b981d86,0xe4d2a634298a0963,0x70e01c364d0c3282,0x1940c0ca100343cc,0x1c48c712328c7101,0x130]],35,((((((((((((((((((0x2214080500c14 <<< 64) ||| 0x10502a070801c1e) <<< 64) ||| 0x70b0142a0508814) <<< 64) ||| 0x2005010142c01088) <<< 64) ||| 0x41e010b0002a000) <<< 64) ||| 0x88002000030002c1) <<< 64) ||| 0x40a8501e140b01c2) <<< 64) ||| 0x2070301c04070781) <<< 64) ||| 0x40c050a804200103) <<< 64) ||| 0x40401078000400),((((((0x1e0001c0003800 <<< 64) ||| 0x78000070003cf1f) <<< 64) ||| 0x1fe1860000000003) <<< 64) ||| 0xfc007e00007f803f),((((((0x13131a0824575 <<< 64) ||| 0x2682b6505a278020) <<< 64) ||| 0x2021058cccc52488) <<< 64) ||| 0x4124080800105),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92808804198e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92808804198e5) [(0x108000,0),(0x210000,1),(0x4,4),(0x1,5),(0x2,6)] [(0x80,6),(0x20,5),(0x40,4),(0x420000,1)]]⟩
def c24 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r24At0 : treeBlock 0 128 (checkRoot d24 c24) = true := by decide +kernel
theorem r24 : treeBlock 0 128 (checkRoot d24 c24) = true := r24At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n24At0 : treeBlock 0 20 (checkNode d24 c24) = true := by decide +kernel
theorem n24 : treeBlock 0 20 (checkNode d24 c24) = true := n24At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24 : Lower d24.mask d24.roots (resultWord d24) (d24.fuel+1) :=
  certificateLower d24 c24 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r24 n24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d25 : SearchCertificate := ⟨198,[6, 66, 132, 192],2,2,2,4,6,3,#[#[0x50c]],#[#[0x20804]],#[#[0x8c5a1503]],4,((0x3 <<< 64) ||| 0x1c0407030040401),0xcc33,0xa5a5,2,[permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928388a419820) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928388a419820) [(0x82,0),(0x4,4)] [(0x40,4)],permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928098a4188e0) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928098a4188e0) [(0x44,0),(0x2,6)] [(0x80,6)],permutationMove ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928088a4198e0) ((0x18bdab49ca307b9a <<< 64) ||| 0xc5a928088a4198e0) [(0x4,4),(0x2,6)] [(0x80,6),(0x40,4)]]⟩
def c25 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r25At0 : treeBlock 0 16 (checkRoot d25 c25) = true := by decide +kernel
theorem r25 : treeBlock 0 16 (checkRoot d25 c25) = true := r25At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n25At0 : treeBlock 0 2 (checkNode d25 c25) = true := by decide +kernel
theorem n25 : treeBlock 0 2 (checkNode d25 c25) = true := n25At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b25 : Lower d25.mask d25.roots (resultWord d25) (d25.fuel+1) :=
  certificateLower d25 c25 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r25 n25

def d26 : SearchCertificate := {d9 with mask := 13631904, roots := [416, 1048608, 4194432, 8388864, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b26 : Lower d26.mask d26.roots (resultWord d26) (d26.fuel+1) :=
  dagShiftLower (width := 25) (mask := d26.mask) (stock := d26.roots)
    (goal := resultWord d26) (oldMask := d9.mask) (old := d9.roots) (oldGoal := resultWord d9)
    [([],[(0x20,5),(0x180,6),(0x100000,15),(0xc00000,16)])] b9 (by decide +kernel)

def d27 : SearchCertificate := {d2 with mask := 426413, roots := [13, 416, 32801, 131204, 262408, 425984]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b27 : Lower d27.mask d27.roots (resultWord d27) (d27.fuel+1) :=
  dagShiftLower (width := 25) (mask := d27.mask) (stock := d27.roots)
    (goal := resultWord d27) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x9,5),(0x4,4),(0x48000,0)],[(0x20000,1),(0x120,5),(0x80,6)])] b2 (by decide +kernel)

def d28 : SearchCertificate := {d25 with mask := 10485770, roots := [10, 2097154, 8388616, 10485760]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b28 : Lower d28.mask d28.roots (resultWord d28) (d28.fuel+1) :=
  dagShiftLower (width := 25) (mask := d28.mask) (stock := d28.roots)
    (goal := resultWord d28) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([(0x2,0)],[(0x8,1),(0x200000,15),(0x800000,16)])] b25 (by decide +kernel)

def d29 : SearchCertificate := {d25 with mask := 12583296, roots := [384, 4194432, 8388864, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b29 : Lower d29.mask d29.roots (resultWord d29) (d29.fuel+1) :=
  dagShiftLower (width := 25) (mask := d29.mask) (stock := d29.roots)
    (goal := resultWord d29) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([],[(0x180,6),(0xc00000,16)])] b25 (by decide +kernel)

def d30 : SearchCertificate := {d0 with mask := 426400, roots := [416, 32800, 131200, 262400, 425984]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b30 : Lower d30.mask d30.roots (resultWord d30) (d30.fuel+1) :=
  dagShiftLower (width := 25) (mask := d30.mask) (stock := d30.roots)
    (goal := resultWord d30) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x40000,0),(0x100,7)],[(0x8000,12),(0x20000,9),(0x20,5),(0x80,2)])] b0 (by decide +kernel)

def d31 : SearchCertificate := {d12 with mask := 14057888, roots := [416, 425984, 1081376, 4325504, 8651008, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b31 : Lower d31.mask d31.roots (resultWord d31) (d31.fuel+1) :=
  dagShiftLower (width := 25) (mask := d31.mask) (stock := d31.roots)
    (goal := resultWord d31) (oldMask := d12.mask) (old := d12.roots) (oldGoal := resultWord d12)
    [([(0x948000,0)],[(0x420000,1),(0x120,5),(0x80,6)])] b12 (by decide +kernel)

def d32 : SearchCertificate := {d25 with mask := 294921, roots := [9, 32769, 262152, 294912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b32 : Lower d32.mask d32.roots (resultWord d32) (d32.fuel+1) :=
  dagShiftLower (width := 25) (mask := d32.mask) (stock := d32.roots)
    (goal := resultWord d32) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([(0x1,1)],[(0x8,1),(0x8000,9),(0x40000,11)])] b25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d33 : SearchCertificate := ⟨16220655,[15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640],8,1044,11,13,17,5,#[#[0xb80002f80001f800,0x5d80003f80003,0x6d80005f80005e8,0xf80006f00006e800,0x7a80007980006,0x7e80007d80007b8,0x500100f00107f800,0x131000102000101,0xf00249a8014960,0x400218f002015002,0x231000219500219,0x31a80231a0023148,0x6002321802321002,0x24a080249a80249,0x6210024a18024a10,0x300f0037a2002,0x331480331400331,0x4a10033218033210,0x400400f0047a2003,0x402000401500401,0x3148043120043100,0x600431a80431a004,0x432700432680432,0x92800449a8044960,0x480531000501a005,0x600f00600900631,0x3100061a080618a0,0x631a806314806,0x701500732080632,0x3150073100070200,0xa807496007326807,0x84a68074a600749,0x31a8083148083100,0xb00831b80831b008,0x861c0084a000849,0xf0090090096208,0xa00901b00901a009,0x919400918e80918,0x3100091a08091948,0xb00931a809314809,0x949b00932080931,0x900a61c0094a00,0xb00a00f00a00e00a,0xa18e80a18a00a01,0x31000a1a080a1948,0xb00a31a80a31480a,0xa49b00a32080a31,0x1500b00f00b61c0,0x400b02100b02000b,0xb1a100b19500b19,0x31480b31400b3100,0xa80b31a00b31500b,0xb32680b32100b31,0x4a080b49a80b4960,0x100b4a680b4a100b,0xb7a200b62600b62,0x61c00c31b00c7a68,0x900d62080c62000c,0xd18a00d01b00d00,0x19480d18e80d18e0,0xb00d31b00d1a080d,0xe01400e61c00d49,0x31400e31000e0210,0x680e32100e31480e],#[0xe7a200e4a100e32,0x1a00f7a680e7a60,0x600f31480f31000f,0xf7a600f7a200f4a,0xe0100090107a68,0x101002001000f010,0x1018e81018a01002,0x19a8101948101940,0x101a68101a0810,0x1031a81031481031,0x4a10103268103260,0x40117a20104a6010,0x1102001101a01101,0x3140113120110260,0x601132401131a011,0x1162c0114ac01132,0x1a01200801292c0,0xa01301a01300e013,0x140140144a001331,0x19b81419b01418a0,0xb814314814310014,0x1761c81461c01431,0x140180080184a00,0x101919a01900e019,0x1a32101931a0191a,0xf01b4a101a19a0,0x401b18f81b18a01b,0x1b19b01b19481b19,0x31081b31001b19b8,0xc01b49b01b31b81b,0x1c1a101c19a01c61,0x31a01e31b01d3210,0x1f19501f32101e,0x1f31a81f31501f31,0x49601f31b81f31b0,0x102061c01f49b81f,0x213100214a102032,0x32102131a8213148,0x247a20214a1021,0x2a49a0264a10244a,0x61c02b19a02a0080,0x482c31002c18f02c,0x2c49b02c31b82c31,0x32102d31a02d61c0,0x202e32102e7a202d,0x3218f03149a0307a,0x1a0320140320080,0xf0333200321a0032,0x3318a03301403300,0x19a83319a0331948,0x10331a08331a0033,0x333148333100331a,0x1a03400e0347a20,0x60341a003419a034,0x354a003431a0341a,0x18e83518a0350140,0x3519b035194835,0x351a10351a08351a,0x61c0353148353100,0x10373140377a2035,0x3919503931a03832,0x31a8393150393100,0x203949a839496039,0x3b31003b32003a7a],#[0x4a003f7a203b3148,0xe84118a04100e041,0x4149604119584118,0x31a04349a8414968,0x4045320044020044,0x4919a0461a004519,0x19b84b01b04b31a0,0xa04d00e04d61c04b,0x4d32604d31a04d01,0x18a04e01404e4a00,0x4e1a084e18f04e,0x4e32084e31484e31,0x31a05032004f61c0,0x567a20544a0053,0x5731a0574a085632,0x4a005862085731b0,0x59320059314059,0x5c62605a4a605a4a,0x7a205e4a105e4960,0x40604a005f02005f,0x601a006019406001,0x88610040614a00,0x586100e86100e061,0x6118a06101a86101,0x19a86119586118e8,0x686149606131a061,0x6332006200e06249,0x4a006419406431a0,0x486518f06518a065,0x6519a86519506519,0x31a8653158653100,0x661a0066496065,0x6931a0693200684a,0x4a006a32006a4a00,0x606e32006b31406b,0x7102007001407049,0xe8710098710040,0xa87118a07101a871,0x7119a87119587118,0x1a00724960713150,0x407531407319b073,0x793150761a007619,0x31407b32007a31a0,0x607f1a607f01407f,0x8019a08000e08062,0x62608032608031a0,0xe08118a08100f081,0x8118f08118e88118,0x1a08811948811940,0x881314881310081,0x8261c0814a008132,0x18e08201a08200e0,0xa0834a6082194082,0x8319488319408318,0x3100831a088319b0,0x88361c08349b083,0x8432608419a08462,0x19408518e0856260,0x864a608549a085,0x873148873100874a,0x62088761c08749b0,0xa08962608831a088,0x8a62608949a08931,0x31a88a31508a3100],#[0x608a32088a31b08a,0x8a61c08a4a088a49,0x62608b32608b6208,0x608e62608c4a608c,0x9062608f4a008f4a,0x49a0916260904a60,0xc0946260914a6091,0x9961c09931409761,0x1409b7a209a61c8,0xb09c00809c02009b,0x9e18a09e31409c19,0x19a89e19589e18e8,0x409f49609e31509e,0xa01a00a01a009f19,0x140a53140a24960,0x40a518a0a501b0a5,0xa519b0a51948a519,0x61c0a549b0a51a08,0xa0a66208a56200a5,0xa61940a618e0a601,0x3100a86200a749a0,0xb0a83208a83148a8,0xa96208a861c0a849,0x7a60a93260a931a0,0x10ae49a0ac6260aa,0xb000e0b07a20ae32,0x4960b018e8b018a0,0xb061c0b04a08b0,0xb13260b16208b062,0x6260b231a0b26260,0x20b561c0b37a60b2,0xb70260b701a0b77a,0x40b84a60b73260,0xa8b80148b800e8b8,0xb818a0b80208b801,0x31b0b81a08b818e8,0x40b961c0b83200b8,0xb91a60b91940b901,0x88ba0040ba4a60,0x48ba00e8ba00e0ba,0xba18a0ba0208ba01,0x1a00ba1948ba18e8,0xc0ba3200ba1a08ba,0xbb1a60bb00e0bb61,0x3200bc1a00bc3260,0x60bd19a0bd1940bd,0xbe18a0be4a60bd32,0x1a00be1948be18f0,0x8be3100be1a08be,0xbf19a0bf61c0be32,0x4a60bf3260bf1a60,0x60c03260c01a60c0,0xc13260c11a60c14a,0x31a0c43260c34a60,0x10c64a60c54a60c4,0xc661c0c631b0c602,0x140cb61c0c97a20,0x60cb1a00cb19a0cb,0xcc0200cc01a0cc4a,0x6260cc1a00cc19a0,0xe0cd0140cd7a60cc,0xce7a60cd1a00cd19,0x3260ce1940ce18e0,0x60cf3140cf4a60ce],#[0xd13260d17a60d07a,0x19a0d93260d26260,0xa0da1950da0150da,0xdd0040dd31a0db31,0x18a0dd00f8dd00f0,0x8dd3100dd18f8dd,0xe218e8df3158dd31,0x1b0e90140e931b0,0xa0eb1940eb19b0ea,0xf20140f031b0ee19,0x18a8f318a0f319a0,0xf31958f318f8f3,0xf44960f33158f331,0x1948f518a0f519b0,0xb0fc61c0f531b0f5,0x261e0ff19a0fd19,0x31010631b10419b1,0xc11931a11031a10e,0x1b31b11b49611a61,0x61c11f61c11b4961,0xa12731a12218e121,0x2801a12819a12701,0x2012b01a12b19a1,0x492c00f12c00412c,0x2c01a92c01a12c01,0x31012c18a12c01b1,0xa12f19a12e61c12c,0x2f31512f18e92f18,0x18a13161c12f4961,0x413761c13118e931,0x3819a13702013701,0x19413a31a1380201,0xa13c31a13b19413b,0x3e00893e00413e31,0x1a93e01a13e00f1,0x13e18a13e01b13e,0x4319414061c13e31,0x49614318e94318a1,0xa15631a14f61c143,0x5900995900415931,0x19495918f95918a1,0xa16a19515b310959,0x6c31a16b1a016b19,0x916f00416f31a1,0xa96f18a16f01a96f,0x7e19417131016f19,0x1a18b31b1834a01,0xe19019418f31a18c,0x9131a19001519000,0xf9910091910041,0xf99118a191014991,0x9131019119499118,0x1a1920151923109,0x19302019331a192,0x9619519619a19532,0x3201971a019731a1,0x919c310999310199,0xa219a99c18e99c00,0x19a9a419a1a31951,0xf1b431a1ad3201a7,0xc101a1b80141b718,0x201c918f1c418e1,0x1cd4a01cc0141cc,0xd10141d14a01ce1a],#[0x31a1d24a01d11a01,0x61d318e9d318a1d3,0xd54a01d41941d449,0x4a01d53141d51941,0xa9d618f1d618a1d6,0xd631a9d63101d619,0x4a01d71a01d74961,0x61dc4a01da3201d9,0xdf0081df00e1de49,0x18a1e43201df00e1,0x61e431a9e43101e4,0xe61a01e549a9e449,0x3141ef1a01ec4a01,0x20c4a0201320200,0x1a00ea1a00421a4a,0x18e21b18e21a01aa,0x21f19a21e31021d,0x253102234962201a,0x152280042283102,0xa22849622801aa28,0x2a00e22949aa2849,0x31aa2b31022b49a2,0x22c49aa2b49622b,0x314a022d62022c1a,0x823361c23119b2,0x23e320239314234,0x4518a24500424562,0x49a24549624519aa,0x2474a024649aa45,0x4f61c24b4a024862,0x3202541a02546202,0x25901425919a258,0x5a02025a32025902,0x32025b02025b3202,0x2634962611a025d,0x6701a26732026402,0x1426800e26819a2,0x42693202681a0268,0x6900ea6900926900,0x18a26901aa6901a2,0x426a49626919aa69,0x6a1a026a02026a01,0x1a026b02026b3202,0x426e1a026d32026b,0x7032026f32026e19,0x49627261c2704962,0x27a1a0279020274,0x8032027e32027a1a,0x49628018a28001b2,0x2851a028561c280,0x9c32029901a29832,0x1429d62029c01a2,0xa2a20182a24a029d,0xa71a02a36202a201,0x18e2b06202aa1a02,0x42b619a2b219a2b1,0xec0042ec4962b600,0x142fc4962ec18a2,0x43011942fe18e2fd,0x718a30700430719,0x19a32c18e31b4963,0xa33301a33000f32f,0x4319a33d19a33719,0x1a35519a34400e3],#[0xa38831438701a37d,0x9c49638b01538b31,0x4963a031a39d31a3,0xa3b801a3b719a3aa,0xbe19a3bc19a3b801,0x4963be3103be0043,0xa3e219a3c301a3c3,0x83f001]],#[#[0x356011c806540019,0x5602e2415ca08360,0xc045bc1ea20e2906,0x60c02dd4164509a,0x80883be41b740d15,0xa8844c420ec10320,0xc474a2362117208,0x84d8426441256891,0x52d228c513a609c0,0x7442b2415710aa0c,0xc42d2216428af945,0x82e0616f08b6885a,0x2fe217d10bd0c5d8,0x32718c68c394604c,0x41b518d89068223,0x41cd50e31c6f1437,0x1e430ef9476c83ae,0xf910fb887c0e3d46,0x8ff847f443f621,0x2901848044402020,0x907a8828a4121204,0x1108880443842191,0x7888ac8452222429,0x8c8d864682231191,0x8908247a523c091c,0x93da496424911219,0x8d84c0325e112e08,0x884ee32732137909,0x250a5282193f109e,0x53222971145b0a28,0x5012a6115284a6d4,0x402af195514aa425,0x22b5095988ac8256,0x2bc195d84ae0656c,0xd6596894b11a57e5,0xe41758cb98a5c252,0x297ec0be485ec32e,0x18d0cc54a624330d,0x9598c9c8646431d3,0x494d14866b033121,0x84d3c469e034e09a,0xcd5c06a8335211a8,0xd9066c0435e11ab9,0xb166d6136819b384,0x86fe937c19bb94d,0x8726438f21c60ce2,0x74e83a229cd9ce5c,0x7643b819da10ebca,0x6b3c721e288efcc7,0x43e719ed34f58879,0x3fe39f9acfb8a7d4,0x191a08a1034880a8,0x1221235080883844,0x2222910ddc86a243,0xa2c1514ca89a6449,0x340d18ca8c0345d1,0xc991d488e2446b32,0x911fc48fe047f023,0x5229e90e34851240,0x278293a149a1a4c8,0x9c294c14a31a4f91,0x8495404aa0254092,0x496214ae1a56092a,0x96c14b50a5a052c8],#[0x8024b8425b852dc0,0x214c712630530889,0x24cc0a6601328499,0x4d30a688933c499a,0xd5026a0535009a80,0x8126b0935809aa14,0xa6f0537049b424d,0xa708938409c014df,0x748539c49cc14e31,0x5813ac09d414ea02,0x53ac29d604eb027,0xd3c409e014ed1a76,0x3d449ea04f40a788,0xe029f004f8027b85,0x449f624f9127c813,0x2a06a501127f893f,0xa2e251132870d434,0x40351f0a8f05464a,0x835272a928948c4a,0x45322298094bc2a5,0x54d129f3d4e88a6c,0x5742aa895448a9e2,0x51ab1895844abe25,0x2b6815ac4ad0356,0xab7015b80ada156d,0xb8895c02ade156e0,0xc115d84ae825730a,0x560d2b00357c22b,0x56402b1c258d0ac6,0x64c0b2605920ac88,0x4c0b26059302c981,0xc0b26059302c9816,0x2b3025951ac98964,0xb4e159e4acd8d668,0x5835ab0ad5056a04,0x415b202d8856bc4b,0x5b502da816cc4b6,0x5b60ada856d40b6a,0xb70adb816dc0b6e0,0x90adc816e02b7005,0xadd016e80b7405b,0xadf056f04b7615ba,0xe61170d2b8035bf0,0xc8975c4ba835d022,0x897892bbe35db22e,0x57c80bde35ed12f5,0x7d42be815f30af90,0xec6bf415f90afb0d,0x80c0445ff1aff057,0x2c1016070b030581,0xc1e160d13050d824,0x2016100308018400,0x426110b08818440c,0x615030a818502c2,0x615030a818540c2a,0x17030b058542c2a0,0xb030d818644c2e26,0x30e0586c2c36061,0x3108587c4c3a261d,0x14858986c4826221,0x9218bc6c5a262a1b,0x8d8fc4c7a263a1b1,0x593c6c8e86441b20,0x95c4cac16531b290],#[0x802cb4665a032c85,0x40cc816621330859,0x4cd0366613328599,0xce2166f1336899ac,0xea16740b39859c82,0x678033b859d82c,0x167a0b3c859e02cf,0x67e0b3e859f02cf6,0x85134091a002cfe1,0xc134509a242d0e26,0xb4785a3c0d1c168,0xb4a89a486d221690,0x4c05a600d3006970,0xc81a640d32069903,0x91a640d320699034,0x5a804d3c269d0b4c,0xaa42d4a46a313510,0xb42d5a06ac0b5509,0x82d6066b0035709a,0x4d7c26b92b5b89ad,0xd8826c4036109b00,0xa036ce13658db18a,0xe16d5136a05b4c2d,0x16db0b6c89b602da,0x6df0b6f05b742db8,0xe4137201b884dc02,0x20b7809ba10dcc26,0x2b7b05bd42de626f,0xb7e89bf40df816f7,0x8101c004e0006ff0,0x305c180e08270213,0xdc246e1017070b8,0x1c542e22470f1386,0xc58ce2c0716038b0,0x7c4e3c171d0b8e05,0x10e484722139085c,0x4e7447352b9815ca,0xe8a77421ba009cf8,0xb217561ba721d304,0x8275b0bad81d682e,0x27631bb00dd784eb,0x76b0bb489da02ecc,0x7713ba89dcc4ed87,0x11bbf0dde88ef217,0x2bc591e1c8f08378,0xbca85e540f28178f,0xcd05e604f2e17960,0xe89e702f38079b0b,0x5e842f40179f0bc,0x5e984f4827a30bd1,0xeac2f5417a90bd40,0xcc2f6227af13d60d,0xc2f6c17b413da01e,0x2f7607b913dc05ed,0xf7e17bd13de05eec,0x8a17c21be085f002,0x217c903e30df180f,0x7cb03e581f282f9,0x7cd03e605f2c2f96,0xcd03e681f340f9a0,0xd03e681f340f9a07,0x3e681f340f9a07c,0x3e681f340f9a07cd,0xe681f340f9a07cd0],#[0x681f340f9a07cd03,0x81f340f9a07cd03e,0x1f340f9a07cd03e6,0xf340f9a07cd03e68,0x340f9a07cd03e681,0x40f9a07cd03e681f,0xf9a37cd03e681f3,0xfa217d00be801f40,0xa407d203e901f480,0x417d203e901f480f,0x27d403e985f4c0fa,0x7da13ec09f584fa8,0xe113ef0df704fb80,0x333f181f8c0fc607,0xbf485fa40fd207e,0x3f585fac0fd607ea,0xf901fc04fdc27ec1,0xa01fd00fe807f213,0x1fd00fe807f403f,0x5fd42fea07f40bfa,0xfdc0fee07f703fb0,0xdc0fee07f703fb81,0xc0fee07f703fb81f,0x2fee17f703fb81fd,0xff417f90bfc81fe0,0xfc17fc13fe01fec2,0x7ff0bff81ffc0f,0x802140086000300,0x8061402860103008,0x90c048202410101,0xe040686030301428,0x40782038301c080,0x4078203c101e080f,0x78203c101e080f0,0x80603c301e080f04,0x8204410220811040,0x2044102208110408,0x441022081104088,0x48102408110c0882,0x8102408120409020,0x1024081204090204,0x240812040902048,0x2408120409020481,0x608120c090204810,0x81304098204c102,0x815040a0604c3026,0x150c0a82054102a0,0x60c0b02058102c08,0x1c0c02060102e181,0x40e0607010361818,0xe82074103a081d0,0xf06074303a081d04,0x20801040081f0c0,0x2084304018200410,0x981044482204110,0xa0304e1827041306,0x4105208290414820,0x3054182a0414860a,0x5a082d0416060ac,0x5a082d0416820b41,0xc282d0c16820b410,0x18330419060c0505,0x838041a120d01066,0x3b141d060e430701],#[0x11420060f8507a18,0x423821145086284,0xc238611c108e0847,0x2486124109208480,0x6821303096184a0c,0x86138309c084d0c2,0x214810a408501427,0x14810a4085204290,0x4c30a60853042906,0x10a80854042a021,0x10a80854042a0215,0xa81854042a02150,0xb008570c2b061543,0x858042c0216010,0x858042c0216010b,0x858042c0216010b0,0x58042c0216010b00,0x8042c0216010b008,0x42c0216010b0085,0x42c0216010b00858,0x2c0216010b008580,0x10b0085804]],#[#[0x81bc0040be00003f,0x600607f00203bc00,0x505f00282f401017,0x7401c1b600c0bf80,0x140df00906f00403,0x7740483b601c1d60,0x2c1e70140ef8080,0xf780c07b00603d4,0x783f40381f601a,0x403c0200ff80f07f,0xe01302000900a804,0x98cd204865502231,0x6a02a92c01431040,0x1700f40b25040592,0xca006463c03002a0,0x3862001b19500d0,0x31a80f18d0074c52,0x84c8604064201f,0x894102349a81124b,0x1013250c09528404,0xa403c050f4402762,0x2802a3104148c780,0x1598d00b0c520566,0xc8605a64282c31ac,0x82f621017a5080b8,0xa00c403c060f44,0xc068040033015019,0x31954190ca20c463,0x900d4c4106833483,0x7063403731481b18,0x20c1c19000e4c6a0,0xecc9a07464c8393,0x93503d49601e1938,0x1fc9420f928207c,0x4c4108032804001a,0x284231a82118a410,0x28c5011003c08601,0x5208e6200461a082,0x4a32002498d4120c,0x1001300540966410,0x9a33484c1950268,0x32682798a8138c41,0x414926a0a292c050,0x894d0534a6429250,0xa82b18a4154c400a,0x64c6e0b063605731,0x3805b4a002d24d81,0x2f00481758820b8c,0x6c0c003405f00f0,0x6318e8310c50184,0xd041946520c8328,0xa0d0629067310033,0xb32083518d81a4c6,0xe01b52800d893606,0xe001c06f00903730,0x8a03900d81c403c0,0x1d46520e831d0731,0x62907731003b0d04,0x83d18d81e4c6a0f0,0x58700f893607b320,0x7f01503f00781f,0x10ca020408410004,0x4010834208319504,0x8731484318a0214c],#[0x8d4224c6811062a0,0x11864d08b3210451,0x4a084724d4235258,0x824529a12094208f,0x8f44093626049310,0xb04b18d8255e9a12,0x6188012ec3889649,0x3609a00904cb1042,0x4e8c702706281360,0x68213e32909e18e8,0xa249b05098d8280,0x8108290050146c38,0x114a3428a419a052,0x831485398a0298c4,0xa2a0c6b14e6340a,0x569420aa32685499,0xa60563d122ad8841,0x2bc06815cf4d0ad7,0x6290b03104578ca0,0x5925322c4c6a162,0x1e98166f448b2626,0xc0b600905abd342d,0xc81002e003c16e01,0x3a1763140ba02105,0xbe19485e8ca02f06,0xd3430068217e3350,0x1866290c23100608,0x3268629930310c6a,0x32129818e9420c6,0x60340ca014064bd1,0x4066813033008019,0x2c6811983348ca19,0x280ce3124668d323,0x681900340c6819e6,0x2b01a464c0d13244,0x8d47ac06a316034d,0x80d03580201ab258,0x81b20340d800e06b,0x700906da500368c6,0x503700511b201e8d,0xbe3370de19b06e8c,0x1a87098a4380c401,0x38d8701c46370db3,0x3280dd01a07230e4,0x4700ca03800691ba,0xc6681c20400da014,0x80e6008072a50236,0x48cd03a00381ce02,0x841d66340ea1a107,0xed19a07300403b0c,0x7839c0241dc9420,0x1e231f0f018a0778,0x19b0798ca43c8650,0x43d8c401ea3370f4,0x29360f831b87b988,0xa07400703e98701f,0xf4c841f83420fb19,0x340fe31b0780c703,0x748078400c841fe6,0x6541f631e0f218e0,0x1033150811880404,0x18dc414c6c208635,0x210937107496083,0x31940768c7042587],#[0x8428c841fe6280f,0xe831c0ea00f085a5,0x1488618803f063c1,0x43cc8421c63510d3,0x3281117a20882508,0x8518d0400c501ea,0xc050218636102314,0x21124a008699083a,0x924d0410c6822694,0x501fc6200ee18f08,0x1449a08598a4414c,0x8d03f46501d80281,0x22693410e3200831,0x19408a24d03e4650,0x4540202126340fa,0x31e11761c08b0cd,0xb88d18a4464c4023,0x7587023893611b31,0x4211e31a48b0c704,0x909908481e8823e6,0xc50244f449214a10,0x91c31448f98d047c,0x988049063c246934,0x824062911d31408b,0x500849018d6474c6,0x49c06824c02812,0x4c0121293200940d,0x8a09580a04a803d2,0x4b866825a32912c1,0x3411301a00978cd4,0x89998804c8684262,0x803826af44134314,0x13819a09b80d04d,0xd98d04e869827234,0x3924e01213c4a009,0x3d01449b807a4ac0,0xca44fc63a27c3141,0x28233612919a8a00,0x1a10a18d04508680,0x4518c5228a620144,0xf4414761c09e18d,0xe09f00d04b003829,0x24c5127c32892c18,0x4014a3214a498d05,0xa598d24fc66827e0,0x63827001e94b3200,0x14c19549c8c7a4b8,0x98d4538c5429a620,0x82a29351504960a7,0x2009680a0549e8,0xd24bc65125031c14,0xa664014b3144948c,0x1a09d00784c00382,0x4e863d26031c1420,0x6291543104a10ca2,0xab3d12554c6a2aa,0x4650286040131014,0x413200e4a18cd24c,0x20ca24c863828803,0x5128a32814501a4a,0x543204a698d0534c,0xcd05180802760281,0x2aa64c94f32049e0,0x2009a80a055d280],#[0x252066926a328148,0x1c9523200a918d,0x58ad0c745646282b,0x7525a2b892c15b19,0x1c1590140af24d45,0xaf98d05680692b23,0x6502c26401600200,0x16419a0b18d00588,0x98d05880382c0010,0xc2c20121653140b2,0x719b8b20c5059806,0x7058c0382d0c3816,0xd663416a01a0b480,0xf0b6a5005b0c982,0x5bc6282dc02896a0,0x6201711a08b80c78,0x8b698d45ccc522e4,0xc0682eac38174320,0x1763204b78ca05b,0xb98d25c06682e004,0x682e20409773200b,0x721940b900d25c46,0xcd05cc0802d60289,0x2f09401773144b68,0x140bcbd105d8c40,0x25b06502e804016c,0x694117a3204ba0cd,0x8be98d85f0c682f,0xfd2802f862817e62,0x401813200c018a05,0xc1a5305f4c503049,0xc403006281846260,0x1813150bf98a45e8,0xa50061525830662b,0x82fc62917b3100c2,0x64a10c218d4608c6,0x62008030ef4418,0x1632818a0140c4a5,0x40c6a5006306803,0x64003831e01118e0,0x351920158c88074,0x8ca8c74650628326,0xc6832e335196195,0xc19a4968cca4b066,0x700a0670c8033601,0x5031e03419d31a0c,0x8a0090cfa5006786,0xc5066c0543200281,0x3443291a118f0d00,0x3100d20cd468c654,0x69cc6a34c62b1a5,0xc31c19101a0d424b,0x80d525006a468033,0xa465032603418800,0x1c1940140d525006,0xc580706acc803403,0x28035863419501a0,0x1ac3140d10ca06b5,0x8c706bd28035c640,0x83626401b03140d1,0x41940cb80d063003,0xa06b528035c6341a,0x1a01e1890090d818,0x8a0ce00a86600503],#[0x6a866a33e31d19d1,0x62a1af3148d59880,0xd924b06b4c6a362,0xc0503649401a8194,0x31b50040da01006c,0xc00d46dc03a36c01,0x563743151b918a0d,0xbd3150de0cd46ec6,0xcd86fc68037c92c1,0x36a0101c13140e00,0xe0d98040708650,0x870c68038431c1b7,0x1c1b40080e218a,0x40e298d070c65037,0x1cc5038c6401c531,0x1c1c631a0df80707,0xe398a070405037a0,0x6983900281be00e0,0x1cb00e0e53130724,0x1930734c68398334,0x83a001e1cf6260e7,0x318e8e90c7074462,0xa47546503a831e1d,0xb06201d71a08eb0c,0xa00ed1904764c523,0x7740383b8c381db4,0x3281df18e0ef00d0,0xe400487852983c0,0xc6503c43141dd01b,0x11e519b0f20ca478,0x424d879cc403cc34,0x383d4c411e961c0f,0xeb19a0e8010072c0,0xd07b58983d864c1,0x3de3281ee18e0ef0,0x1a0f8a5307c1268,0x7c92803c431c1d1,0xc3361df01b0e900d,0xb0fa18a47ccc403d,0xdd8823ecc381f549,0x4c1f831a0e981007,0xfd18d07500803f2c,0x3c3f8c4c1fb49a0,0x1e001b0ea80d0730,0x8cd87ac63c3c631c,0x43f66291fd3100f7,0x31b0ff98d47f8c5,0x480925840264120,0xac4120461c101a5,0x140f20ca07580804,0x81d89840c64c1f83,0xc4c2084a60f28c70,0xeb8100724038412,0xd89840c6341e6194,0xc1fd3140ec00d081,0xc810073405041494,0x803f66341fa3140e,0xff31a106313082d2,0x1308352984169341,0x41e9342003141073,0x14108b130841298,0x7b06503b40401ce,0x8c4c20d4a010098d,0x40f80cd07a065041],#[0x2803c41e9341f531,0x361db01a0e780a87,0xf88cd87b46543c20,0xc543f26291f23100,0x20732090418d87f0,0x24d883926a41492c,0x424c3820c4a0908,0x431a0fb18a07a465,0xa07a8650424c4c20,0x1264020531a0fb98,0x1c10998a08452804,0x859e8842ac392146,0x1021802010b80a0,0x10d98a086866c432,0x463a438314219015,0xa21f19a90f0cac87,0x10ca088525844062,0x3842e0102231a011,0x254961120d008886,0xca088c6384300102,0x4360282263141120,0x18e11318a0880638,0x8a006c44e028221,0x632922a1941148c5,0xb1168d048b066c45,0xc188045ec3822e49,0x34a28014118b1048,0x1a0ca08cc6384640,0x65045201c23549a1,0x23301b11b31028a4,0x98828d066d454328,0xc47264123831491b,0xc62091db0e08e926,0x308f4c6945633423,0x5801c23f7a611f19,0x1412031328b06504,0x8f8c5145a33422d0,0x334a2e19451f18d0,0x120a4d28e8c5146a,0xcc5145e33422f014,0x423001451d98d08e,0xf98a48d8c4146033,0x88484642a3f31a91,0x3119a11880a090de,0x9028f0c68478628a,0x48a31424400e1201,0x4a0923a4b091863a,0x4929880492c38248,0xa31c245014125b10,0x65262530930c9948,0x38c6848c03424d62,0x202507a6127b1309,0x28b0e293cc524986,0x29949232824901a1,0x24a01a528b130945,0x18a4934c41494328,0x84a4f44a5031a928,0x301a5258ca092c06,0x30954c984a804c25,0xb001d25700412b25,0x2092d00d49640524,0x97463a4b831425b0,0x64025f31b12f0d04,0x13100a09858704c0],#[0x52984c834c263194,0xc267008933002099,0x500a49a403a4d001,0x3a4d831426b02093,0x6f1a01370ca49b46,0xe09c4c804e03412,0x4e834c27300e1393,0x1a12b80409d4c98,0x9dcc804ec340266,0x2334278194133810,0x913da5309e8c984f,0xcc06c4d003426200,0x2927d18f13e0c509,0x400d049fc6804fc3,0x8705046412813101,0x26902012c0070a0d,0x8d30a106684f031c,0x50e94c286326142,0xa02012c807094c02,0x30a106504f231c26,0x1494c2893261440d,0x261458d309680385,0x95002051a94c28c3,0x32826b02012d8070,0x1458d00a2066850a,0x6850e94c27a326,0xc28e32613e0c709b,0x798d09b40804c601,0x504dc0402904a614,0x914a614798a09f86,0xd89bc0684aa0122,0x4ec31429202113a0,0x1949430c749fc638,0x89e8682518335289,0xaf4429461c14998d,0x4138010099003852,0x7c03852094c28019,0x1c25600914999309,0x3880d099403c4c00,0x63a4ee31427501b1,0x28d19a9450ca49ec,0x98a4a38c4050e341,0x852cc38290320948,0x43261418ca098403,0xd0a5c05052c94c29,0x3494c2991a014c0c,0x9a14e0100a6c0685,0xa7d89853c34029d1,0x28a9700e1503d30,0x1518d00a88678542,0x46395380342a47a6,0xc2a73261530ca0a9,0x498d0aa4c5055094,0x8054a0402aa7a655,0xa6020155bd32a946,0x932a7466953031c2,0x5440402ad6261561,0xe1571932a88668,0xa8c06853c028299,0xc334aa319454c8c7,0x45538d00a9c08153,0x680515586342ac31,0x34a9f19a1540100a,0x520100a8006955a6],#[0xc49540340aa419a1,0x2af19a15598a0aa8,0x8ca0ac005555e628,0x5646342b1195557,0xf00e15998d2abc05,0x20accc505640282a,0x6c01f2b500f15a00,0x8a55b00aead40545,0xae063f56431d2b71,0x620ab81959590ca4,0x15d98acae8c42572,0x3957492dab9496,0xdab500e5580048ad,0xb8072ad805057831,0x68578336ab201415,0xb100e15e98d8accc,0xa0af4c51570028a,0x566034aba01455c8,0x1b15f00a2acc650,0xb0066c57c0102bf,0x43342c119415f804,0xa1600ca0b0466c58,0xc6505866362c219,0x122c519a16200a0b,0x638c54b186285880,0xc4059232b2c818f9,0x2cc49616598acb28,0xc50b3466c58a31e,0x5a06362cf194967,0x618e1668ca0b4587,0xa0b1c65059c32a2c,0x983282cf19a1648c,0x81690cd8af80205,0xb486505a63342bf0,0x3362d461e1698cd0,0x16a8c78b58c6c5aa,0x863858001c2d7310,0xc2d73151650c70b4,0x60c70b58c5059631,0x3858631c2cd18e16,0xc200e16c18d0b040,0x8d0b60c505a631c2,0x5b26342d018e16c9,0x61c16c18d0b44638,0xb70c6c5b692c2da,0x86282de61c16ea4b,0x496d9880b6863c5b,0x806385bec382de31,0x282e131a16f98d0b,0x718cd0b880685c03,0x385ca3342e401a1,0x2e300e17200a0b88,0x8100b980685ca028,0xd5c601d2e8004173,0xb01a17500a4ba403,0x50bb406c5d80352e,0xe0c382ef3101770c,0x145710040ba00385,0xb980245e2334ae30,0x62a2f318e9790c50,0x17b30e0bd52585e8,0xc0245e23282ea014,0xd2f718a1758070b9,0x600a0be58705f031],#[0x505dc01c2ed00e17,0xf319a17b8cd0bc86,0xcd0bc00505f03402,0x5f40342fa01417b0,0x31417e0cd0bec081,0x2bf06505fa040afc,0x40102fa00817f18d,0x417d8040bfc6515f,0x4c686003282fd01,0x402ff19a57e00a0c,0x7e0070c08c686003,0xc506023402fe0141,0x3040089818020c08,0x80a4c1403d5ca01d,0xa60c034b05015172,0x918a18400d8c1c06,0x80bf86535fc31d30,0x16c38b0a49618518,0x141818072ba00206,0xb900206183283040,0x31cae50145750072,0x5828072ba4020618,0x80395fa012aeb008,0x930e18e9868c50c1,0x830e0c3d25860232,0x2060e028aec00e18,0x900e1840072bb40,0xd02bf805061a3343,0x5de01c30231a1870,0xe1878cd2c28051,0xc30068616028af0,0xa31caff18e18898d,0xe18898a2bd06395e,0xc46385e201caf618,0x1cb0d18e18680a2b,0x808ca0c380686000,0x685f201c31231a5,0xb1019457c8c70c40,0x1902c08650604034,0xe628013313004189,0x618f98a8c52c5003,0x86c54c4062e32931,0x26010b1731498c18,0x8e58a0070c646546,0xc6003962a01c3191,0x62831a19a58b8070,0x18d8d02c68651634,0x4c6963402831c31a,0x831a00e18d80a0c7,0xf0020c74c5063802,0x2864003531f00918,0x1c194d8e0c74c846,0x4b0c8cc406443353,0x63e02831e00e591a,0xe19000a0c90650,0xc90639638028321,0x4028b1b00e18e98d,0xa19200d2c8c05064,0x9528163a32831d01,0x2832631b19298d0c,0x9380d0c98c5064a6,0xc6864e01c32831a1,0x3291941940cd0ca0,0x18d0cac05465401c],#[0xe65c01232d004196,0x118a19800a4cbc03,0x80ccc65266431f33,0x5401033531099a18,0x1a19b80d0cd80546,0xcd80386560103383,0x1c33a32019c8100,0x19c18d0ce405466e,0x65467633432d008,0xc32f00e19e98d0cf,0xf9900cf868067831,0x6867c32a33000e19,0x2c0089948020cf4c,0xc50ce005267401f3,0x67a32933f18f99d8,0xe1a09884d00c40,0xcd4038680634334,0x631d3420091a0990,0x41948070d1066a68,0xb403865802832a01,0x2a34201519700a0c,0xa38cd4d1866868a3,0x6506600283270081,0x3430141988070d18,0x80a0d20c8068a31c,0x468e32a344015199,0x801419b80a0d20c5,0x70d24c6867601c33,0x9262833d01419400,0x1a1a498d0d186386,0xd2c05069431e3493,0x1c34c01a1a58048,0x1a68c78d34638698,0x802069c31e34c008,0xc34f0201a70d00d2,0x8a500d4005069e01,0x806a43403500081a,0x534a01a90ca0d4d2,0xa0d4cc806a201c3,0x6ac9403551a01aa0,0x18e9ac0c50d5cc68,0xd6c6506b492c359,0xc62835d1941ae250,0xa1aa0048d7d2806b,0x8463c6bc31d36018,0x353633101b10cd4d,0xad8c70d952586c86,0x6506ce9403661a01,0x36018e1b3a500d98,0xca0d746386d0640,0x6aa01c3694a01af,0x600f1b4a500d8865,0x78d7063a6ae31435,0xd062036719a9af8c,0x8e1b524b0da4c6a6,0xda92806ca32835a1,0x1c36c0081b58070,0x1b600a0db8c806da,0x80506da02836b008,0x36f18a1b580a8db,0x924b0dc4c6a6e062,0x806e834037349a9b,0x741941a78040dd52,0xca0dc86506de31c3],#[0x6a001037519a1b98,0x1a1bb0d00d50068,0xd440386ec328355,0xe62836c0141ab00d,0x41bb8c70db40506e,0x600506ae02836e01,0x343771941ac80d0d,0xae80d0d700686b60,0x506be03435e01a1,0x3783201b080d0d80,0xd0d480386f2940,0x6f063437618e1b1,0x401a1b80c70d8c05,0x70dc86386e231c36,0xcc03437931a1b98c,0x8e1b380d0dd06386,0xde92806d00283751,0x93436901a1a980a0,0x1bd2500de0c506f4,0xc0106f262837a4a0,0xc37d01a9be0074de,0xf0040dfc6386fc31,0x406f601e37f18f1b,0x7c0141c08cd0e00c,0xc70df40547043403,0x70692c3821951c08,0x19a9c00c50df8038,0xe14c40708620383,0xc0083851a01c20c7,0x61c400d4e1c05470,0x2d26a71493438949,0x3438600e1c60070e,0xc71880e3005471a9,0x26a72092c38f31a9,0x3936201c90d00e45,0xa0e5128070e01c,0x7120283921941c4,0xd18a1c500a0e4065,0xe0e5466c72632938,0x2232838b0141cb30,0xe1cb8040e506687,0xe5c05171801cb970,0x31cb970141cc18a0,0x5c68ca0e34038730,0xc650732640b8e18e,0x83980141cc98a2e3,0xd3102e4465172032,0x69726334b921941c,0x941941ca0070e68c,0xd2e5465072a01cb,0x736008b961a01cb0,0x3101ce8cd4e70628,0xe7925973a635b9c,0x60103a049a9cfa4d,0xe1d13100e8528073,0x74038746940b9c00,0x1439f00e1cf0072e,0xd1a4b0e8863a7423,0x5074001c3a461c1,0x3a56205d08c70e84,0x100e94c68744034,0x74c340ba419a1d2,0x70141d300a0e9cc8,0xea40507503343a],#[0x5201c3ab3201d501,0x201d69900eb00807,0xea803875e6403ae0,0x6403ae01a1d600a0,0x9d40020ec0680756,0xc06a75e0293ad00e,0x3b14961d80c50ea,0x99900ec808076264,0x807666403b200e1d,0xb519a1da00d0ecc6,0xd00edc05076c01c3,0x7740083b93201dc0,0x1a1de0074eec024,0x4efc62877c0353bd,0xc0103c14961e00cd,0x1e18100f0805076,0xdc02078a6403c41a,0x403c60201e10070e,0xe18070f20c8078e3,0xc807703403c60141,0x3c91a01dd0040f14,0x70f2cc80794328,0x7986403ca18e1de,0x40089de8040ed001,0xb0ee006a78e01d3c,0x7c01c3ce61c1e6a4,0x89da8020f2cc807,0xf1406a79001d3b90,0x3353cc18e9e48c50,0x1e08070f3d258796,0x8079e6403cd1a0,0x3b40141e80040f4,0xb00d0ed405075001,0x8076e0343d11a01d,0xb801a1e99900f486,0xd0f486507a231c3,0x7740283d31941dc8,0x1a1ea1900eec068,0x8f4005477a0283bc,0x83353d618a1ea80d,0x81ec30e0f5d2587a,0xfc05077c0343b200,0x403c001a1eb0d00e,0xd48040f5c6807a83,0xc807b23403c201a1,0x3c301a1d50040f68,0x8ca0f100687a2340,0x875601c3d11a01ec,0xc0081ed0ca0f1406,0xf4868078c0343a,0x8e0343a60081ed19,0x81e90d00f646387,0xf2006875a01c3a70,0x103da1a01e98c70,0x1e480a0ebc03875c,0xc06876601c3ca01a,0xc3d50081e600d0f2,0xc18a0f380807ae31,0x807b60343b100e1e,0xdc1941ed8070f70c,0xa0f798807ba0343,0x7be0343e04a01ef8,0x1a1f000d0f74050,0xf880687c20303de],#[0x83403e10141f1b10,0x41f10072f6c0207c,0x946817be0283e301,0x40be00141f28c70f,0xf318d0f98c507ccc,0x697b831c3e501a5,0x3e718e5f20ca0f90,0x78fa46687d0334,0x87d231e3e718e1f4,0x80149f50020f9c03,0xd0fa80247d692c3e,0xd201cbe800e1f48c,0x961f68c50fb00117,0xfb40507d80283ee4,0x283ee00e1f60040,0x1f780d2fbc6387de,0x46517de01c3f018e,0xc3f018e1f880d0fc,0x78040fc86517de01,0x387e431c3f100e1f,0xf30041f90cd0fc00,0xc50fc403b7e20113,0x7ea92cbf43101fa0,0x81fa00a0fcc050,0xfc86517e201c3f3,0xc010bf400e5f6804,0xe1f900a0fd40397d,0xd86387ec31cbf218,0x1e3f719a1fb0070f,0xfc80d0fe003c7ee0,0x6687f00103f900f1,0x3fb19a1fd0c78fe8,0x8040fec6687f601e,0xc7f83343fb01a1fb,0xc19a1fc8040ff063,0x40ff40387f83343f,0xfc31c3fe19a1fe80,0x1a1ff0070ff40387,0xffc0207fe01c3ff0,0x1c40001a1ff80a0,0x20098a1000038800,0xc05480200840231a,0xc40201420224b100,0x1807100803880201,0x6880a63440401a20,0x618a2028021018c,0x4101d25980c6204,0x80e028c0600e2028,0x19a2040071020668,0x1024068810034408,0x201040b19a20500d,0xa205807102803881,0x3005281a00840c19,0x3440f49620718810,0x700d103006881a0,0x6882233441001a2,0x40901a2080071024,0x8cd102806882201c,0x814034410008208,0xe00820880d102c02,0xa102405081e31c40,0x1802840b01420500,0x1420780d10340388,0x440508100104100],#[0x1041200e20900d1,0x209804104c050826,0x413008]],52,((((((((((((((((((((((((((((0xb0482a120 <<< 64) ||| 0x304804120a81c200) <<< 64) ||| 0x70781c06070b0142) <<< 64) ||| 0xa050881420050181) <<< 64) ||| 0x404050b004220107) <<< 64) ||| 0x80410010b0002a00) <<< 64) ||| 0x88002000040000c) <<< 64) ||| 0xb05c2a170405c) <<< 64) ||| 0x6170b0502a14078) <<< 64) ||| 0x502212080481e120) <<< 64) ||| 0x404806120b01c220) <<< 64) ||| 0x70401c0c070101c1) <<< 64) ||| 0xe05040140c050a80) <<< 64) ||| 0x4200103004060101) <<< 64) ||| 0x41e00018000400),((((((((((((0xfe <<< 64) ||| 0xf00000f1f00) <<< 64) ||| 0xf0000000f8000) <<< 64) ||| 0x3c000000f800fc) <<< 64) ||| 0x3f0e00707f000000) <<< 64) ||| 0x1f00000ffc00000f) <<< 64) ||| 0xf000003ff00000ff),((((((((((((0xc8c230cc <<< 64) ||| 0x808001084230322) <<< 64) ||| 0x1290a728890c8096) <<< 64) ||| 0xc501544811e00200) <<< 64) ||| 0x80024040406318c0) <<< 64) ||| 0x3c44442000432023) <<< 64) ||| 0x320110c00101081b),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92308804418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92308804418e5) [(0x948000,0),(0x210000,1),(0x4,4),(0x9,5),(0x2,6)] [(0x80,6),(0x120,5),(0x40,4),(0x420000,1)]]⟩
def c33 : List (Nat × List Nat × Nat × Nat) := [cutFact d6,cutFact d13,cutFact d14,cutFact d15,cutFact d16,cutFact d18,cutFact d20,cutFact d9,cutFact d21,cutFact d22,cutFact d19,cutFact d23,cutFact d24,cutFact d25,cutFact d11,cutFact d26,cutFact d2,cutFact d27,cutFact d28,cutFact d29,cutFact d1,cutFact d30,cutFact d17,cutFact d12,cutFact d31,cutFact d32]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r33At0 : treeBlock 0 256 (checkRoot d33 c33) = true := by decide +kernel
theorem r33 : treeBlock 0 256 (checkRoot d33 c33) = true := r33At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At0 : treeBlock 0 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At32 : treeBlock 32 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At64 : treeBlock 64 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At96 : treeBlock 96 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At128 : treeBlock 128 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At160 : treeBlock 160 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At192 : treeBlock 192 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At224 : treeBlock 224 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At256 : treeBlock 256 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At288 : treeBlock 288 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At320 : treeBlock 320 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At352 : treeBlock 352 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At384 : treeBlock 384 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At416 : treeBlock 416 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At448 : treeBlock 448 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At480 : treeBlock 480 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At512 : treeBlock 512 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At544 : treeBlock 544 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At576 : treeBlock 576 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At608 : treeBlock 608 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At640 : treeBlock 640 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At672 : treeBlock 672 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At704 : treeBlock 704 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At736 : treeBlock 736 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At768 : treeBlock 768 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At800 : treeBlock 800 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At832 : treeBlock 832 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At864 : treeBlock 864 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At896 : treeBlock 896 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At928 : treeBlock 928 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At960 : treeBlock 960 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At992 : treeBlock 992 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At1024 : treeBlock 1024 20 (checkNode d33 c33) = true := by decide +kernel
theorem n33 : treeBlock 0 1044 (checkNode d33 c33) = true := (@treeBlock_merge 0 512 532 (checkNode d33 c33) (@treeBlock_merge 0 256 256 (checkNode d33 c33) (@treeBlock_merge 0 128 128 (checkNode d33 c33) (@treeBlock_merge 0 64 64 (checkNode d33 c33) (@treeBlock_merge 0 32 32 (checkNode d33 c33) n33At0 n33At32) (@treeBlock_merge 64 32 32 (checkNode d33 c33) n33At64 n33At96)) (@treeBlock_merge 128 64 64 (checkNode d33 c33) (@treeBlock_merge 128 32 32 (checkNode d33 c33) n33At128 n33At160) (@treeBlock_merge 192 32 32 (checkNode d33 c33) n33At192 n33At224))) (@treeBlock_merge 256 128 128 (checkNode d33 c33) (@treeBlock_merge 256 64 64 (checkNode d33 c33) (@treeBlock_merge 256 32 32 (checkNode d33 c33) n33At256 n33At288) (@treeBlock_merge 320 32 32 (checkNode d33 c33) n33At320 n33At352)) (@treeBlock_merge 384 64 64 (checkNode d33 c33) (@treeBlock_merge 384 32 32 (checkNode d33 c33) n33At384 n33At416) (@treeBlock_merge 448 32 32 (checkNode d33 c33) n33At448 n33At480)))) (@treeBlock_merge 512 256 276 (checkNode d33 c33) (@treeBlock_merge 512 128 128 (checkNode d33 c33) (@treeBlock_merge 512 64 64 (checkNode d33 c33) (@treeBlock_merge 512 32 32 (checkNode d33 c33) n33At512 n33At544) (@treeBlock_merge 576 32 32 (checkNode d33 c33) n33At576 n33At608)) (@treeBlock_merge 640 64 64 (checkNode d33 c33) (@treeBlock_merge 640 32 32 (checkNode d33 c33) n33At640 n33At672) (@treeBlock_merge 704 32 32 (checkNode d33 c33) n33At704 n33At736))) (@treeBlock_merge 768 128 148 (checkNode d33 c33) (@treeBlock_merge 768 64 64 (checkNode d33 c33) (@treeBlock_merge 768 32 32 (checkNode d33 c33) n33At768 n33At800) (@treeBlock_merge 832 32 32 (checkNode d33 c33) n33At832 n33At864)) (@treeBlock_merge 896 64 84 (checkNode d33 c33) (@treeBlock_merge 896 32 32 (checkNode d33 c33) n33At896 n33At928) (@treeBlock_merge 960 32 52 (checkNode d33 c33) n33At960 (@treeBlock_merge 992 32 20 (checkNode d33 c33) n33At992 n33At1024))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b33 : Lower d33.mask d33.roots (resultWord d33) (d33.fuel+1) :=
  certificateLower d33 c33 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b32) b31) b12) b17) b30) b1) b29) b28) b27) b2) b26) b11) b25) b24) b23) b19) b22) b21) b9) b20) b18) b16) b15) b14) b13) b6) (by decide +kernel) (by decide +kernel) r33 n33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d34 : SearchCertificate := ⟨33522687,[31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856],8,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x101430010 <<< 64) ||| 0xb0042601088041e0) <<< 64) ||| 0x10480410010c0002) <<< 64) ||| 0xc000a80026000880) <<< 64) ||| 0x200004800100003) <<< 64) ||| 0x30170b05c2a17) <<< 64) ||| 0x405c06170c0502c) <<< 64) ||| 0x140a8501e1409848) <<< 64) ||| 0x2212080481e12040) <<< 64) ||| 0x4806120b01c22070) <<< 64) ||| 0x481c10070301c040) <<< 64) ||| 0x7078141205040140) <<< 64) ||| 0xc050a80420010300) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((((0x7 <<< 64) ||| 0xfc00000000000000) <<< 64) ||| 0x7c3f000) <<< 64) ||| 0xfc0007) <<< 64) ||| 0xf000000003f080ff) <<< 64) ||| 0x83c003c0f0000003) <<< 64) ||| 0xf0000080000000ff) <<< 64) ||| 0xc007fff8000003ff),((((((((((((((0x60e07 <<< 64) ||| 0x3808020052924220) <<< 64) ||| 0x2104401010c03108) <<< 64) ||| 0x22a8482110c40110) <<< 64) ||| 0x249088087800400) <<< 64) ||| 0x44020081c1c007) <<< 64) ||| 0xc421080303880239) <<< 64) ||| 0xc808000040104077),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a88308809418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a88308809418e5) [(0x19c8000,0),(0x210000,1),(0x4,4),(0x19,5),(0x2,6)] [(0x80,6),(0x320,5),(0x40,4),(0x420000,1)]]⟩
def c34 : List (Nat × List Nat × Nat × Nat) := [cutFact d33]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r34At0 : treeBlock 0 256 (checkRoot d34 c34) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r34At256 : treeBlock 256 256 (checkRoot d34 c34) = true := by decide +kernel
theorem r34 : treeBlock 0 512 (checkRoot d34 c34) = true := (@treeBlock_merge 0 256 256 (checkRoot d34 c34) r34At0 r34At256)
theorem n34 : treeBlock 0 0 (checkNode d34 c34) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b34 : Lower d34.mask d34.roots (resultWord d34) (d34.fuel+1) :=
  certificateLower d34 c34 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b33) (by decide +kernel) (by decide +kernel) r34 n34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d35 : SearchCertificate := ⟨372075,[11, 352, 11264, 33825, 67650, 270600, 360448],5,0,1,1,1,1,#[],#[],#[],36,((((((((((((((((((((0x3 <<< 64) ||| 0x481e0b0402c060b) <<< 64) ||| 0x8028100a0302806) <<< 64) ||| 0xa080141a0501814) <<< 64) ||| 0x1e01068041001080) <<< 64) ||| 0x1a00040000c000) <<< 64) ||| 0x80481e1206848101) <<< 64) ||| 0x201848200b0682c0) <<< 64) ||| 0xc0b078281a0a0781) <<< 64) ||| 0x4100503014200103) <<< 64) ||| 0x40601078000600),((((((0x80003e00080003e <<< 64) ||| 0x701c01c1c0fe3) <<< 64) ||| 0xc03e37f0001f0000) <<< 64) ||| 0xe0000e0001fc001f),((((((0x489231292356d8e <<< 64) ||| 0x9458a82614384010) <<< 64) ||| 0x10282004908900a6) <<< 64) ||| 0x4c4468112002005),1,[permutationMove ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) [(0x58160,0),(0xb,10)] [(0x2c00,10)]]⟩
def c35 : List (Nat × List Nat × Nat × Nat) := [cutFact d2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r35At0 : treeBlock 0 128 (checkRoot d35 c35) = true := by decide +kernel
theorem r35 : treeBlock 0 128 (checkRoot d35 c35) = true := r35At0
theorem n35 : treeBlock 0 0 (checkNode d35 c35) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b35 : Lower d35.mask d35.roots (resultWord d35) (d35.fuel+1) :=
  certificateLower d35 c35 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b2) (by decide +kernel) (by decide +kernel) r35 n35

def d36 : SearchCertificate := {d35 with mask := 506895, roots := [15, 15360, 33793, 67586, 135172, 270344, 491520]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b36 : Lower d36.mask d36.roots (resultWord d36) (d36.fuel+1) :=
  dagShiftLower (width := 25) (mask := d36.mask) (stock := d36.roots)
    (goal := resultWord d36) (oldMask := d35.mask) (old := d35.roots) (oldGoal := resultWord d35)
    [([(0x40000,0),(0x8,13),(0x1,1),(0x2,10),(0x4,4),(0x2000,2)],[(0x8000,12),(0x10000,3),(0x20000,9),(0x400,10),(0x800,1),(0x1000,7)])] b35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d37 : SearchCertificate := ⟨913248,[864, 27648, 33824, 67648, 270592, 541184, 884736],5,52,6,12,10,4,#[#[0xb000dc002f0007c0,0x17c005e00174003,0xd80075001b8006d0,0x2028041e80079001,0x340ccd02034080a0,0x180a06018180a050,0xcd070341c0a07634,0x8c3c1e50076401c,0x2828070a028240a,0xc324d0b0102e4d0a,0x24d0d334364d0c00,0xd189305cca150105,0x4628898d1933464c,0x28900a2401c90042,0x31cc0c72f6]],#[#[0x348520444e33440d,0x32849e3745c15993,0x2709c2709c27094a,0xab1a8691a06719c,0xc8320c8311c06e2b,0xe0744cc721c8320,0x90e4390e4390e439,0x3c2ec7a1e4790e43,0x3e0f8]],#[#[0xec2037040bc001f,0x4605f14178405d0c,0x76241d4806e1c1b,0x8340a0c07a2c1e4a,0x40d103343c0d0e02,0xd140284c06120284,0x83345c0d16028558,0x286f0f1a94065901,0x7c0a1e01c740a1c0,0x322934840420934,0x2693494cd249348c,0x930a007283289c04,0x8b18d2b334a8cd29,0x40a2c328acca2a02,0x72e010b4042d628a,0x100cc58a30028bc0,0x10ccc73331cc8c73,0xcc07320]],32,((((((((((((((((0x704812120304826 <<< 64) ||| 0xb0782c120b0402c) <<< 64) ||| 0x260a08028120a040) <<< 64) ||| 0x280c0a0981420050) <<< 64) ||| 0x70141a0509848201) <<< 64) ||| 0x2078481a12040482) <<< 64) ||| 0xb0702c1a0b0302) <<< 64) ||| 0xc1e0a070281a0a07) <<< 64) ||| 0x8141205040140c05),((((((0xe000f800 <<< 64) ||| 0xe000f800) <<< 64) ||| 0x1e00078001ff007f) <<< 64) ||| 0x1ff007f0000f000f),((((((0x198ce448 <<< 64) ||| 0xd54a822402211912) <<< 64) ||| 0x2094448108002048) <<< 64) ||| 0x8003133066700887),0,[]⟩
def c37 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r37At0 : treeBlock 0 128 (checkRoot d37 c37) = true := by decide +kernel
theorem r37 : treeBlock 0 128 (checkRoot d37 c37) = true := r37At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n37At0 : treeBlock 0 32 (checkNode d37 c37) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n37At32 : treeBlock 32 20 (checkNode d37 c37) = true := by decide +kernel
theorem n37 : treeBlock 0 52 (checkNode d37 c37) = true := (@treeBlock_merge 0 32 20 (checkNode d37 c37) n37At0 n37At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b37 : Lower d37.mask d37.roots (resultWord d37) (d37.fuel+1) :=
  certificateLower d37 c37 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r37 n37

def d38 : SearchCertificate := {d37 with mask := 979997, roots := [29, 29696, 33793, 135172, 270344, 540688, 950272]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b38 : Lower d38.mask d38.roots (resultWord d38) (d38.fuel+1) :=
  dagShiftLower (width := 25) (mask := d38.mask) (stock := d38.roots)
    (goal := resultWord d38) (oldMask := d37.mask) (old := d37.roots) (oldGoal := resultWord d37)
    [([(0x19,5),(0x4,4),(0xce400,0)],[(0x21000,1)])] b37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d39 : SearchCertificate := ⟨1047583,[31, 31744, 33793, 67586, 135172, 270344, 540688, 1015808],6,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x1048260c0 <<< 64) ||| 0x80301e0c02030060) <<< 64) ||| 0xc0982c220b0782c0) <<< 64) ||| 0x80b0182c040b0982) <<< 64) ||| 0x8220a08028080a01) <<< 64) ||| 0x828040a098042201) <<< 64) ||| 0x78041c010680426) <<< 64) ||| 0x8800200007000) <<< 64) ||| 0x1a00098482212080) <<< 64) ||| 0x481e120684806120) <<< 64) ||| 0x88301c0c06830040) <<< 64) ||| 0xc0802c1c0b0682c1) <<< 64) ||| 0xe0a070281a0a0800) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((0x8000000f <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0x8000000fc00007) <<< 64) ||| 0xc0000003c00003f0) <<< 64) ||| 0x3e00038f0000fc1f) <<< 64) ||| 0x70f7fffc0003f) <<< 64) ||| 0xf0000003ff0000ff),((((((((((((0x738e39cf <<< 64) ||| 0x224884a492528112) <<< 64) ||| 0x4404208210c89228) <<< 64) ||| 0x1145084240112002) <<< 64) ||| 0x42020801080080) <<< 64) ||| 0x1004080000063099) <<< 64) ||| 0xb008c71c00044077),1,[permutationMove ((0x18bdab49ca2f839a <<< 64) ||| 0xc52d28398a418801) ((0x18bdab49ca2f839a <<< 64) ||| 0xc52d28398a418801) [(0xe701c,0),(0x8401,1)] [(0x10802,1)]]⟩
def c39 : List (Nat × List Nat × Nat × Nat) := [cutFact d36,cutFact d38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r39At0 : treeBlock 0 256 (checkRoot d39 c39) = true := by decide +kernel
theorem r39 : treeBlock 0 256 (checkRoot d39 c39) = true := r39At0
theorem n39 : treeBlock 0 0 (checkNode d39 c39) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b39 : Lower d39.mask d39.roots (resultWord d39) (d39.fuel+1) :=
  certificateLower d39 c39 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b38) b36) (by decide +kernel) (by decide +kernel) r39 n39

def d40 : SearchCertificate := {d39 with mask := 1048544, roots := [992, 31744, 33824, 67648, 135296, 270592, 541184, 1015808]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b40 : Lower d40.mask d40.roots (resultWord d40) (d40.fuel+1) :=
  dagShiftLower (width := 25) (mask := d40.mask) (stock := d40.roots)
    (goal := resultWord d40) (oldMask := d39.mask) (old := d39.roots) (oldGoal := resultWord d39)
    [([(0xce400,0),(0x10800,1)],[(0x21000,1),(0x320,5),(0x80,6),(0x40,4)])] b39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d41 : SearchCertificate := ⟨913275,[27, 864, 27648, 33825, 67650, 270600, 541200, 884736],6,91,7,12,13,5,#[#[0x176002e8001f80,0x6804070085f800bd,0x8068100902008046,0x81014820280403a0,0x8a020360406a080a,0x23290463c08c7411,0x904c4008cd811950,0x258098d813150262,0xc0d01e1c0293205,0x201a0401008668,0x99a050400a038165,0x5c4c0b29814d002,0x2812660200a037a4,0x4068280a050080a3,0x300d058140b31c1,0xa860090c0111801,0x61950c31e1862830,0x41031c1d25831880,0x31c2a6504cca0919,0x40050700a0b99416,0x68858d1001420018,0xccd1181a2302846c,0x1261e2394046c808,0x2026c3c4b2809190,0x60105e020b80415b,0x9065114042200e3,0xc6928cd2519a4993]],#[#[0x4041e10458184006,0xbc25c12d09604910,0x850026ca3411810,0x71a289102861420a,0x214f126893029424,0x2ae15702a0d484a,0xd704b235902c816,0x23609a84ce36132f,0x770bb81d44e436e,0xf42790bc05e00f0,0x5f00f807c03e01f0,0x3f01f42fa07d03e0,0x7e03f01f80fc07e0,0xfe17f03f81f82fc0,0x103061820c086002,0x586283121871428a,0xf047823831a18c0c,0xe08f047823c11e08,0x8f047823c11]],#[#[0xd020bb010ba0003f,0x1c040bf820be030b,0x120700806334050,0xb0280a01d0901a08,0xe0350d02a0c0290,0xe1131d103140f036,0x361432a133291231,0x62a1762916620153,0xb9321a92c1963618,0x1e3341d0341cc381,0xa0334200341f010,0x34230402201c2194,0x94ca364025340243,0x902828f4827c4c26,0x2b3282a330290102,0xc2e0342d0282c010,0x831034300282f31,0x1d3401233011320,0x731e363143502a2b,0x3a92c396203832a3,0x83101c3b31c3001c,0x28330283201c3c32,0x328340282f00c3d3,0xf31c3d31c2b0283e,0x3601c403283501c3,0xc3b01c3e31c41028,0x283c0283801c3f31,0x183a03442028403,0x4028456344402843,0x4602845010466344,0x44803447028c6328,0x3c4b9404a6404933,0x9404d640493344cc,0x80104fc3c470104e,0x4d0344a01c506404,0x44b01ccd63450334,0x344c01cce6344e03,0x1052010510104f3,0x401c530285201c53,0x55010540105401c5,0x5601c5601c56328,0x3459334583345793,0x32859328580285a6,0xa32859328570285a,0x58010570105]],52,((((((((((((((((((((((((((((0x202c060b0 <<< 64) ||| 0x9828200a04828100) <<< 64) ||| 0xa03028080a018282) <<< 64) ||| 0x605080141c050681) <<< 64) ||| 0x4080501814260107) <<< 64) ||| 0x8041c01068041201) <<< 64) ||| 0x40042600080001c) <<< 64) ||| 0x6800120004000) <<< 64) ||| 0xc00098482012078) <<< 64) ||| 0x481a120404806120) <<< 64) ||| 0x802c1c0b0682c0c0) <<< 64) ||| 0xb078281c0a068281) <<< 64) ||| 0xe050481410050301) <<< 64) ||| 0x4200103004080101) <<< 64) ||| 0x8041e00020000600),((((((((((((0xf <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0xfc0000c) <<< 64) ||| 0x1f8003c0783ffe) <<< 64) ||| 0x7f003f87ff80000) <<< 64) ||| 0x3f800007e000000) <<< 64) ||| 0x7800001fff00007f),((((((((((((0x3061860e <<< 64) ||| 0x22444a9555548112) <<< 64) ||| 0x12448a28a1c89091) <<< 64) ||| 0x2200214240e00000) <<< 64) ||| 0x8002024040018618) <<< 64) ||| 0x1198000e00187084) <<< 64) ||| 0x3a0c18600004001b),1,[permutationMove ((0x18bdab49ca307906 <<< 64) ||| 0xc08128398ae6896a) ((0x18bdab49ca307906 <<< 64) ||| 0xc08128398ae6896a) [(0xd8360,0),(0x1b,10)] [(0x6c00,10)]]⟩
def c41 : List (Nat × List Nat × Nat × Nat) := [cutFact d35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r41At0 : treeBlock 0 256 (checkRoot d41 c41) = true := by decide +kernel
theorem r41 : treeBlock 0 256 (checkRoot d41 c41) = true := r41At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n41At0 : treeBlock 0 32 (checkNode d41 c41) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n41At32 : treeBlock 32 32 (checkNode d41 c41) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n41At64 : treeBlock 64 27 (checkNode d41 c41) = true := by decide +kernel
theorem n41 : treeBlock 0 91 (checkNode d41 c41) = true := (@treeBlock_merge 0 32 59 (checkNode d41 c41) n41At0 (@treeBlock_merge 32 32 27 (checkNode d41 c41) n41At32 n41At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b41 : Lower d41.mask d41.roots (resultWord d41) (d41.fuel+1) :=
  certificateLower d41 c41 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b35) (by decide +kernel) (by decide +kernel) r41 n41

def d42 : SearchCertificate := {d41 with mask := 980925, roots := [29, 928, 29696, 33825, 135300, 270600, 541200, 950272]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b42 : Lower d42.mask d42.roots (resultWord d42) (d42.fuel+1) :=
  dagShiftLower (width := 25) (mask := d42.mask) (stock := d42.roots)
    (goal := resultWord d42) (oldMask := d41.mask) (old := d41.roots) (oldGoal := resultWord d41)
    [([(0xce400,0),(0x19,5),(0x4,4)],[(0x320,5),(0x21000,1),(0x80,6)])] b41 (by decide +kernel)

def d43 : SearchCertificate := {d2 with mask := 372064, roots := [352, 11264, 33824, 67648, 270592, 360448]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b43 : Lower d43.mask d43.roots (resultWord d43) (d43.fuel+1) :=
  dagShiftLower (width := 25) (mask := d43.mask) (stock := d43.roots)
    (goal := resultWord d43) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x58160,0)],[(0x2c00,10)])] b2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d44 : SearchCertificate := ⟨507375,[15, 480, 15360, 33825, 67650, 135300, 270600, 491520],7,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x8828200a0 <<< 64) ||| 0x40280c0a01828040) <<< 64) ||| 0xa0801c1e070681c0) <<< 64) ||| 0x6070881420050681) <<< 64) ||| 0x4060501014220107) <<< 64) ||| 0x8041a01040042200) <<< 64) ||| 0x80001a00040000c) <<< 64) ||| 0x8848201207848) <<< 64) ||| 0x1a12040480612088) <<< 64) ||| 0x301a0c01030200b0) <<< 64) ||| 0x682c0c0b078281a0) <<< 64) ||| 0xa0881c10070301c0) <<< 64) ||| 0x4070781410050301) <<< 64) ||| 0x4200103004060101) <<< 64) ||| 0x41e00018000400),((((((((((((0xfc <<< 64) ||| 0xfc000) <<< 64) ||| 0x3c0000383c000) <<< 64) ||| 0x1e00070078fc3e) <<< 64) ||| 0x1f000c387fc00000) <<< 64) ||| 0x3fc00003fe000003) <<< 64) ||| 0xf800001ff000007f),((((((((((((0xc33198e2 <<< 64) ||| 0x4a24428cc661d251) <<< 64) ||| 0x1284231082824095) <<< 64) ||| 0x2100940508e00100) <<< 64) ||| 0x8020082040088441) <<< 64) ||| 0x1240003000230811) <<< 64) ||| 0x9a00c4600048041b),2,[permutationMove ((0x18bdab49ca117b9a <<< 64) ||| 0xb6292308804418e5) ((0x18bdab49ca117b9a <<< 64) ||| 0xb6292308804418e5) [(0x4a400,0),(0x10800,1),(0x4,4),(0x9,5),(0x2,6)] [(0x80,6),(0x120,5),(0x40,4),(0x21000,1)],permutationMove ((0x18bdab49c9036b9e <<< 64) ||| 0x502931389848182b) ((0x18bdab49c9036b9e <<< 64) ||| 0x502931389848182b) [(0x40482,0),(0x2000,2),(0x4,4),(0x20,7),(0x100,9),(0x1,11),(0x8,13)] [(0x10000,13),(0x800,11),(0x20000,9),(0x1000,7),(0x40,4),(0x8000,2)],permutationMove ((0x18bdab49c8686b9e <<< 64) ||| 0x2a93009964888ec) ((0x18bdab49c8686b9e <<< 64) ||| 0x2a93009964888ec) [(0x40444,0),(0x2000,2),(0x22,6),(0x100,8),(0x1,12),(0x8,14)] [(0x20000,14),(0x1000,12),(0x10000,8),(0x880,6),(0x8000,2)]]⟩
def c44 : List (Nat × List Nat × Nat × Nat) := [cutFact d5,cutFact d6,cutFact d43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r44At0 : treeBlock 0 256 (checkRoot d44 c44) = true := by decide +kernel
theorem r44 : treeBlock 0 256 (checkRoot d44 c44) = true := r44At0
theorem n44 : treeBlock 0 0 (checkNode d44 c44) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b44 : Lower d44.mask d44.roots (resultWord d44) (d44.fuel+1) :=
  certificateLower d44 c44 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b43) b6) b5) (by decide +kernel) (by decide +kernel) r44 n44

def d45 : SearchCertificate := {d9 with mask := 6342, roots := [6, 192, 2114, 4228, 6144]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b45 : Lower d45.mask d45.roots (resultWord d45) (d45.fuel+1) :=
  dagShiftLower (width := 25) (mask := d45.mask) (stock := d45.roots)
    (goal := resultWord d45) (oldMask := d9.mask) (old := d9.roots) (oldGoal := resultWord d9)
    [([(0x82,0),(0x4,4)],[(0x800,11),(0x40,4),(0x1000,7)])] b9 (by decide +kernel)

def d46 : SearchCertificate := {d0 with mask := 337930, roots := [10, 10240, 67586, 270344, 327680]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b46 : Lower d46.mask d46.roots (resultWord d46) (d46.fuel+1) :=
  dagShiftLower (width := 25) (mask := d46.mask) (stock := d46.roots)
    (goal := resultWord d46) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x40008,0)],[(0x2000,5),(0x10002,1),(0x800,6)])] b0 (by decide +kernel)

def d47 : SearchCertificate := {d0 with mask := 405888, roots := [384, 12288, 135296, 270592, 393216]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b47 : Lower d47.mask d47.roots (resultWord d47) (d47.fuel+1) :=
  dagShiftLower (width := 25) (mask := d47.mask) (stock := d47.roots)
    (goal := resultWord d47) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x40000,0)],[(0x2100,5),(0x20000,2),(0x1080,7)])] b0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d48 : SearchCertificate := ⟨1048575,[31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808],8,55,6,13,11,4,#[#[0x8017d002f6001fc0,0x400a4a00810010bf,0x129818d003020060,0x219304026080401,0xa0592a08c58112b,0x701b0ef441587028,0xc106402006c430e0,0xc3824c80480d8961,0x2c0505bd10a32114,0x846a530c32618f48,0x988114a61a64c340,0x1719b2e340598708,0x9b3434065870ba4b,0xcc3869264d24b1a1,0xc88699100d2261e3,0x81880a2e4a64464,0x340c4]],#[#[0xb18d914620829805,0xe48d1019d3364648,0x9b52664c0d5aa924,0x8f05e03c0762e85b,0x4929030d610c117a,0x3d2784f09c334659,0x70ae15c2b8552a65,0xc6b8570ae15c2b85,0x1b836c6c1d80b015,0xbc1782f05d]],#[#[0xe0417d0217b0007f,0x34080400617f8417,0x3400c0400b250883,0x294c103400e0408c,0x943341604c140401,0x81a9581864c9634c,0x281f2549cf581cc5,0x4024f4422c38200,0x8c3826036a433424,0x2ec382c6402a0362,0x434c383264030036,0x4436642323342c03,0x64c3cf483a02838f,0x2342420424094c3e,0xc6c4c4694c4464cc,0x44640be3403e040,0x343c040466404004,0xc38c892c48620bc3,0xc3404a028c80284a,0x5092c4e3364c02a4,0xa543405064052c38,0x325892c563365402,0x28586405cc385a9,0xc64052040563284e,0x600345e0285ec3c5,0x66694c6464c6234c,0x3664036e23366203,0x3406a04068028e63,0xc0286a028ec6406c,0xec0286]],52,((((((((((((((((((((((((((((0x101426010 <<< 64) ||| 0x88041e01070041a0) <<< 64) ||| 0x1048041001098002) <<< 64) ||| 0x200080001c000680) <<< 64) ||| 0x1200040000c0009) <<< 64) ||| 0x8482212080481e12) <<< 64) ||| 0x684810120184822) <<< 64) ||| 0xc070301a0c01030) <<< 64) ||| 0x200b0702c1a0b030) <<< 64) ||| 0x2c1e0a070281a0a0) <<< 64) ||| 0x881c12070401c0c0) <<< 64) ||| 0x70101c1e05048141) <<< 64) ||| 0x50301420010300) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((((0xf <<< 64) ||| 0xe000000000000000) <<< 64) ||| 0xfe00000) <<< 64) ||| 0x1e03e0007) <<< 64) ||| 0xf00001e001f080ff) <<< 64) ||| 0x1c1e0f000001f) <<< 64) ||| 0xfc0000800000003f) <<< 64) ||| 0xe007fff0000001ff),((((((((((((((0x70e0f <<< 64) ||| 0x111211084a948088) <<< 64) ||| 0x90844050a0e44484) <<< 64) ||| 0x22a0404120220110) <<< 64) ||| 0x212012043801000) <<< 64) ||| 0x1001010080c1808c) <<< 64) ||| 0xcc0000030704021c) <<< 64) ||| 0xe808000022002077),1,[permutationMove ((0x18bdab49ca117b9a <<< 64) ||| 0xb6288308809418e5) ((0x18bdab49ca117b9a <<< 64) ||| 0xb6288308809418e5) [(0xce400,0),(0x10800,1),(0x4,4),(0x19,5),(0x2,6)] [(0x80,6),(0x320,5),(0x40,4),(0x21000,1)]]⟩
def c48 : List (Nat × List Nat × Nat × Nat) := [cutFact d5,cutFact d7,cutFact d6,cutFact d39,cutFact d40,cutFact d41,cutFact d42,cutFact d44,cutFact d45,cutFact d46,cutFact d47,cutFact d0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r48At0 : treeBlock 0 256 (checkRoot d48 c48) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r48At256 : treeBlock 256 256 (checkRoot d48 c48) = true := by decide +kernel
theorem r48 : treeBlock 0 512 (checkRoot d48 c48) = true := (@treeBlock_merge 0 256 256 (checkRoot d48 c48) r48At0 r48At256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n48At0 : treeBlock 0 32 (checkNode d48 c48) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n48At32 : treeBlock 32 23 (checkNode d48 c48) = true := by decide +kernel
theorem n48 : treeBlock 0 55 (checkNode d48 c48) = true := (@treeBlock_merge 0 32 23 (checkNode d48 c48) n48At0 n48At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b48 : Lower d48.mask d48.roots (resultWord d48) (d48.fuel+1) :=
  certificateLower d48 c48 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b0) b47) b46) b45) b44) b42) b41) b40) b39) b6) b7) b5) (by decide +kernel) (by decide +kernel) r48 n48

def d49 : SearchCertificate := {d14 with mask := 14070797, roots := [13, 13312, 425984, 1082369, 4329476, 8658952, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b49 : Lower d49.mask d49.roots (resultWord d49) (d49.fuel+1) :=
  dagShiftLower (width := 25) (mask := d49.mask) (stock := d49.roots)
    (goal := resultWord d49) (oldMask := d14.mask) (old := d14.roots) (oldGoal := resultWord d14)
    [([(0x4,4),(0x948000,0),(0x9,5)],[(0x1000,11),(0x420000,1),(0x2400,10)])] b14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d50 : SearchCertificate := ⟨10823690,[10, 10240, 327680, 2164738, 8658952, 10485760],4,14,4,10,8,3,#[#[0xb005c013003c00b0,0xc102044410102041,0x414104044c103020]],#[#[0x909089815d512d05,0x90909090909090]],#[#[0x60b8204c081e000b,0x8860402810101b0,0x4080412e289c120e,0x2b04858222810120,0x68203010538a]],16,((((((((0x805c2a1 <<< 64) ||| 0x20182c1a010a85c1) <<< 64) ||| 0xa170185c20120684) <<< 64) ||| 0x806120a82c200b06) <<< 64) ||| 0x82c2a01080040601),((0x8e00cfc0 <<< 64) ||| 0x303f41c020381007),((0x482436c9 <<< 64) ||| 0xc936811214882241),3,[permutationMove ((0x1895a149de357b9a <<< 64) ||| 0xc5a928398a418820) ((0x1895a149de357b9a <<< 64) ||| 0xc5a928398a418820) [(0x280a,0),(0x50000,5)] [(0xa00000,5)],permutationMove ((0x18bdab49ca307b86 <<< 64) ||| 0xc0a928398a468960) ((0x18bdab49ca307b86 <<< 64) ||| 0xc0a928398a468960) [(0xa50000,0),(0xa,10)] [(0x2800,10)],permutationMove ((0x1895a149de357b86 <<< 64) ||| 0xc0a928398a468960) ((0x1895a149de357b86 <<< 64) ||| 0xc0a928398a468960) [(0x50000,5),(0xa,10)] [(0x2800,10),(0xa00000,5)],permutationMove ((0x185d9b4986237baa <<< 64) ||| 0xcba928398a480a40) ((0x185d9b4986237baa <<< 64) ||| 0xcba928398a480a40) [(0x2000,8),(0x800,12),(0x8,13),(0x2,17)] [(0x40000,17),(0x10000,13),(0x800000,12),(0x200000,8)],permutationMove ((0x180d8749ae2d7baa <<< 64) ||| 0xcba928398a480a40) ((0x185d9b4986237ba0 <<< 64) ||| 0xc92928398a4a8ae0) [(0x2000,8),(0x800,12),(0x8,13),(0x2,17)] [(0x800000,22),(0x200000,18),(0x40000,7),(0x10000,3)],permutationMove ((0x185d9b4986237ba0 <<< 64) ||| 0xc92928398a4a8ae0) ((0x180d8749ae2d7baa <<< 64) ||| 0xcba928398a480a40) [(0x2000,3),(0x800,7),(0x8,18),(0x2,22)] [(0x40000,17),(0x10000,13),(0x800000,12),(0x200000,8)],permutationMove ((0x180d8749ae2d7ba0 <<< 64) ||| 0xc92928398a4a8ae0) ((0x180d8749ae2d7ba0 <<< 64) ||| 0xc92928398a4a8ae0) [(0x2000,3),(0x800,7),(0x8,18),(0x2,22)] [(0x800000,22),(0x200000,18),(0x40000,7),(0x10000,3)]]⟩
def c50 : List (Nat × List Nat × Nat × Nat) := [cutFact d46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r50At0 : treeBlock 0 64 (checkRoot d50 c50) = true := by decide +kernel
theorem r50 : treeBlock 0 64 (checkRoot d50 c50) = true := r50At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n50At0 : treeBlock 0 14 (checkNode d50 c50) = true := by decide +kernel
theorem n50 : treeBlock 0 14 (checkNode d50 c50) = true := n50At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b50 : Lower d50.mask d50.roots (resultWord d50) (d50.fuel+1) :=
  certificateLower d50 c50 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b46) (by decide +kernel) (by decide +kernel) r50 n50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d51 : SearchCertificate := ⟨11545611,[11, 11264, 1049601, 2099202, 8396808, 11534336],4,36,6,11,10,4,#[#[0x58001b000b8003c0,0x35001a000b400,0x1010041e000e4007,0x81008060702020,0x1d100e0804840222,0x819940ac50403c20,0x1c0e8c0686024300,0x80812c7880344010,0x8a24021202060282,0x20cb185d]],#[#[0x768528444e33440d,0xc1b02b1a8637885b,0x2e2b82e0b82e0b46,0x8720c4710c0700c0,0xd0340d0340d0331c,0x340d0340d0340]],#[#[0xb0101b0205c000f,0x42834880b8202d06,0x390e0e230360c0d,0x14040483c900e84,0xa042631c18070581,0x7080121e04470081,0xa31426078901d220,0x112c020ab2815880,0x32074c01a2e048a0,0x20d010178807b14,0xd81a2c04870112e,0x8101b880e31e20c5,0x83e040f8103c0a0e,0x4c61001c42c51000,0x4004118104]],18,((((((((0x685006140182c2a0 <<< 64) ||| 0xa018281a010a8001) <<< 64) ||| 0xa000a85c1a170185) <<< 64) ||| 0xc2a140a82c1a0b06) <<< 64) ||| 0x8282a01018040600),((0xc0f00038024 <<< 64) ||| 0xdb6c49380e01c07),((0x12993b59b12 <<< 64) ||| 0x990000085461a083),1,[permutationMove ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) [(0xb00000,0),(0xb,10)] [(0x2c00,10)]]⟩
def c51 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r51At0 : treeBlock 0 64 (checkRoot d51 c51) = true := by decide +kernel
theorem r51 : treeBlock 0 64 (checkRoot d51 c51) = true := r51At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n51At0 : treeBlock 0 32 (checkNode d51 c51) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n51At32 : treeBlock 32 4 (checkNode d51 c51) = true := by decide +kernel
theorem n51 : treeBlock 0 36 (checkNode d51 c51) = true := (@treeBlock_merge 0 32 4 (checkNode d51 c51) n51At0 n51At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b51 : Lower d51.mask d51.roots (resultWord d51) (d51.fuel+1) :=
  certificateLower d51 c51 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r51 n51

def d52 : SearchCertificate := {d22 with mask := 9741321, roots := [9, 9216, 294912, 1082369, 8658952, 9437184]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b52 : Lower d52.mask d52.roots (resultWord d52) (d52.fuel+1) :=
  dagShiftLower (width := 25) (mask := d52.mask) (stock := d52.roots)
    (goal := resultWord d52) (oldMask := d22.mask) (old := d22.roots) (oldGoal := resultWord d22)
    [([(0x948009,0)],[(0x2400,5)])] b22 (by decide +kernel)

def d53 : SearchCertificate := {d0 with mask := 304137, roots := [9, 9216, 33793, 270344, 294912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b53 : Lower d53.mask d53.roots (resultWord d53) (d53.fuel+1) :=
  dagShiftLower (width := 25) (mask := d53.mask) (stock := d53.roots)
    (goal := resultWord d53) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x48009,0)],[(0x2400,5)])] b0 (by decide +kernel)

def d54 : SearchCertificate := {d12 with mask := 11906048, roots := [11264, 360448, 1082368, 2164736, 8658944, 11534336]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b54 : Lower d54.mask d54.roots (resultWord d54) (d54.fuel+1) :=
  dagShiftLower (width := 25) (mask := d54.mask) (stock := d54.roots)
    (goal := resultWord d54) (oldMask := d12.mask) (old := d12.roots) (oldGoal := resultWord d12)
    [([(0xb58000,0)],[(0x2c00,10)])] b12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d55 : SearchCertificate := ⟨11906059,[11, 11264, 360448, 1082369, 2164738, 8658952, 11534336],6,10,4,12,7,3,#[#[0x7c0074006c005c0,0x92c262b202a23281,0x31d63344]],#[#[0x58a32644180ad084,0x162c]],#[#[0x83e081d020d8005c,0x96198aca05443281,0x240a1263a83343c]],35,((((((((((((((((((0x20170785c2014 <<< 64) ||| 0x685006140a8481e) <<< 64) ||| 0xb0182c2a0a08028) <<< 64) ||| 0x60a078041a010a8) <<< 64) ||| 0x2000068002a170) <<< 64) ||| 0x685c06170a8501e1) <<< 64) ||| 0x4080481e12068480) <<< 64) ||| 0x6120a82c200b0682) <<< 64) ||| 0xc1e0a068282a0108) <<< 64) ||| 0x40601078000600),((((((0x1f001f00031003 <<< 64) ||| 0x9e00018c0039c38e) <<< 64) ||| 0x7180c608000f0000) <<< 64) ||| 0xf8001f0000f8001f),((((((0x9092084064a5 <<< 64) ||| 0x8652d2634a318421) <<< 64) ||| 0xa085c4a41c5284) <<< 64) ||| 0x250450049010405),1,[permutationMove ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) [(0xb58000,0),(0xb,10)] [(0x2c00,10)]]⟩
def c55 : List (Nat × List Nat × Nat × Nat) := [cutFact d50,cutFact d51,cutFact d52,cutFact d12,cutFact d53,cutFact d54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r55At0 : treeBlock 0 128 (checkRoot d55 c55) = true := by decide +kernel
theorem r55 : treeBlock 0 128 (checkRoot d55 c55) = true := r55At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n55At0 : treeBlock 0 10 (checkNode d55 c55) = true := by decide +kernel
theorem n55 : treeBlock 0 10 (checkNode d55 c55) = true := n55At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b55 : Lower d55.mask d55.roots (resultWord d55) (d55.fuel+1) :=
  certificateLower d55 c55 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b54) b53) b12) b52) b51) b50) (by decide +kernel) (by decide +kernel) r55 n55

def d56 : SearchCertificate := {d2 with mask := 14694414, roots := [14, 14336, 2099202, 4198404, 8396808, 14680064]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b56 : Lower d56.mask d56.roots (resultWord d56) (d56.fuel+1) :=
  dagShiftLower (width := 25) (mask := d56.mask) (stock := d56.roots)
    (goal := resultWord d56) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x6,4),(0x8,5)],[(0x600000,6),(0x800000,5),(0x1800,11),(0x2000,10)])] b2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d57 : SearchCertificate := ⟨15744015,[15, 15360, 1049601, 2099202, 4198404, 8396808, 15728640],6,116,7,12,13,5,#[#[0xf4001e4001d80,0x240404408040107b,0x4c5008150101d020,0x40b10013290263a0,0x1b0163502c54058a,0x19360326a064b00b,0x10402008020161c0,0x540806810090201,0x8c74118a0203604,0xc81195023290463c,0x3150262904c4008c,0x830100726c0a4b01,0x1d060340c0481808,0x663a0cc501815030,0x40cca819948331e0,0x8a81b14836200666,0x249b0392c06c6a0d,0xe043280863810070,0x1c0e0381b100231,0x1ec6838ca05b1a09,0x3c5c020bb1411634,0xcc78b98e973142e0,0xd0081a62a2ec405,0x8e1b31c34068680a,0x13283e65078cc0e1,0x85063888041118e2,0x628a00794008a800,0xa0ca5418f2831d50,0x71500e2962a50c40,0x1942f02856020ac0,0x3231c64668c0ca18,0x2868638cc0419c98,0xb268f24d1dc9a3a0,0x13c0427008476287,0x328d202]],#[#[0x7e529b0ad0122004,0x1c28c1450a205100,0x5852c09414812401,0xf127813829a14c0a,0x405242901480a214,0x40c015e12d11680b,0x89944c8162130858,0xb785b06d42690b3,0x17d13e05ec2e2a70,0x30628114082002fe,0xa345162891430e14,0xca86503261911478,0x9c04c8e6032e1960,0x3809c04e02701380,0x7413a09c0ce02701,0xf067813c09e04e86,0x3051828834029f0c,0x80a4052028c3460a,0x1480a4052029014,0x2901480a4052029,0x5202901480a4052,0xa505282903480a4,0x14a0a5052829414a,0x14a0a50528294]],#[#[0xf6081e8083c8003b,0x8048280884008060,0x4498a0802a0e03a1,0x148c6201665228c7,0x6361ec6a398a86b,0x82726c4a4d48c961,0x2258040a80414c3,0x680a8c80d180122e,0x74e18a1b0361206a,0x1951f3293c63c74c,0x2362944c4084cc90,0x384d26c964b12315,0x229c040d80405c,0x4ac075500d290125,0xc50a81b040355805,0x8194af31e5c63ab4,0x4b362064664c4ca9,0x92c6cc6ad58a9a31,0x720381b0e1c49b37,0x80f18f1d9943a31c,0x8041f80e3e01c7b8,0x209943f01080c68f,0x144363484c6904c7,0x362880051118a213,0x48c03d1402223144,0xc4124c7a418ec731,0x30041f4964b62a94,0xa2798e4e0349a051,0x19451330a0639180,0x5231ca66513c0329,0x1caa02150c723014,0x6639200423808563,0x150c72800e49010a,0x46b8044b0109402,0xd98eda314b203d60,0x55e620ba65370c7a,0x1cc0038fe4b2fb1,0xc00218c0a3100861,0x5190ca3080859028,0x40a3218e66334ca6,0x3480868930ce6396,0x86b028b4021a8c7,0x731cb802194c72d8,0xbc02198c72e8086,0x269b64d3649a5f01,0xb4c73600e6f628dd,0x43800870010dc651,0x147101ce4021c40,0x73328e0021c00439]],35,((((((((((((((((((0x417068500614 <<< 64) ||| 0x10502a0c018302c) <<< 64) ||| 0xb0182c040b0b028) <<< 64) ||| 0x2a0a01828040a0b0) <<< 64) ||| 0x41a010b0002a000) <<< 64) ||| 0x68002c170a85c1a1) <<< 64) ||| 0x70185c2c140a8502) <<< 64) ||| 0xc0c06830040c0a82) <<< 64) ||| 0xc1a0b068282a0101) <<< 64) ||| 0x8040401018000400),((((((0x1e0007e0020000 <<< 64) ||| 0xf000060000700038) <<< 64) ||| 0x6001b8e0f38608c3) <<< 64) ||| 0xfe003f00003e001f),((((((0x14cb672419449 <<< 64) ||| 0x3135496691505082) <<< 64) ||| 0x911200000000010) <<< 64) ||| 0x921305acc0210f),0,[]⟩
def c57 : List (Nat × List Nat × Nat × Nat) := [cutFact d56]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r57At0 : treeBlock 0 128 (checkRoot d57 c57) = true := by decide +kernel
theorem r57 : treeBlock 0 128 (checkRoot d57 c57) = true := r57At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At0 : treeBlock 0 32 (checkNode d57 c57) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At32 : treeBlock 32 32 (checkNode d57 c57) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At64 : treeBlock 64 32 (checkNode d57 c57) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At96 : treeBlock 96 20 (checkNode d57 c57) = true := by decide +kernel
theorem n57 : treeBlock 0 116 (checkNode d57 c57) = true := (@treeBlock_merge 0 32 84 (checkNode d57 c57) n57At0 (@treeBlock_merge 32 32 52 (checkNode d57 c57) n57At32 (@treeBlock_merge 64 32 20 (checkNode d57 c57) n57At64 n57At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b57 : Lower d57.mask d57.roots (resultWord d57) (d57.fuel+1) :=
  certificateLower d57 c57 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b56) (by decide +kernel) (by decide +kernel) r57 n57

def d58 : SearchCertificate := {d0 with mask := 10823680, roots := [10240, 327680, 2164736, 8658944, 10485760]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b58 : Lower d58.mask d58.roots (resultWord d58) (d58.fuel+1) :=
  dagShiftLower (width := 25) (mask := d58.mask) (stock := d58.roots)
    (goal := resultWord d58) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x800,7),(0x2000,2)],[(0x210000,13),(0x840000,18)])] b0 (by decide +kernel)

def d59 : SearchCertificate := {d0 with mask := 12988416, roots := [12288, 393216, 4329472, 8658944, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b59 : Lower d59.mask d59.roots (resultWord d59) (d59.fuel+1) :=
  dagShiftLower (width := 25) (mask := d59.mask) (stock := d59.roots)
    (goal := resultWord d59) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x1000,6),(0x2000,2)],[(0x420000,14),(0x840000,18)])] b0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d60 : SearchCertificate := ⟨15153166,[14, 14336, 458752, 2164738, 4329476, 8658952, 14680064],6,63,6,11,11,4,#[#[0x5e002b000f8006c0,0xe003b001b800cc00,0x1034080f040a0107,0xb140c0907880263c,0x1e100908cac363a1,0x9118f08c74462820,0x1314898a04c40232,0x98f0c0786c6c2632,0x190d8a46c5036201,0x4100d080503e361b,0x159008c784634231,0xc070e62858122c08,0xa12038932a40151,0xa15638a0104f1424,0x1d020ee286f10338,0x5c511620800f40ca,0x31cc19a4acc2]],#[#[0xe011b1a825040808,0x44a454824546271c,0x9312620bc970ac25,0x4f05d1391702d4d9,0x4408630c1fa3f07a,0x28648c728e118621,0xd19a1342594b0961,0xc2784f09e13c270c,0xa4144680cf19e13,0x298530a614c290d2,0xa614c298530a614c]],#[#[0xbc102b0207c001b,0xc303b0a0dc203306,0x341207840280e0f,0x41a048662016c785,0x2048832b1ec74731,0x78a31d26c50901e2,0xc6282f880b3292ac,0x1e378d8d632338a4,0x3f8a0f6203ac78e0,0xa11636438c90629,0x136344b8a1203446,0x125204146404f8f,0x8540d1481056c515,0x8041682a58071582,0x71731c5a041732a5,0x9010638a180285e0,0x10698a1781066c71,0x62049a6286004190,0x8a1ae2068c759b14,0x9b81070ca1b8106d,0xe2870071d6207207,0x8780d1eb3478cc1d,0xc071f31c7cc71e82,0x1f0107]],35,((((((((((((((((((0x22170805c0417 <<< 64) ||| 0xb0482a12010482a) <<< 64) ||| 0xc08030060c0b02c) <<< 64) ||| 0x220b0182c040b0b0) <<< 64) ||| 0x42201068042c170) <<< 64) ||| 0xa85c1a170185c221) <<< 64) ||| 0x2080481a12018482) <<< 64) ||| 0xc0c088301a0c0103) <<< 64) ||| 0x2a0b0802c1a0b0a) <<< 64) ||| 0x8042001018040401),((((((0x1c001e0003f003 <<< 64) ||| 0xfc0001c000780007) <<< 64) ||| 0xf000fe38001e0000) <<< 64) ||| 0xfe003f800038000f),((((((0x3489811200244 <<< 64) ||| 0xcc895a37446814b0) <<< 64) ||| 0x440d98244188900) <<< 64) ||| 0x48888124c08883),1,[permutationMove ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) [(0x380e,0),(0x70000,5)] [(0xe00000,5)]]⟩
def c60 : List (Nat × List Nat × Nat × Nat) := [cutFact d50,cutFact d19,cutFact d3,cutFact d58,cutFact d59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r60At0 : treeBlock 0 128 (checkRoot d60 c60) = true := by decide +kernel
theorem r60 : treeBlock 0 128 (checkRoot d60 c60) = true := r60At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n60At0 : treeBlock 0 32 (checkNode d60 c60) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n60At32 : treeBlock 32 31 (checkNode d60 c60) = true := by decide +kernel
theorem n60 : treeBlock 0 63 (checkNode d60 c60) = true := (@treeBlock_merge 0 32 31 (checkNode d60 c60) n60At0 n60At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b60 : Lower d60.mask d60.roots (resultWord d60) (d60.fuel+1) :=
  certificateLower d60 c60 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b59) b58) b3) b19) b50) (by decide +kernel) (by decide +kernel) r60 n60

def d61 : SearchCertificate := {d2 with mask := 439309, roots := [13, 13312, 33793, 135172, 270344, 425984]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b61 : Lower d61.mask d61.roots (resultWord d61) (d61.fuel+1) :=
  dagShiftLower (width := 25) (mask := d61.mask) (stock := d61.roots)
    (goal := resultWord d61) (oldMask := d2.mask) (old := d2.roots) (oldGoal := resultWord d2)
    [([(0x9,5),(0x4,4),(0x48000,0)],[(0x20000,1),(0x2400,10),(0x1000,11)])] b2 (by decide +kernel)

def d62 : SearchCertificate := {d12 with mask := 14070784, roots := [13312, 425984, 1082368, 4329472, 8658944, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b62 : Lower d62.mask d62.roots (resultWord d62) (d62.fuel+1) :=
  dagShiftLower (width := 25) (mask := d62.mask) (stock := d62.roots)
    (goal := resultWord d62) (oldMask := d12.mask) (old := d12.roots) (oldGoal := resultWord d12)
    [([(0x948000,0)],[(0x420000,1),(0x2400,10),(0x1000,11)])] b12 (by decide +kernel)

def d63 : SearchCertificate := {d22 with mask := 15744000, roots := [15360, 1049600, 2099200, 4198400, 8396800, 15728640]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b63 : Lower d63.mask d63.roots (resultWord d63) (d63.fuel+1) :=
  dagShiftLower (width := 25) (mask := d63.mask) (stock := d63.roots)
    (goal := resultWord d63) (oldMask := d22.mask) (old := d22.roots) (oldGoal := resultWord d22)
    [([(0x100000,3),(0x400,10),(0x2000,2)],[(0x800000,5),(0x200000,18),(0x400000,14),(0x800,11),(0x1000,7)])] b22 (by decide +kernel)

def d64 : SearchCertificate := {d0 with mask := 10496010, roots := [10, 10240, 2099202, 8396808, 10485760]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b64 : Lower d64.mask d64.roots (resultWord d64) (d64.fuel+1) :=
  dagShiftLower (width := 25) (mask := d64.mask) (stock := d64.roots)
    (goal := resultWord d64) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([(0x8,0)],[(0x802000,5),(0x200800,6),(0x2,1)])] b0 (by decide +kernel)

def d65 : SearchCertificate := {d25 with mask := 12595200, roots := [12288, 4198400, 8396800, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b65 : Lower d65.mask d65.roots (resultWord d65) (d65.fuel+1) :=
  dagShiftLower (width := 25) (mask := d65.mask) (stock := d65.roots)
    (goal := resultWord d65) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([],[(0x3000,11),(0xc00000,16)])] b25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d66 : SearchCertificate := ⟨16235535,[15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640],8,995,10,13,16,5,#[#[0x6f0000be0000fc00,0x60001fc0003b8000,0x5f0000bd00017,0xdd0001b60002fc,0x1d600037c0006f00,0xbc000770000ed000,0xf50001e60003,0x1f60003dc0007b,0x83fc0007f0000fd0,0x1a00432800808000,0x2009284011908023,0x1bd14027a2004c4,0x331a00632800c050,0xc4200d2840199080,0x50023d14037a2006,0x804321008634010c,0x8f4401188402250,0x40800280a0057a28,0x9000531a00a32801,0x800a64e014c98029,0x20c800380d00692,0x5253009020012640,0x4a0014936028c6c0,0x410298720530e00a,0xc0580d80b01a016c,0xb61c01693602cc6,0x80280300380630e4,0x26c0618d80c01b01,0xd61c818c38031,0x1a3280340840681,0x34c50068d080d19a,0xa5080d32101a6340,0xa201ac4c03588406,0x6038c6c073d340d7,0x730e00e4a001c93,0xf00e01ec41039872,0x93603cc6c0780d80,0x380830e40f61c01e,0x8101940200360400,0x2094004126c0818d,0x405008b0e41061c0,0xcd01119402204204,0xa022628044684088,0x452840899081131,0x8bd1011626022c42,0x49b024636049e9a0,0x400498720930e012,0xc09807013620824c,0x1349b02663604c06,0x801c05187209b0e0,0xc6c0a0ca01401b02,0xe41461c028936050,0x2a0420540500ab0,0x546840a8cd015194,0x99081531a02a6280,0xa202ac420552840a,0x4059e9a0abd30157,0xb3130164a602c03,0x77a682cf4c059e88,0x4005c0500b80701,0x880b99301702102e,0x1801403001c061e,0x303340600840c010,0x18980c3108183260],#[0xd019014032f4406,0x403204c0640800c8,0x646800c8cd01919,0xc98d01931403234c,0x4ac03264c064c800,0x58065eb00cb16019,0xd8cd81b00f0372,0x1b31483662106cc4,0x6c3806d26c0d98dc,0xc6c0e18a81c61c83,0xe01c49b83892c070,0x3a6360758720e30,0x752840ea4d81d321,0x24d01e7a203ac380,0x9404401e08926c0f,0x7088c40110cd8221,0x1130e02249b04463,0x319b04601e08d872,0x63708cc521198802,0x7211b0e02349b046,0x82431504802a0918,0x489370912581218d,0x4c6c12b0e42461c0,0x5082549b04a64209,0xa04cf4409587012a,0xa8c401524d82649,0x518dc2a314854621,0x61c854c380a926c1,0x360acc541580a82b,0x15a4dc2b4960566,0x2c31b058c390ad87,0x89420b126c161908,0x26816bd102c61c05,0xd03100f0629360b5,0x623420c4680188c,0xc9e881898a431310,0xd08321a006401c0,0xa006601e0cde8819,0x90ccc40198d08331,0x1a3d103331a86662,0x449a86892c0d0c54,0x6360d406c1abd103,0x881ab0e03549b06a,0x83e31407cf440d9e,0x7c9400f8c801f18a,0x12582025043f4a08,0x508437a608492d10,0x688892c111e8821a,0x114c54228ca84549,0x318a04661c08a92c,0x18a894314128c542,0x35128656250c744a,0xa2524b04a3150943,0x4b19509631e12d25,0x662b12cc42259880,0x6542624b44b49609,0xd84c315098336130,0x9ac381312582618,0x4406c2898a84d314,0xa500511940a231c1,0x140a401c14987028,0x81486382900d0520,0x298078534a60a432,0x33148a662014c66c],#[0xc3814d28029a4d85,0x6c2a00a8546208a6,0x5431b0a862a1506,0xaac411518702a24b,0x92982a8ca05518e0,0x1045661c0ac93615,0x60ae63615cc542bb,0x15d8702ba5045749,0xcb130584a60b0c41,0x6260b294c1652682,0x281780802e30e05b,0x2f19005e3150bc6,0x604a08be94117928,0x92d1812583000d8,0xe983130e06049b8c,0x50647a20c694218d,0xc8335190656320c,0x9525a3224b064315,0x98a06519b0ca32a1,0x1c0ca92c194c5432,0x41a8c543318a0666,0x350cac6a18e8d431,0xa31a0d462a1a866a,0x1c1ad25a3524b06,0x54358cd86b1950d6,0x6b3200d66361acc,0xd831e1b187035a4b,0xc563618806c1950,0x4b46c4960d86351b,0xda62a1b4c5036a,0x1bc66c37a4b06e32,0x7a4dc6f4968de92c,0x1b0e401e1c98703,0x201c866c390ca072,0x23930e07249b0e46,0x730140e601c1cd88,0x63281cc6383980d0,0x3c3a25307349a0e,0xa4743100e83361d0,0xe89401d126c3a18,0xd466c3ab1047461c,0x31047561c0ea6361,0xa60ec3281d86383b,0x11dd8703ba4d8774,0x3c18d8783150f0c4,0x861c0f09411e1258,0xc4c1e52983cb1047,0x983d25307a49a0f4,0x7c61c0f86421f18,0xfe62a1fcc503fbd1,0xde98412504804a08,0xd108461c906c3820,0x690a92c214c5442b,0x21866c430ca88649,0x324b08631510c628,0x31510e62821d8704,0x1d22c62a458c508b,0x84598a88b1959163,0x8c00e11892d22d25,0x862a23066c460ca8,0x8704624b08c31b11,0x808d19511a31e235,0x11a635234c564698,0x38c504724b48d496],#[0xd89249611e62a2,0x9b12433624865049,0x12498804930e0924,0x4980a09300e126c4,0x319412631c24c068,0x33625003c4a24d09,0x6c4a18a494310128,0x494620128c382512,0x2a63625466c4ab10,0x98824ab1009561c1,0x8809719412c31c25,0xb12e64125cc524b9,0x2618824bb0e09749,0xc24b09831b13062a,0x620930c382612824,0x4c2712684d313099,0x4fbd109d32113af,0xa062093ec4027d87,0x294228408450b0e0,0xe8851bd10a161c14,0x4a518e94a314295,0x14ec38299870528d,0xa46985430e0a71a0,0x8c74ab18a156c382,0x9b1563412ac65255,0xe2b187055a500ab4,0x5618a4ac31015831,0xd01415ac382b126c,0xc382b5280568d00a,0x98570d30ae01415c,0x8af1a015e32a2bd2,0x5e9412bd2585798a,0x98705824d8b061c1,0xe0b24a11643422c,0xa1680282d1e88593,0x2d52985a0d00b419,0xa8d00b519a16a01c,0xe16cf4c2d58985,0x4c2d86805b00a0b6,0x5b8c70b701a16ef,0xb84a616e64c2dc65,0x2c4c2e12985c0d00,0x6805d3d30b91a017,0xa0bb18e176f4c2e8,0x17664c2ec6685d8c,0xf5e985e3130bb4a6,0x1930be62617a64c2,0x8a1880363112985f,0x6310652620ca0c41,0x628c50c561c18833,0x531518a32931463a,0xc383152586298d8c,0x706418d8c831418e,0xd331019c6363358,0xb602836cc686a18a,0x6286e0cd8db01b1,0x880dc1959b831f37,0x69b892c370c566e1,0x3746526e8c50dd49,0xea4b0dd31b1ba62a,0x1b1c66343798706,0x1439126c718cd8e3,0x4720ca4e418e9c83,0xe44961c8636390c5],#[0x83363acc6c7330e0,0xc50791880ed31b1d,0xa0fb4961f46343cc,0x202c383f0c6c7e18,0x118708118d90261c,0x18d10931421092c4,0x9422004044006888,0xa44463a888c51111,0x8930e11149622262,0x761c22431d448628,0x31445c06c8b80d11,0x708b8ca51718ea2e,0x11b020236c384618,0x3831d4706288e0ca,0x8c688fb0e11c194a,0x9012d31424e63448,0x427062a4dcc6c979,0x500c409f8c713931,0x8cd54119528231c,0x19528e31451d258a,0x20524628a424b147,0xab0ca14f18e29c6,0x573202ac01c55802,0x62056063cac24b1,0x258aca4b15831aab,0x715d0082ba64056d,0x2c2328584c80ae80,0x8d280b11901624a0,0x80d1674962cc6405,0xa02d89405a8638b4,0x611280bb80d16e4,0xcc0c719731b30c64,0x19a33e31e67c638,0x62068cc80d08ca9a,0x40d20cada4015348,0x1a4315b48621690c,0x4e01e69c024d3a4b,0xc63ad38c51a70153,0x4b1a731034e33569,0x43523406a0638d42,0x6b006cd60d01a919,0x624b1ac31b358620,0x18a36032a6bd870d,0x296e8c80d90cd5b0,0x8e08071c001437e6,0xc131ab8262070462,0x694070926ae0a4b1,0xc80e398a1c731a38,0x1c900e392010724,0x39e940738c50e519,0x4cc80e82501cf320,0x30e1d34963a63367,0xa03c294075d280eb,0x87d0c52f99901ef4,0x8c71fa18e3f262,0x318e40462080463d,0x92c80cc41018caa0,0x3d04004a0831040a,0x60818a41002a8200,0x1062082066b040c7,0xc651050c72094964,0x4b20f19a41e32a83,0x6426640848c4108a,0x868c410d00721949],#[0xda4d61a496434635,0x61c43c3368792810,0x1c8880211118a220,0x113b102263144460,0x2c6204529408a128,0x29408b9871160cda,0xc811b30e23119b46,0x23f320476c408e4,0x4b092c95187123b1,0x752812c8ca259320,0xa4b25d31b4ba0369,0xf4c832897d8712e,0x99063d3200d2640,0x32a4b26431acc862,0x631b4cc036999259,0x409a18713324b26,0x3d3625026b18e4d6,0x26d4964d86209b06,0xf00349dcc6939990,0x12813d80d27b3204,0x1028101a502034a0,0x522340a44681433,0xa6cc81490d02924a,0x124b29d01453601c,0x31055e02aabc6515,0x34ae46295900a2b0,0x96d0ca2c40145803,0xe50045ca01cb6c03,0x92cb9403b728046,0x651778072ec1945d,0x772849664802ac90,0x674334cc8039970c,0xb4069b4807369194,0xca3973106e8334d,0x973a634e70021ce,0x4e78c41ce8c539d0,0xe48cd3a819474633,0x28f68039]],#[#[0x428034703210019,0x721070106080527,0x86607a607620741,0xc660ba60a0d0927,0x10860fc60e2d0d28,0x148613c6122d1147,0x1869186016701549,0x1ba41b241a471986,0x1dc81cc81c631c22,0x214520c41fc81ec8,0x23a722c7224421e3,0x264225c425442486,0x284827c426e72683,0x2b032a8429c62944,0x2c002c002c002b65,0x2ca32c052c002c00,0x2dc62d822d612d03,0x2fa32f432ec42e82,0x3127302830013000,0x33c2334432c43206,0x35c9350634653403,0x3929386637e436e8,0x3bc73b633ac53a44,0x3ec33e253d663ca6,0x404640023fe13f26,0x42e5428341c64106,0x44e843e843a24381,0x4828478546e545e8,0x4b274a2849854923,0x4e654dc54d254c09,0x516550c550254f09,0x54a353c753065208,0x5582556155605503,0x576356a6564355c4,0x58c75882586157c5,0x5c055b845a8859a7,0x5e465d675ce45ca2,0x616860e460265f09,0x6465640363846269,0x6723666665c56506,0x6882682367a46781,0x6982696168e468c1,0x6aa76a4369e369c1,0x6d086ca36c246b85,0x6fe56f076ea36e05,0x722571a471057084,0x744673e3736472c5,0x768675e575647503,0x78e5786477c57744,0x7b627b417a487986,0x7ce27cc17c637ba6,0x7d817d617d417d21,0x7dc17dc07dc07da1,0x7e817e427e027de1,0x7ee37ec17ec07ea1,0x8183812380477f48,0x82638222820181e1,0x842383e283c182c8,0x84e184c184c08482,0x85a2856285228501,0x86418621860185e1,0x8762872286c38663,0x87e187c187a187a0,0x8882888088618803],#[0x892088e288c188c0,0x89c0896389418921,0x8a218a0189e189c1,0x8a418a408a408a40,0x8c008b848ac68a63,0x8cc68ca18c438c02,0x8e038de18dc18d82,0x8f848f428f218e66,0x90a0908190619003,0x90c190c090c090a1,0x91639141912190e2,0x91e191e091c191c0,0x9240924092219201,0x9261926092419240,0x92e092c192a19281,0x930192e192e092e0,0x93e193c193449321,0x9443944094029400,0x9521950194c294a1,0x95a1958195809542,0x9600960095e195c1,0x9682962396019600,0x980197a3976296c5,0x98a1988198239820,0x99819942990298c2,0x9a6299c599c099a1,0x9b019ae19ac19aa1,0x9b629b419b409b21,0x9c009be19bc19ba1,0x9c219c019c009c00,0x9c819c809c619c41,0x9d009d009cc29ca1,0x9da09d629d419d02,0x9de19dc19dc09da1,0x9e209e209e209e01,0x9e219e209e209e20,0x9e409e409e409e40,0x9e419e409e409e40,0x9ec09ea19e819e61,0x9ee29ec19ec09ec0,0x9f829f809f429f21,0xa128a0e2a0c19fc8,0xa301a2e1a283a223,0xa482a442a402a327,0xa5c3a563a522a4c3,0xa641a640a621a620,0xa701a6a3a681a661,0xa801a7c2a763a722,0xa942a921a847a821,0xa9e2a9a2a981a980,0xaac1aa82aa23aa20,0xab82ab61ab22aae2,0xac07abe1abe0abc1,0xad41ad21ad01ace1,0xadc2ada1ad62ad60,0xae40ae40ae21ae01,0xae81ae61ae41ae40,0xaf23af01aec2aea1,0xafc1af82af80af80,0xb021b020b001afe1,0xb081b080b061b041,0xb0c0b0c0b0c0b0a1,0xb101b0e1b0c1b0c0,0xb140b140b140b121],#[0xb1c4b1a1b162b141,0xb2e1b2a2b262b241,0xb481b442b402b308,0xb504b4e1b4c1b4a1,0xb644b5e3b5a2b581,0xb741b740b721b6c3,0xb841b7a5b781b761,0xb8c2b882b861b860,0xb962b922b920b901,0xba21ba01b9c2b9a1,0xbaa0ba81ba61ba41,0xbb80bb61bb41baa5,0xbbe1bbc1bb82bb80,0xbc61bc41bc40bc02,0xbcc1bcc0bca1bc81,0xbd42bd02bce1bce0,0xbe02be00bda3bd81,0xbf01bf00bea3be43,0xbf20bf20bf20bf20,0xbf40bf21bf20bf20,0xbf40bf40bf40bf40,0xbf80bf80bf61bf41,0xc000bfe1bfa2bf81,0xc0e1c0c1c006c000,0xc120c120c101c100,0xc2a3c224c1e2c126,0xc343c340c321c301,0xc523c4e2c464c3a6,0xc5c3c5a1c5a0c581,0xc6e1c6a2c681c623,0xc762c741c721c701,0xc7e0c7c1c7a1c7a0,0xc881c842c802c7e1,0xc8c1c8a1c8a0c8a0,0xc921c920c8e2c8e0,0xc9a0c9a0c981c942,0xca22c9e2c9a2c9a0,0xcaa2caa0ca81ca61,0xcb62cb22cb01cae1,0xcbe1cbe0cba2cba0,0xcc62cc22cc20cc01,0xcca0cca0cca0cca0,0xcce0ccc1cca1cca0,0xcce2cce0cce0cce0,0xcda0cd81cd42cd21,0xce00ce00cdc2cda1,0xce40ce21ce01ce00,0xce41ce40ce40ce40,0xcea0cea0ce81ce61,0xcf00cf00cec2cea1,0xcf20cf01cf00cf00,0xcf20cf20cf20cf20,0xcf20cf20cf20cf20,0xcf20cf20cf20cf20,0xcf41cf21cf20cf20,0xcfc0cfa1cfa0cf62,0xcfc1cfc0cfc0cfc0,0xd061d060cfe4cfe0,0xd101d100d0c2d082,0xd1c3d1a1d162d122,0xd2c0d282d261d222,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0],#[0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd2c0d2c0d2c0d2c0,0xd300d300d300d2c2,0xd340d340d340d302,0xd3a0d381d361d341,0xd3e1d3a2d3a0d3a0,0xd400d400d400d400,0xd420d401d400d400,0xd441d440d440d421,0xd482d461d460d460,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd4c0d4c0d4c0d4c0,0xd500d500d4c2d4c0,0xd580d542d502d500,0xd581d580d580d580,0xd601d600d5e1d5a2,0xd640d640d640d621,0xd640d640d640d640,0xd640d640d640d640,0xd640d640d640d640,0xd640d640d640d640,0xd640d640d640d640,0xd640d640d640d640,0xd641d640d640d640,0xd680d680d680d661,0xd7a1d743d6c4d682,0xd841d821d801d7c2,0xd880d880d880d861,0xd941d902d8c2d882,0xd9e0d9a2d962d960,0xd9e0d9e0d9e0d9e0,0xd9e0d9e0d9e0d9e0,0xd9e0d9e0d9e0d9e0,0xd9e0d9e0d9e0d9e0,0xd9e0d9e0d9e0d9e0,0xd9e0d9e0d9e0d9e0,0xda20da01d9e1d9e0,0xda80da61da41da21,0xda80da80da80da80,0xda80da80da80da80,0xdaa1da81da80da80,0xdae1dae0dae0dac1,0xdb20db20db01db00]],#[#[0x101bc0102f80003f,0x5d80807f00c0ee0,0xbf01c17c0302f405,0xc0503740906d8100,0xd0758180df02c1b,0xef03c1dc0703b4,0x1ec0903d41107982,0xf41507d8280f704c,0x300ff05c1fc0b03,0x6cc680d0ca019020,0x31081d4a10386420,0x14040f4507de880f,0x208cc68110ca0210,0x133108254a104864,0x9314050f4509de88,0x9420acc841518d02,0x8a173d102d621058,0x310200600280bde,0x686400ccc68190ca,0xe4a01b1938353260,0x900393200700340d,0xb07894c0ec0801d1,0xfd2801f24d83d31,0x131044161c880c38,0x31b08803610c0682,0x3911d8702324d845,0xc2500a04900e090c,0x4d49b09863612c06,0x4013d8722730e0,0x668290ca0510210a,0xd0553140a834214c,0xb094215cc842b18,0x6de882d313059621,0x24d85d31b0b8f4d1,0x1c8c0c3817d2802f,0x618c038313104616,0x3324d86531b0c803,0x900e0d0c3919d870,0x6361ac6503500d86,0x703725006d49b0d8,0x8710140e0c391bd8,0xe83341cc65039010,0xcc683b18a0751a10,0x108794a10f06421d,0x68f8f441ed8983d3,0x1fd26c3f18d87d7a,0x131008161c900c38,0x1b10801c20d8824,0x3821d26c4318d885,0xc4500708961c910c,0x8d31b11832822c06,0xc3923d8704724d8,0x6504901089101412,0xa0951a112833424c,0x13064225cc684b18,0x6de884d3108994a1,0xd09d7a6938f4c2,0xa2140c4c27d2984f,0xc28de9a513d30a17,0x530100a501414801,0x97a215064c29c084,0x402ac050550070a,0x98570cd0ad021158,0xb1626160c422bcc],#[0x680342cc050593d1,0xc6505b0130b50201,0xd30b91a01703342d,0x1786342ecc505d0,0x2fd2b05f1930bd32,0x14960c17ac180c58,0x31018833630c03c6,0x3731cc52631884c5,0x26530e0c949b1906,0xcd31b19862a32d87,0xc3833d26e6724b0,0xc6c620c70d161c9a,0x8d449b1a6642348,0x1aef443598706aa5,0x612686918d8cd314,0x18d8c91941b29363,0x941b29363612686a,0x432c6506818d0ca1,0x6d0078d63261a263,0xd3101b833636c650,0xc3837d26c6f18dcd,0x6c710078e161c9c0,0xce53149c862038c6,0xd0c3839d26c7318d,0x80546d8070e961c9,0x4b0ec31b1d662a3a,0xc9dec383b926e76a,0x38c6386e0070f061,0x9a4d8f23211e2636,0x7a21eac383d12847,0x343c4c6c7618a0f6,0x6f80a0f849b1ee9,0xf749a1e663639c65,0x3283800507c24d8,0x6507080a0ef31a1d,0x80f53261e06343a4,0x9f66293e8c427c98,0xf98707ea4d8fc31b,0x98a9000151fec393,0x9ba0692c408c6c80,0x641987282b0e1044,0x84a4d90832120e63,0xc7a2216c38429284,0x93441cc6c8118a10,0x6c7e98a10e49b21a,0x10e49b21a934424c,0xfe628414c687f18a,0xc03c8599310631a1,0xd09111a022033443,0x222862944cc40890,0x45c6808b0071157a,0xd0079197a2230342,0x1a12363404580688,0x35478c528e98811c,0x89098a9207a223e6,0x247a224693548925,0xc63649406c880071,0xe889430e12749b24,0x711701a22201c4a5,0x22401c4a9e888d8c,0x540508e0c711801a,0x18d1201942320404,0x152566284a4c8092,0x14b92809699012c3],#[0x9618a92b31425e94,0x149625a62a4c1282,0x94c4c52809924b53,0x6c9718d1337a6264,0x1344a12609364bcc,0x6c92c4d5e8899b0e,0x4c549c0ca937496a,0xa93b61c27492c4e,0x527a62a4f0c509c0,0x4f4c549e18a13901,0xf8c553e18a274040,0x19aa8232b50063a9,0x2d511258a198a942,0xa38ca94618f28a9,0x4a315a92621520c4,0xa32a53125aa5a4b1,0xc6ca798a94e19b29,0x715261c2a292c540,0x2a6628534054a380,0x3c054a1807154315,0x71543152a66285,0x1428a01c52c050a2,0xc55406ca881014c0,0xac2501571942ac31,0xb0142b401c565870,0x328574638ae00d15,0x6cb000795f4a62bc,0x5623102c23365680,0xca94059126cb198a,0x54b3b1056661c2,0x8a96919b2b60365a,0xc2d892c5acc6cb51,0x570068b731056d61,0x8a531701942de31c,0x19b2ba036558068b,0x415cd870b924d96f,0xcaf00d95701a2e8c,0x7631b2ea62a5c066,0x2c385e1282bba4b1,0x650b08c717a620af,0xa17c6262f694c5a4,0x2fa9345d8c50b58c,0x90650bfb1317e4a6,0xd17d49a2e46285,0x9b2ca32857c06cac,0x85f926cbd98d9711,0xb30ca181020300c3,0x931a2e66285b4668,0x33459c650c031317,0x80bd18d1743142dc,0x9823142fe9405f0c,0xa940610c80c198a,0xcc54c118a1864a0b,0x8a98801b30e94160,0xbb1492d625258c21,0x625280c630e18b49,0x298d18d7a631494c,0x4a130e936618c6cc,0x1463de88c6b0e18e,0x4c90cd591195b203,0x95496b2892c64cc5,0x62865c66ccb0ca9,0x870cd24b19931533,0xa99c31432c02a66d],#[0x33002864c038ce98,0x74c54ce18a199015,0x1019500e32801c6,0x95b3e31d678628cd,0x4688c54d08cd5a01,0xd2a4b5a449634663,0x819b34e32a698038,0x6406a8c6cd498a9a,0x54d6b0e1ac496356,0x1af19535c31e6980,0x646356c4c56d8188,0xc054da24b5b34963,0x8a9b531435e31c69,0x534401c6dcc80db1,0x6d8c54da98a1a901,0x580a9a300e37092c,0x49636e62a6e466cd,0x386f126edda4b5ba,0xd98ca1a400e37ac,0xac02034a01c6e928,0x694c6e1280da0ca1,0x650df80d9be00f37,0xd9c2310382336700,0x38ac41711870e1a4,0x20068e380a1c600e,0xa4d1ca19439231c7,0x1b39a01e731298e5,0x973cc40e70cd9c60,0xe92501d149b3a062,0x701b3a8c4174d870,0xc38758c6cea8cd9c,0x68df8071d8620bae,0x1da1943b231c7200,0xb233672406ceda53,0x9882eeb0e1dc49b3,0xcd9ca01b38001c77,0x63c063677cc54ed0,0x78d870f12505e149,0x70c71c100e3c8c41,0x6263ca94c754650e,0x34780c50eb0ca1e6,0xf4b131e84a63ce9,0xd119439603470c05,0x803679d268ee18a1,0xc6ced8cd9d219439,0xe1e849b3d4642794,0x3880287b1e88f5b0,0x74c50eb8cd1d3194,0x80a1eb6263c66347,0x143b0334750650e2,0x798c80f218d1de3,0xf718a9ed3143d294,0xe3153da6287bd282,0xc387c5e98f82505e,0x6cf798d9f361cbe4,0x9f47a23e2c387c12,0xee92d7d9258fa98a,0x8c50fc8cd9f81953,0xe1fc4963f662a7e,0x53fc6287e0054feb,0x7e8050fa8071ff31,0xf98a9fe3143f602a,0x203ee01c7d8038f,0x1d80462b000c51fc],#[0x90218aa03195c043,0x700e40c92d81525,0x462a82466d040caa,0x8710624b20b31b41,0xaa0e18f40e02a835,0xc2262b840c41078c,0x5125b09a4b21231a,0x98a20f18e41002a8,0x1540801c858c550a,0xc858c550a98a20a0,0x98ca20500e42e92,0x4194418040818039,0x32886006d0ba5021,0x710da4da1a19b432,0x21e620c3ac408718,0x420348800510f807,0x1269118ca22218e4,0xcda1f01b44a01e89,0xb45062989cc41130,0x8ad8811530e22949,0x68cda2001b458c41,0x62045ec388b8c6d1,0x3486003918b10630,0xd198ca23218e4420,0x3431046433688806,0xe9368d8c831a98a6,0x391cb1063861c46,0xaa3319b446036864,0xc7892c8ecc6d1d18,0xfd8831f30e23d4a0,0x8ca22618e43401c8,0x1445c32890189916,0x486c05120a4d23b3,0x1b98a22919444803,0xa194438028905269,0x6348e0c51178cd22,0x510e80a2427a647c,0x2433214603348ac6,0x58328878051223d1,0xcc691c98a23119a4,0x1024561c4806408f,0x1490c3891d883233,0x92d87125250a4902,0x425324501a498f44,0x7a248c03492d8992,0x1d9386292380d24d,0x128b0e2501a0c9e3,0x5461c4a634094987,0xa03694c0692a8d32,0x512880725661c4a,0x765718a4ac64c948,0x4b43419646532c0c,0x758712e25025b49b,0x18a65f3104bc31e9,0x144c4c3898526d30,0x8995281320d02630,0x340d32670144ccc3,0x701b4c60349a5299,0x62a9ac681350caa6,0x713725066d4964d8,0x26801b4c80349bd8,0xe2c389c126d358ca,0xc993080a25b00e4,0xda6501a4b801c9c],#[0xc4e69429c8685348,0x9740393abd127461,0x899326f19a4c4028,0x19a4ec0289d18993,0x1c9e52993c0d0277,0x93e0d027b19a4f40,0x7f00e4fcf4c9f589,0x4f4ca046814000a2,0x651420c728301a50,0xa2874a650c64ca14,0x5103409fc0693d00,0xd8039453132894a6,0x3d328b1a05000349,0xa651a340a0c08146,0x4a40651478c728e7,0x49a5329232652233,0xf1a0508040a51899,0x340a140814abd328,0x394bb13296326520,0x2911a04f60289dc0,0xf001ca652994c193,0x6394080d27c0144,0x1028d19a516328a2,0xa52c628a48681430,0xa1c0813c80a29831,0xc98d2931a0512328,0x1a05143289f40694,0x409f80694b98d294,0x1470d028c19a5040,0x9b18a534036a54c5,0xc336a746534e0ca2,0x6294d004a9f61c53,0xaaa2194d4231da80,0x54a92ca90c6d5198,0x6c039500caaa661c,0x807a9c00e54e628a,0x1b54e620a8466d4e,0x4a7803954b0e2a83,0x518caaa831454433,0x51a0552629a7c03d,0x62aaacc415518daa,0x695618a2aa314556,0x2ac31454631cab4c,0x4a31cab4c69520c7,0x80515618a2a618e5,0x4ab019b55e036ab,0x5d6431fac4629570,0xad4c575a1882b319,0x7804ab7496d6c92c,0x315572329ae06295,0x38af12595d98daba,0x95c0caab118e57ac,0xb319456001caf8c6,0xc328ae86555c8cd2,0x6d5e0d02b719456,0x4ac149b580336afc,0xd8631db086295f80,0x18c6d6298aac4194,0xcaac861c58e92cb,0xe592636b0c66d61,0xeb24c51620cd2c00,0x638d02c519558201,0xa00f596636b2866d,0x62aad0039661882c],#[0x396598a2b500e598,0x2cd31456e01cad80,0x8a31cae80396718d,0x86395d8072cd3145,0xc72bc00e59c634b1,0x459031caf4039638,0xb40c5167a4b2cd31,0x930e2d131b5a0620,0x314d9e620b44c516,0x38b50c6d69b0e2d2,0x56a18a2d64965aac,0xd64965aa62ab4c05,0xe628b60c696b98a2,0x696b98a2d831a5a,0x4adb1945b4040b64,0x5ba31db706296c80,0x818716fa4b2de315,0xc76e118a5b4012b,0x9a5b8328b8d87171,0xb746696d8072e11,0x7200d2e019a5c434,0x718edcc314b9406d,0x10ba5871740ca6e,0x39728042ea61c5c8,0x2ec1945d6040ba40,0xc8028bac0257418d,0xc653770c76ed18a5,0xa2e50145e0c38bb,0xa5d801cbb4669730,0xbc4c69770d02e701,0x898a2ef1a05d0034,0x3145e4634ba40697,0x28b780397998a2f2,0x9700072df00e5e66,0xf018e5d4034b8c03,0x8628bd4c6d7a1902,0xc557a98a2f43145e,0x72f818e5ee628bd8,0x5f2620be00397c0c,0xec6557d0c52fa18e,0x8c72fd4965f8335b,0x8edf2314bf063b7d,0xcbfc6557f0c52fd1,0x808c7b0118a60092,0xf18e5fc31cc08c41,0x31cc08c41800c7af,0x51818c7304194606,0x30500860601cc106,0xa02ac1cc8183007,0x463d8300ab084966,0x4b30b31ae14620c2,0xe61a92cc1c055862,0xc35281860ca30818,0x800730f00861c640,0x1461e028c44c818,0x28c4405187007310,0x18a1903134a06243,0x1200e62c640c5528,0x832ac3805589807b,0x698ba4b31631062,0x731519a62e940c60,0x63201cc692818c8c,0x686698e00d31b4a0,0xa30f014636634c],#[0xa0612034c4405188,0x4c2c0698500a31d4,0x8a8c731418e63a63,0xd314636328c68651,0x28c600398b8ca31,0x518f98db1e320638,0x31f31463c628c78c,0x4231ec84639900c7,0x863d9000732018e6,0xc7324195646334c8,0x644314c94c81920,0xc8c6299380ab2631,0x4988328195e4a31f,0x49665662bca8c439,0x40c98c699498d32c,0x597007b2d0096546,0x3118ee60314cbc05,0x892ccccc41990cd7,0x6819a8c732e00866,0x33719465e010cd8,0x66e328cd46399c0d,0xe06559b0c7b3901b,0x24b33b31b674620c,0x2066601ccf58719e,0xacf0c819a00733a3,0x97007b3e19565a02,0xf680335cfc629,0x31ccc40519f8c7b3,0x559900ab4132067c,0x33301a68262ad006,0x4c01ccd803d9a807,0x8c539c807b270086,0xd32a00e65201cd0,0xa676028cac0399d0,0xcf406d9600a34219,0x1804b4400e686028,0x31068a314d10055a,0x35d21259a398d746,0x9a28c734a4a06929,0x49194690328d2cc6,0xa640d30c51a50cd3,0xc81a780734e00869,0xa35131469c028d40,0x6a231cd30039a780,0x49281a800a34d00e,0x9903544a06a6640d,0x156a401ed30051aa,0xd5866da98cab4d0,0xac30e3574966aa62,0x94a06a8334d5d281,0x634d64669ad25035,0x51a200434e0146b4,0x3510146a0028d3c0,0x8e01cd18039ada50,0xcc69a480734800e6,0xc734a00e6a631cd6,0x46b4328d64651aa0,0xd5c651ab0c735b31,0xe18a35c3206b0334,0x3146ba629d70c51a,0x1ed80639af8c735e,0xdaf80735f18e6c03,0x6318e6c4620d8463,0xa620d90655b18c53],#[0x629b20c73664966c,0x776218a6ce620d84,0x6d0012d9cc69b30c,0xac629b500ab6900f,0x18836d19aed831dd,0x8e6d2010dbd259b7,0xcdc4651b50043701,0xb70073711946e031,0x21956d002adbc039,0x1edd1259b98cd37,0x51ba98836b00f6d2,0xb763206e431cdb00,0xec62adcc639b680a,0x4c41ba0c7b774966,0x736e01a6ee635dd,0x56f001cd9c039b80,0xde8c6bbc98837801,0xea5037c49aef692c,0x61c6fc336dec651b,0x28df4669be0ca37f,0x1c10073810087006,0x82014706628e0405,0x8c40e0c639c00073,0x881c32503854a070,0xdb8400f700028e1d,0x70e629e18c41c40c,0x29281c28cd38961c,0xcd38c61c716336e,0x146f0010e04051c5,0x8e34c51c69903820,0xc799038e62070602,0xf3146f401cde4039,0x1ce41881bd80738,0x51c28c737d00e6f8,0x39031a71c628e286,0x16328e20639bf007,0x681c48cd37f01a7,0x4b391020722c38e3,0x4726640e48681c92,0xe50639caa5039419,0xa8c779318a72c036,0x61c73092ce5cc6dc,0x1ce68651cc250399,0xdce00d39b00f7343,0x9f31af3c620e7463,0x292ce70039d024b3,0x259d198dba201b74,0x3a001474ac38e91,0x74c040e91281d08d,0x9c639cd80d3a600e,0xab9c014750940e,0x1af54620ea463dd3,0xce74069d5a4b3a83,0xd61903a91a074e31,0xf01a754340e78051,0x340eb0c51d40d039,0x51cb0043ab194756,0x39700e75a634e880,0x3001ceb4669d180a,0x8069d28103990147,0xca3ae00e75e640eb,0x8762940ec0069d78,0xec8069d88073b000,0x90043b4620766034],#[0x1a0768028ecc039d,0x28ec0039da8c73b5,0x1d70043b10147640,0xb61a0768034ecc05,0x2640ee0681dba503,0x651dc0ca3b618e77,0xd3b501a76e328ee4,0x770334edc669db0c,0xe8039dc8cd3af00e,0x24b3ba015776028e,0x8778328eec051de,0xceec021de8ca3ba0,0xde0073bd19477a31,0x1477e620ef8055,0x314f00051df0073c,0x29df804bbe008782,0xbc0008784334f046,0x86028f0c051e10c7,0x639e18043c41947,0x73c500e788328f1,0x878c034f14051e30,0xf1c011e30043c500,0x524b3c900ef90011,0x194790034f1c051e,0x10f2c639e480d3cb,0x9e48ca3cc00e7940,0xc700e796328f3006,0xa328f20051e60043,0x51e68c73c901479,0xabcd19a796028f28,0xf9c008f3d259e700,0x3cc41e800a3d018e,0xcd3d10087a201cf,0x147a6328f48639e9,0xf48039e88073d30,0xea0073d300e7a001,0x619a7a8010f54069,0x1cf58639ea8043d,0x69eb9883d500f7a8,0x3d718e7ac01cf5c6,0xb2010f60051ec0ca,0x629ed804bda31a7,0x43dd3107b4329f7,0xa7bc334f6c069ec8,0xf78639ed00d3dc01,0xf8ca3dd00e7ba034,0x19a7b2028f7c051e,0x28f80639ed00a3e0,0x1ee0073e019a7b60,0xd80087c0334f7805,0x2010f84039ef8073,0x39f08073e10147c,0xa3e20087c4028f84,0x7c401cf88051f100]],52,((((((((((((((((((((((((((((0xa830200c0 <<< 64) ||| 0x7830060c0b02c220) <<< 64) ||| 0xb0782c060b0102c2) <<< 64) ||| 0xc0a0a828220a0802) <<< 64) ||| 0x8060a010282c0108) <<< 64) ||| 0x8041e01068042c00) <<< 64) ||| 0xa8002200080001a) <<< 64) ||| 0xb05c2a170685c) <<< 64) ||| 0x6170b0502a14078) <<< 64) ||| 0x502212080481e120) <<< 64) ||| 0x684806120b030220) <<< 64) ||| 0xc06830040c0a82c2) <<< 64) ||| 0xb0682c1e0a0682) <<< 64) ||| 0x82a0108004060101) <<< 64) ||| 0x41e00018000400),((((((((((((0xfe <<< 64) ||| 0xf1f00) <<< 64) ||| 0xf00000000f0000) <<< 64) ||| 0xf81e00000e78007e) <<< 64) ||| 0x1f0e001870000000) <<< 64) ||| 0x1f0000fffe00000f) <<< 64) ||| 0xf800001ff000007f),((((((((((((0x886118cc <<< 64) ||| 0x884011042130322) <<< 64) ||| 0x920cd394890d009c) <<< 64) ||| 0x280a4480c602200) <<< 64) ||| 0x4002401046618c60) <<< 64) ||| 0x3c45240000212022) <<< 64) ||| 0x280118600101101b),0,[]⟩
def c66 : List (Nat × List Nat × Nat × Nat) := [cutFact d49,cutFact d55,cutFact d57,cutFact d13,cutFact d60,cutFact d54,cutFact d61,cutFact d3,cutFact d62,cutFact d50,cutFact d52,cutFact d59,cutFact d19,cutFact d63,cutFact d51,cutFact d56,cutFact d12,cutFact d64,cutFact d1,cutFact d46,cutFact d58,cutFact d11,cutFact d53,cutFact d65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r66At0 : treeBlock 0 256 (checkRoot d66 c66) = true := by decide +kernel
theorem r66 : treeBlock 0 256 (checkRoot d66 c66) = true := r66At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At0 : treeBlock 0 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At32 : treeBlock 32 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At64 : treeBlock 64 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At96 : treeBlock 96 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At128 : treeBlock 128 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At160 : treeBlock 160 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At192 : treeBlock 192 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At224 : treeBlock 224 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At256 : treeBlock 256 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At288 : treeBlock 288 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At320 : treeBlock 320 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At352 : treeBlock 352 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At384 : treeBlock 384 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At416 : treeBlock 416 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At448 : treeBlock 448 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At480 : treeBlock 480 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At512 : treeBlock 512 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At544 : treeBlock 544 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At576 : treeBlock 576 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At608 : treeBlock 608 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At640 : treeBlock 640 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At672 : treeBlock 672 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At704 : treeBlock 704 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At736 : treeBlock 736 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At768 : treeBlock 768 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At800 : treeBlock 800 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At832 : treeBlock 832 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At864 : treeBlock 864 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At896 : treeBlock 896 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At928 : treeBlock 928 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At960 : treeBlock 960 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At992 : treeBlock 992 3 (checkNode d66 c66) = true := by decide +kernel
theorem n66 : treeBlock 0 995 (checkNode d66 c66) = true := (@treeBlock_merge 0 480 515 (checkNode d66 c66) (@treeBlock_merge 0 224 256 (checkNode d66 c66) (@treeBlock_merge 0 96 128 (checkNode d66 c66) (@treeBlock_merge 0 32 64 (checkNode d66 c66) n66At0 (@treeBlock_merge 32 32 32 (checkNode d66 c66) n66At32 n66At64)) (@treeBlock_merge 96 64 64 (checkNode d66 c66) (@treeBlock_merge 96 32 32 (checkNode d66 c66) n66At96 n66At128) (@treeBlock_merge 160 32 32 (checkNode d66 c66) n66At160 n66At192))) (@treeBlock_merge 224 128 128 (checkNode d66 c66) (@treeBlock_merge 224 64 64 (checkNode d66 c66) (@treeBlock_merge 224 32 32 (checkNode d66 c66) n66At224 n66At256) (@treeBlock_merge 288 32 32 (checkNode d66 c66) n66At288 n66At320)) (@treeBlock_merge 352 64 64 (checkNode d66 c66) (@treeBlock_merge 352 32 32 (checkNode d66 c66) n66At352 n66At384) (@treeBlock_merge 416 32 32 (checkNode d66 c66) n66At416 n66At448)))) (@treeBlock_merge 480 256 259 (checkNode d66 c66) (@treeBlock_merge 480 128 128 (checkNode d66 c66) (@treeBlock_merge 480 64 64 (checkNode d66 c66) (@treeBlock_merge 480 32 32 (checkNode d66 c66) n66At480 n66At512) (@treeBlock_merge 544 32 32 (checkNode d66 c66) n66At544 n66At576)) (@treeBlock_merge 608 64 64 (checkNode d66 c66) (@treeBlock_merge 608 32 32 (checkNode d66 c66) n66At608 n66At640) (@treeBlock_merge 672 32 32 (checkNode d66 c66) n66At672 n66At704))) (@treeBlock_merge 736 128 131 (checkNode d66 c66) (@treeBlock_merge 736 64 64 (checkNode d66 c66) (@treeBlock_merge 736 32 32 (checkNode d66 c66) n66At736 n66At768) (@treeBlock_merge 800 32 32 (checkNode d66 c66) n66At800 n66At832)) (@treeBlock_merge 864 64 67 (checkNode d66 c66) (@treeBlock_merge 864 32 32 (checkNode d66 c66) n66At864 n66At896) (@treeBlock_merge 928 32 35 (checkNode d66 c66) n66At928 (@treeBlock_merge 960 32 3 (checkNode d66 c66) n66At960 n66At992))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b66 : Lower d66.mask d66.roots (resultWord d66) (d66.fuel+1) :=
  certificateLower d66 c66 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b65) b53) b11) b58) b46) b1) b64) b12) b56) b51) b63) b19) b59) b52) b50) b62) b3) b61) b54) b60) b13) b57) b55) b49) (by decide +kernel) (by decide +kernel) r66 n66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d67 : SearchCertificate := ⟨33553439,[31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856],8,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x102830010 <<< 64) ||| 0xb0042601088041e0) <<< 64) ||| 0x1070041a010c0002) <<< 64) ||| 0xc000a80026000880) <<< 64) ||| 0x2000070001a000c) <<< 64) ||| 0x5c2c170a85c1a17) <<< 64) ||| 0x185c30140b0502a) <<< 64) ||| 0x1407850261208848) <<< 64) ||| 0x2012078481a12018) <<< 64) ||| 0x482c0c088301c0c0) <<< 64) ||| 0x6830040c0a82c200) <<< 64) ||| 0xb0702c1a0b078281) <<< 64) ||| 0xc0a068282a010800) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((((0xf <<< 64) ||| 0xf800000000000000) <<< 64) ||| 0xf87e000) <<< 64) ||| 0x1f00007) <<< 64) ||| 0xf0000000f1f080ff) <<< 64) ||| 0x78000e0f0000007) <<< 64) ||| 0xe0000080000001ff) <<< 64) ||| 0xe007fff0000001ff),((((((((((((((0x60e0e <<< 64) ||| 0x7010810052928440) <<< 64) ||| 0x4244401011806212) <<< 64) ||| 0x22a8484221900110) <<< 64) ||| 0x2421100c1800400) <<< 64) ||| 0x88008081c1c00f) <<< 64) ||| 0x8848880303100463) <<< 64) ||| 0x6008000080210077),0,[]⟩
def c67 : List (Nat × List Nat × Nat × Nat) := [cutFact d66]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r67At0 : treeBlock 0 256 (checkRoot d67 c67) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r67At256 : treeBlock 256 256 (checkRoot d67 c67) = true := by decide +kernel
theorem r67 : treeBlock 0 512 (checkRoot d67 c67) = true := (@treeBlock_merge 0 256 256 (checkRoot d67 c67) r67At0 r67At256)
theorem n67 : treeBlock 0 0 (checkNode d67 c67) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b67 : Lower d67.mask d67.roots (resultWord d67) (d67.fuel+1) :=
  certificateLower d67 c67 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b66) (by decide +kernel) (by decide +kernel) r67 n67

def d68 : SearchCertificate := {d67 with mask := 33554400, roots := [992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b68 : Lower d68.mask d68.roots (resultWord d68) (d68.fuel+1) :=
  dagShiftLower (width := 25) (mask := d68.mask) (stock := d68.roots)
    (goal := resultWord d68) (oldMask := d67.mask) (old := d67.roots) (oldGoal := resultWord d67)
    [([(0x19ce400,0),(0x210800,1)],[(0x421000,1),(0x320,5),(0x80,6),(0x40,4)])] b67 (by decide +kernel)

def d69 : SearchCertificate := {d5 with mask := 14694862, roots := [14, 448, 14336, 2099266, 4198532, 8397064, 14680064]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b69 : Lower d69.mask d69.roots (resultWord d69) (d69.fuel+1) :=
  dagShiftLower (width := 25) (mask := d69.mask) (stock := d69.roots)
    (goal := resultWord d69) (oldMask := d5.mask) (old := d5.roots) (oldGoal := resultWord d5)
    [([(0x39ce,0)],[(0xe00000,5)])] b5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d70 : SearchCertificate := ⟨27289626,[26, 26624, 2099202, 8396808, 16793616, 27262976],3,4,3,10,5,2,#[#[0xc718700340160]],#[#[0x106b183]],#[#[0x3c7083810d002c]],18,((((((((0x705c08170c02c080 <<< 64) ||| 0xb0182c3001070041) <<< 64) ||| 0xa010c05c2a170685) <<< 64) ||| 0xc06170a82c1c0b06) <<< 64) ||| 0x82c2a01020040601),((0xc0f000000c0 <<< 64) ||| 0xf00fc3f380e01c07),((0x24c93da1209 <<< 64) ||| 0x3240124832616043),1,[permutationMove ((0x18bdab49ca307906 <<< 64) ||| 0xc0a928398ae68960) ((0x18bdab49ca307906 <<< 64) ||| 0xc0a928398ae68960) [(0x1a00000,0),(0x1a,10)] [(0x6800,10)]]⟩
def c70 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r70At0 : treeBlock 0 64 (checkRoot d70 c70) = true := by decide +kernel
theorem r70 : treeBlock 0 64 (checkRoot d70 c70) = true := r70At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n70At0 : treeBlock 0 4 (checkNode d70 c70) = true := by decide +kernel
theorem n70 : treeBlock 0 4 (checkNode d70 c70) = true := n70At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b70 : Lower d70.mask d70.roots (resultWord d70) (d70.fuel+1) :=
  certificateLower d70 c70 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r70 n70

def d71 : SearchCertificate := {d13 with mask := 29196315, roots := [27, 884736, 1081345, 2162690, 8650760, 17301520, 28311552]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b71 : Lower d71.mask d71.roots (resultWord d71) (d71.fuel+1) :=
  dagShiftLower (width := 25) (mask := d71.mask) (stock := d71.roots)
    (goal := resultWord d71) (oldMask := d13.mask) (old := d13.roots) (oldGoal := resultWord d13)
    [([(0xb5800b,0)],[(0x1080010,2)])] b13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d72 : SearchCertificate := ⟨29223963,[27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552],7,148,8,12,13,5,#[#[0x1008010bd000bc00,0x101f0101d010110,0x701036010350102b,0x1e0131d013140103,0x337013350131f013,0x1637016360162001,0x19330192d0192c0,0x802c3901c3801937,0x1e02012020110200,0x34020320202a020,0x2041020360203502,0x231d02314020420,0x23420234102329,0x410262a026290262,0xc38029420292c026,0x332a0301203f4402,0x401e0401c0492c0,0x60431e040360402a,0x340502a05c380463,0x6360531e05036050,0x731c0604006c3805,0x86360831e080400,0x2090110900809932,0x2909328093140901,0x620093360932a093,0xa92c096320962909,0xb3360b93c0a6340,0x80dc380c6360cc38,0x380f6360f3400ec3,0x62012c381163410c,0x4c381292c1262912,0x163281602816c381,0x51831e18c4016628,0x401c0401b93c1a32,0x31c1e3401d3281d0,0x8200281f01c1f,0x200352001d200112,0xe2031d2031420036,0x3620620203352031,0x3424c382092c206,0x634293402732826,0x3d92c3532a350343,0x848010426263d012,0x204c3264c3144c02,0x634666346531c596,0x70347501c740286a,0x3287]],#[#[0x6873118ce00ae002,0x3d8926461a110ece,0x60598cc63601ad95,0x10ba35c84e026d1b,0x8a891c2921410438,0xc5341990cc065851,0x82b4140d9e14e866,0x1d80abc35c1ad0d6,0x2bc15d86e076a3b2,0x38a1c3161070057c,0x31c58e0c70638318,0xe507281921c90648,0xce0e703305980cb0,0xa60d20e8874039e1,0x581aa1d40ea034c3,0xd03681ac4d606b03,0xc06d876c1b41da06,0xa0dd06e07701b80d,0x81bc0de06f03743b,0x837c1bc1de06f037,0x7087803c00df0ef,0xe607287903c42e2,0x1cc0e607303981cc,0x79c5cc1e60730398,0x7583ac1d60ea0f48,0xec07603ac3d60eb0,0xde0ee0f687b03d80,0xbc1de0ef07783bc1,0x783bc1de0ef07783,0xf07783bc1de0ef07,0x1de0e]],#[#[0x8080200217a000bc,0xc0a03e0401d01808,0xe080360381a8180a,0xe0598e828c501206,0xb838cd41a63e0c31,0xdc22c6c106200799,0x661492d09c960498,0x390be1c05a4dc2b2,0x90680443201018c,0xc83a0541c01e0d8,0x6c200350f81a078,0x3141182108810442,0x9a0898ca44a63a24,0x98a452c402834213,0xb2582c64115b150a,0xf4417e1c0ba5085,0x9c960c8ca8620243,0xd80a86a03c3401c1,0x72c6c3831e1b81b0,0x3b02a1a0080eb0e0,0x1f18f0f40d878068,0xd4040818703f636,0x706504231c20820,0x8430401d80e0d804,0xe218151040787803,0x411a4c88ac6c4431,0x5092024480112380,0x544c32925994128c,0x2927b10138cd89a6,0x814a4b0a2c64506,0x900a6c683d01c1b8,0x66c470362a49e0fd,0x6362401b15b0e0aa,0x88c4020b187057,0x40d88806a3801d21,0x463c5a3402ce1c12,0xd6342e61c16d8d8b,0xf61c1280d8aec805,0x2c0a072022320082,0x7e06a4d02a298149,0x573352e994954c50,0x30c961818a4bec40,0x13c0d89806862c38,0xc805063c382fb1b,0x867c4033314194ca,0x833c981818d0a006,0xf1000a47403a3300,0xa4acc40693253418,0x705e92c2cb151618,0x3c30ca0148100c78,0x941b0100d60806a9,0x70de6386e340369,0x2272008388141c0,0x363a81a9d0074e6,0x98f1e0c74ee62876,0x18d8f6c407a3353c,0x60207ec383ec961f,0x3034390141fc0d0d,0x18e1d00d1006507,0xd40d0d8020813404,0xfe06876028409941,0x6d01c3b8142098d0,0x3c81a1bc070f0068,0x1ec0a0f40686e01c],#[0x106068823343e014,0x88592c421951f810,0x2428142100d10866,0x82180d10ec4c8601,0xd1100208501c4200,0x508701c440082200,0x264518a224021120,0x94228ca118c408b3,0xa11a63889028459,0xc688e6344619a228,0x328479942380a11e,0x808244071200508d,0xcca1240389203448,0x4050910284981424,0x24c0712]],52,((((((((((((((((((((((((((((0xc0482a120 <<< 64) ||| 0x704808120c02c260) <<< 64) ||| 0xb0782c080b0182c3) <<< 64) ||| 0xa0a828260a0802) <<< 64) ||| 0x8080a01828300109) <<< 64) ||| 0x8041e01070041a01) <<< 64) ||| 0xc0002a000980020) <<< 64) ||| 0x70001a000c05c) <<< 64) ||| 0x2a170685c06170c0) <<< 64) ||| 0x502a140785026120) <<< 64) ||| 0x80481e1206848061) <<< 64) ||| 0x20a82c200b0702c1) <<< 64) ||| 0xa0b078281c0a0682) <<< 64) ||| 0x82a0108004080101) <<< 64) ||| 0x8041e00020000600),((((((((((((0x3f <<< 64) ||| 0x8000000000000000) <<< 64) ||| 0xf000003c7c0000) <<< 64) ||| 0xf81f00003c78007e) <<< 64) ||| 0xfc380387f000000) <<< 64) ||| 0x7c0000ffe000003) <<< 64) ||| 0xf800001ffc00007f),((((((((((((0xc8610c33 <<< 64) ||| 0x2040bd55aaa2409) <<< 64) ||| 0x120082104c0c4894) <<< 64) ||| 0x280511230600200) <<< 64) ||| 0x4000902040618c30) <<< 64) ||| 0xf1224200030c808) <<< 64) ||| 0xd80118600040401b),1,[permutationMove ((0x18bdab49ca307906 <<< 64) ||| 0xc08128398ae6896a) ((0x18bdab49ca307906 <<< 64) ||| 0xc08128398ae6896a) [(0x1bd8000,0),(0x1b,10)] [(0x6c00,10)]]⟩
def c72 : List (Nat × List Nat × Nat × Nat) := [cutFact d50,cutFact d55,cutFact d52,cutFact d70,cutFact d71,cutFact d64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r72At0 : treeBlock 0 256 (checkRoot d72 c72) = true := by decide +kernel
theorem r72 : treeBlock 0 256 (checkRoot d72 c72) = true := r72At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n72At0 : treeBlock 0 32 (checkNode d72 c72) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n72At32 : treeBlock 32 32 (checkNode d72 c72) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n72At64 : treeBlock 64 32 (checkNode d72 c72) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n72At96 : treeBlock 96 32 (checkNode d72 c72) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n72At128 : treeBlock 128 20 (checkNode d72 c72) = true := by decide +kernel
theorem n72 : treeBlock 0 148 (checkNode d72 c72) = true := (@treeBlock_merge 0 64 84 (checkNode d72 c72) (@treeBlock_merge 0 32 32 (checkNode d72 c72) n72At0 n72At32) (@treeBlock_merge 64 32 52 (checkNode d72 c72) n72At64 (@treeBlock_merge 96 32 20 (checkNode d72 c72) n72At96 n72At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b72 : Lower d72.mask d72.roots (resultWord d72) (d72.fuel+1) :=
  certificateLower d72 c72 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b64) b71) b70) b52) b55) b50) (by decide +kernel) (by decide +kernel) r72 n72

def d73 : SearchCertificate := {d72 with mask := 31389600, roots := [928, 29696, 950272, 1082400, 4329600, 8659200, 17318400, 30408704]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b73 : Lower d73.mask d73.roots (resultWord d73) (d73.fuel+1) :=
  dagShiftLower (width := 25) (mask := d73.mask) (stock := d73.roots)
    (goal := resultWord d73) (oldMask := d72.mask) (old := d72.roots) (oldGoal := resultWord d72)
    [([(0x19ce400,0)],[(0x320,5),(0x80,6),(0x421000,1)])] b72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d74 : SearchCertificate := ⟨15153614,[14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064],7,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x305c04170 <<< 64) ||| 0xb0482a1203048041) <<< 64) ||| 0x20a830200c040300) <<< 64) ||| 0xc0c018302c0b0882) <<< 64) ||| 0xc100b0182c040b0a) <<< 64) ||| 0x81c20070681c0607) <<< 64) ||| 0xb00422010680410) <<< 64) ||| 0x10b05c2a170685c) <<< 64) ||| 0x10170185c2212080) <<< 64) ||| 0x481a120404806120) <<< 64) ||| 0xb030220c06830040) <<< 64) ||| 0xc0a82c200b0682c0) <<< 64) ||| 0xc0b0b01c22070401) <<< 64) ||| 0xc0c070101c2a0108) <<< 64) ||| 0x40c01018040401),((((((((((((0xc00000f8 <<< 64) ||| 0xfc0000ffc00) <<< 64) ||| 0x3e0f0003c3e00) <<< 64) ||| 0x1f0f0003c1f3c00) <<< 64) ||| 0x7c000003ff000) <<< 64) ||| 0x3fc000000f00000) <<< 64) ||| 0x3e000000f000001f),((((((((((((0x321088c0 <<< 64) ||| 0x2221000a63339c88) <<< 64) ||| 0x8264190c84343219) <<< 64) ||| 0xb40c0420345c0108) <<< 64) ||| 0x4406111080000222) <<< 64) ||| 0x10880088c4011080) <<< 64) ||| 0x4c44423100844023),2,[permutationMove ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) ((0x18946149ded57b9a <<< 64) ||| 0xc5a928398a418820) [(0x39ce,0),(0x70000,5)] [(0xe00000,5)],permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb62923088a4418e0) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb62923088a4418e0) [(0x842000,0),(0x210800,1),(0x4,4),(0x8,5),(0x2,6)] [(0x80,6),(0x100,5),(0x40,4),(0x421000,1)],permutationMove ((0x18942349deb67b9a <<< 64) ||| 0xb62923088a4418e0) ((0x18942349deb67b9a <<< 64) ||| 0xb62923088a4418e0) [(0x2000,0),(0x800,1),(0x20004,4),(0x40008,5),(0x10002,6)] [(0x400080,6),(0x800100,5),(0x200040,4),(0x1000,1)]]⟩
def c74 : List (Nat × List Nat × Nat × Nat) := [cutFact d5,cutFact d69,cutFact d60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r74At0 : treeBlock 0 256 (checkRoot d74 c74) = true := by decide +kernel
theorem r74 : treeBlock 0 256 (checkRoot d74 c74) = true := r74At0
theorem n74 : treeBlock 0 0 (checkNode d74 c74) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b74 : Lower d74.mask d74.roots (resultWord d74) (d74.fuel+1) :=
  certificateLower d74 c74 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b60) b69) b5) (by decide +kernel) (by decide +kernel) r74 n74

def d75 : SearchCertificate := {d14 with mask := 11906400, roots := [352, 11264, 360448, 1082400, 2164800, 8659200, 11534336]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b75 : Lower d75.mask d75.roots (resultWord d75) (d75.fuel+1) :=
  dagShiftLower (width := 25) (mask := d75.mask) (stock := d75.roots)
    (goal := resultWord d75) (oldMask := d14.mask) (old := d14.roots) (oldGoal := resultWord d14)
    [([(0xb58160,0)],[(0x2c00,10)])] b14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d76 : SearchCertificate := ⟨11906411,[11, 352, 11264, 360448, 1082401, 2164802, 8659208, 11534336],7,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x685010140 <<< 64) ||| 0x305006140a8480c1) <<< 64) ||| 0x20782c100b0182c2) <<< 64) ||| 0xa0a08028100a0302) <<< 64) ||| 0x8060a0a814200506) <<< 64) ||| 0x8140605078041a01) <<< 64) ||| 0x40042a00080001a) <<< 64) ||| 0x40000c000a85c) <<< 64) ||| 0x1a170405c06170a8) <<< 64) ||| 0x501e14080481e120) <<< 64) ||| 0x68481012018482a0) <<< 64) ||| 0xb0802c1a0b0302c1) <<< 64) ||| 0xe0a068281e050401) <<< 64) ||| 0x40c050a804200103) <<< 64) ||| 0x40601078000600),((((((((((((0xf000003f <<< 64) ||| 0xc00003cf80) <<< 64) ||| 0x38038000783cf) <<< 64) ||| 0x7fc7c3007c30c00) <<< 64) ||| 0xf800003fc000) <<< 64) ||| 0x7e000003c00000) <<< 64) ||| 0x1c000003fc00003f),((((((((((((0x8420422 <<< 64) ||| 0x4020d194d99c392) <<< 64) ||| 0x852c6b0662868780) <<< 64) ||| 0x2002001405020221) <<< 64) ||| 0x2201c25128000911) <<< 64) ||| 0x21200651808c810) <<< 64) ||| 0x8c81084400408005),1,[permutationMove ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) ((0x18bdab49ca307b86 <<< 64) ||| 0xc08128398a46896a) [(0xb58160,0),(0xb,10)] [(0x2c00,10)]]⟩
def c76 : List (Nat × List Nat × Nat × Nat) := [cutFact d14,cutFact d75,cutFact d55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r76At0 : treeBlock 0 256 (checkRoot d76 c76) = true := by decide +kernel
theorem r76 : treeBlock 0 256 (checkRoot d76 c76) = true := r76At0
theorem n76 : treeBlock 0 0 (checkNode d76 c76) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b76 : Lower d76.mask d76.roots (resultWord d76) (d76.fuel+1) :=
  certificateLower d76 c76 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b55) b75) b14) (by decide +kernel) (by decide +kernel) r76 n76

def d77 : SearchCertificate := {d76 with mask := 14071213, roots := [13, 416, 13312, 425984, 1082401, 4329604, 8659208, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b77 : Lower d77.mask d77.roots (resultWord d77) (d77.fuel+1) :=
  dagShiftLower (width := 25) (mask := d77.mask) (stock := d77.roots)
    (goal := resultWord d77) (oldMask := d76.mask) (old := d76.roots) (oldGoal := resultWord d76)
    [([(0x4,4),(0x94a400,0),(0x9,5)],[(0x80,6),(0x421000,1),(0x120,5)])] b76 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d78 : SearchCertificate := ⟨7576807,[7, 224, 7168, 229376, 1082401, 2164802, 4329604, 7340032],6,5,3,10,5,2,#[#[0x1440a16504eb05d8]],#[#[0x399c49a3]],#[#[0x282ca04eb836c0bb,0x1028bcd0c]],52,((((((((((((((((((((((((((((0xa830200c0 <<< 64) ||| 0x78300c0c0b02c220) <<< 64) ||| 0xb0782c040b0b0282) <<< 64) ||| 0xa0a08828200a0302) <<< 64) ||| 0x8040a0a81c200707) <<< 64) ||| 0x81c2c050a8142205) <<< 64) ||| 0x801404050b00422) <<< 64) ||| 0x1078042c000a800) <<< 64) ||| 0x2200080000c000b0) <<< 64) ||| 0x502a14078502c0c0) <<< 64) ||| 0x8830040c0a82c200) <<< 64) ||| 0xb0302c1e0a0b01c2) <<< 64) ||| 0x2070301c04070781) <<< 64) ||| 0x40c050a804200103) <<< 64) ||| 0x40401078000400),((((((((((((0x3 <<< 64) ||| 0x80000f003800070f) <<< 64) ||| 0xf0003800e03c0) <<< 64) ||| 0xfc7c7f810c30000) <<< 64) ||| 0xfffc000) <<< 64) ||| 0x7f0000003fc0000) <<< 64) ||| 0xfc0000003fc0003f),((((((((((((0x88c26263 <<< 64) ||| 0x488200da4575270d) <<< 64) ||| 0x5d05b282d0e2782) <<< 64) ||| 0x2008080810826631) <<< 64) ||| 0x9998a54920000000) <<< 64) ||| 0x1008000402) <<< 64) ||| 0x2480104040010105),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6292808804198e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6292808804198e5) [(0x108400,0),(0x210800,1),(0x4,4),(0x1,5),(0x2,6)] [(0x80,6),(0x20,5),(0x40,4),(0x421000,1)]]⟩
def c78 : List (Nat × List Nat × Nat × Nat) := [cutFact d24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r78At0 : treeBlock 0 256 (checkRoot d78 c78) = true := by decide +kernel
theorem r78 : treeBlock 0 256 (checkRoot d78 c78) = true := r78At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At0 : treeBlock 0 5 (checkNode d78 c78) = true := by decide +kernel
theorem n78 : treeBlock 0 5 (checkNode d78 c78) = true := n78At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b78 : Lower d78.mask d78.roots (resultWord d78) (d78.fuel+1) :=
  certificateLower d78 c78 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b24) (by decide +kernel) (by decide +kernel) r78 n78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d79 : SearchCertificate := ⟨24895223,[23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248],7,70,7,13,13,5,#[#[0xbd800bb8003f80,0x1026010bf800be8,0x200f024a001496,0x2682021020208202,0x4a48249a82326820,0x4627026268262602,0x5026056260431a0,0xa067ac054a00549a,0x8094a4073100601,0x626091a60901a090,0xa0148a0140a7a609,0x8a1a08a0208a0150,0x8a4a08a31e8a314,0xa60b6260b0260b62,0x7a60f4a00f6260c7,0x34a0103141001410,0x1a7a61801a166201,0x1e4a01d31e1b18a,0x1aa2198a201aa202,0xe2832024020233,0x73202831a2818e28,0x1943c0083c1983]],#[#[0x3e21f005d018a006,0xb4a5a02a1940884e,0x2910868023c21928,0xa0ac094ca987491a,0x815c02d856c0b605,0xc4c225f12f05742b,0x91a02ce1660b2858,0x3809bc2dc16d0b4,0x790bc05dc2e4572,0x4f607b03d05e80f4,0x20410207f13e89ec,0x41820c1041810c08,0x8604302181063830,0x140890c4061c30c1,0x4502281]],#[#[0x8105ec042ee0007f,0x102ff0617e030be,0xc92c851a002813,0x800f43a5301d28,0x6858108280821204,0xd6246691031e0c02,0x9b1834d8b19b450c,0x498e4a08724d434c,0x2708b134418981e9,0xd3a45e9b20f4c126,0x9828c4c1331a493,0x9401649a4a8d0054,0x92c0c3d625d2982e,0x10068c403203498,0x20369489a19a0d,0xec4c1e1a60e80d07,0x10144e804881e983,0x201048c054440292,0x9cc7a4c629251a09,0x5404c29620942504,0x2c7a615b13288668,0x150100b589946028,0x7803858f4ca419a,0x14a3349e18e12810,0x82f7a61725009808,0x580ca09c0986002,0x30c928062628a71a,0x3c560351f00f5925,0x40af49ad60d06806,0x1a19b102b4668500,0xc52d52806af4c340,0x806e63c360141b0,0xc40384a05b8cd0dc,0x81c80a0e408170,0x8cc4e806b7001038,0x4081789353c31a9d,0x20103d0141f1900f,0xb01a1f8070e80517,0x1190104c688031c3,0xf4051780283e0142,0x84640bf01a5f00a2,0x41020600cd100080,0x2180a10c66184334,0x3146688a32844008,0x8a02844014228ca,0x31405]],52,((((((((((((((((((((((((((((0x981422050 <<< 64) ||| 0x80141c0502014040) <<< 64) ||| 0x50c0042c01098042) <<< 64) ||| 0x201078041c010480) <<< 64) ||| 0x430000b0002a0009) <<< 64) ||| 0x8002200080001c00) <<< 64) ||| 0x48000c000c0502c) <<< 64) ||| 0x140a8501e140b030) <<< 64) ||| 0x220c07030040c0a8) <<< 64) ||| 0x2c200b0702c0c0b0) <<< 64) ||| 0x78281c0a0b01c220) <<< 64) ||| 0x70481c0c070101c1) <<< 64) ||| 0xe05048140c050a80) <<< 64) ||| 0x4200103004080101) <<< 64) ||| 0x41e00020000400),((((((((((((0x3c00000000000000 <<< 64) ||| 0x3c0f8) <<< 64) ||| 0x3f80003c00f8f) <<< 64) ||| 0xc07ffc0307070000) <<< 64) ||| 0x3) <<< 64) ||| 0xff0000fc0000000f) <<< 64) ||| 0xf0003fffc00000ff),((((((((((((((0x3070 <<< 64) ||| 0x3a2080809a9c9a08) <<< 64) ||| 0x92212454241340c8) <<< 64) ||| 0x920012483411e00) <<< 64) ||| 0x20004020404e0e0) <<< 64) ||| 0xe051244441010100) <<< 64) ||| 0x89000000080c0043) <<< 64) ||| 0x3200c0000040081b),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288808809198e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288808809198e5) [(0x118c400,0),(0x210800,1),(0x4,4),(0x11,5),(0x2,6)] [(0x80,6),(0x220,5),(0x40,4),(0x421000,1)]]⟩
def c79 : List (Nat × List Nat × Nat × Nat) := [cutFact d78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r79At0 : treeBlock 0 256 (checkRoot d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r79At256 : treeBlock 256 256 (checkRoot d79 c79) = true := by decide +kernel
theorem r79 : treeBlock 0 512 (checkRoot d79 c79) = true := (@treeBlock_merge 0 256 256 (checkRoot d79 c79) r79At0 r79At256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At0 : treeBlock 0 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At32 : treeBlock 32 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At64 : treeBlock 64 6 (checkNode d79 c79) = true := by decide +kernel
theorem n79 : treeBlock 0 70 (checkNode d79 c79) = true := (@treeBlock_merge 0 32 38 (checkNode d79 c79) n79At0 (@treeBlock_merge 32 32 6 (checkNode d79 c79) n79At32 n79At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b79 : Lower d79.mask d79.roots (resultWord d79) (d79.fuel+1) :=
  certificateLower d79 c79 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b78) (by decide +kernel) (by decide +kernel) r79 n79

def d80 : SearchCertificate := {d50 with mask := 12988800, roots := [384, 12288, 393216, 4329600, 8659200, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b80 : Lower d80.mask d80.roots (resultWord d80) (d80.fuel+1) :=
  dagShiftLower (width := 25) (mask := d80.mask) (stock := d80.roots)
    (goal := resultWord d80) (oldMask := d50.mask) (old := d50.roots) (oldGoal := resultWord d50)
    [([(0x842000,0)],[(0x80,6),(0x421000,1),(0x100,5)])] b50 (by decide +kernel)

def d81 : SearchCertificate := {d13 with mask := 29223936, roots := [27648, 884736, 1082368, 2164736, 8658944, 17317888, 28311552]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b81 : Lower d81.mask d81.roots (resultWord d81) (d81.fuel+1) :=
  dagShiftLower (width := 25) (mask := d81.mask) (stock := d81.roots)
    (goal := resultWord d81) (oldMask := d13.mask) (old := d13.roots) (oldGoal := resultWord d13)
    [([(0xb58000,0)],[(0x1080000,2),(0x2c00,10),(0x4000,12)])] b13 (by decide +kernel)

def d82 : SearchCertificate := {d13 with mask := 31388672, roots := [29696, 950272, 1082368, 4329472, 8658944, 17317888, 30408704]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b82 : Lower d82.mask d82.roots (resultWord d82) (d82.fuel+1) :=
  dagShiftLower (width := 25) (mask := d82.mask) (stock := d82.roots)
    (goal := resultWord d82) (oldMask := d13.mask) (old := d13.roots) (oldGoal := resultWord d13)
    [([(0x948000,0)],[(0x420000,1),(0x1080000,2),(0x2400,10),(0x1000,11),(0x4000,12)])] b13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d83 : SearchCertificate := ⟨32471070,[30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280],6,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0x705c08170 <<< 64) ||| 0x105c30120b0482a1) <<< 64) ||| 0x2070480812010483) <<< 64) ||| 0xc0a830260c0803) <<< 64) ||| 0x80c01830300b0b) <<< 64) ||| 0x2c260b0882c080b) <<< 64) ||| 0x182c040b0c0042c) <<< 64) ||| 0x109804220107004) <<< 64) ||| 0x1a010c05c2c170a8) <<< 64) ||| 0x5c1a170185c26120) <<< 64) ||| 0x8848201206848061) <<< 64) ||| 0x20b030220c070301) <<< 64) ||| 0xa0c010302a0b0802) <<< 64) ||| 0xc1c0b0682c2a0108) <<< 64) ||| 0x40801018040401),((((((((((((0xe000000f <<< 64) ||| 0x8000000000000000) <<< 64) ||| 0xff80000ffc0000) <<< 64) ||| 0x7e000003e000001) <<< 64) ||| 0xfff0001ff1f80000) <<< 64) ||| 0x7c000007ffc0003) <<< 64) ||| 0xfe0000003f00001f),((((((((((((0x1c61830e <<< 64) ||| 0x2110d35552a8408) <<< 64) ||| 0x44000208118c4222) <<< 64) ||| 0x880a544232010428) <<< 64) ||| 0x210198001860c) <<< 64) ||| 0x710888200003108) <<< 64) ||| 0xc6061861c0084207),1,[permutationMove ((0x1394614c5ed57b9a <<< 64) ||| 0xc5a928398a418820) ((0x1394614c5ed57b9a <<< 64) ||| 0xc5a928398a418820) [(0x781e,0),(0xf0000,5)] [(0x1e00000,5)]]⟩
def c83 : List (Nat × List Nat × Nat × Nat) := [cutFact d60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r83At0 : treeBlock 0 256 (checkRoot d83 c83) = true := by decide +kernel
theorem r83 : treeBlock 0 256 (checkRoot d83 c83) = true := r83At0
theorem n83 : treeBlock 0 0 (checkNode d83 c83) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b83 : Lower d83.mask d83.roots (resultWord d83) (d83.fuel+1) :=
  certificateLower d83 c83 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b60) (by decide +kernel) (by decide +kernel) r83 n83

def d84 : SearchCertificate := {d83 with mask := 32472000, roots := [960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b84 : Lower d84.mask d84.roots (resultWord d84) (d84.fuel+1) :=
  dagShiftLower (width := 25) (mask := d84.mask) (stock := d84.roots)
    (goal := resultWord d84) (oldMask := d83.mask) (old := d83.roots) (oldGoal := resultWord d83)
    [([(0x18c6000,0),(0x210800,1)],[(0x300,5),(0x40,4),(0x421000,1),(0x80,6)])] b83 (by decide +kernel)

def d85 : SearchCertificate := {d0 with mask := 12595584, roots := [384, 12288, 4198528, 8397056, 12582912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b85 : Lower d85.mask d85.roots (resultWord d85) (d85.fuel+1) :=
  dagShiftLower (width := 25) (mask := d85.mask) (stock := d85.roots)
    (goal := resultWord d85) (oldMask := d0.mask) (old := d0.roots) (oldGoal := resultWord d0)
    [([],[(0x802100,5),(0x401080,7)])] b0 (by decide +kernel)

def d86 : SearchCertificate := {d66 with mask := 16236000, roots := [480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b86 : Lower d86.mask d86.roots (resultWord d86) (d86.fuel+1) :=
  dagShiftLower (width := 25) (mask := d86.mask) (stock := d86.roots)
    (goal := resultWord d86) (oldMask := d66.mask) (old := d66.roots) (oldGoal := resultWord d66)
    [([(0x94a400,0),(0x210800,1)],[(0x421000,1),(0x120,5),(0x80,6),(0x40,4)])] b66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d87 : SearchCertificate := ⟨16236015,[15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640],9,0,1,1,1,1,#[],#[],#[],52,((((((((((((((((((((((((((((0xb00422010 <<< 64) ||| 0x78041a01040042c0) <<< 64) ||| 0xa8002200080001) <<< 64) ||| 0xa00040000c000b05) <<< 64) ||| 0xc2a170685c101701) <<< 64) ||| 0x85c2c140a8501e14) <<< 64) ||| 0x88482012078481a) <<< 64) ||| 0x120404806120b030) <<< 64) ||| 0x220c06830040c0a8) <<< 64) ||| 0x2c200b0682c0c0b0) <<< 64) ||| 0x78281a0a0b01c220) <<< 64) ||| 0x70401c0c070101c1) <<< 64) ||| 0xe05040140c050a80) <<< 64) ||| 0x4200103004060101) <<< 64) ||| 0x41e00018000400),((((((((((((((0xff <<< 64) ||| 0xf8fc0) <<< 64) ||| 0x3c0f8) <<< 64) ||| 0xf8000003c00f80) <<< 64) ||| 0x7f07000307070000) <<< 64) ||| 0xfc0000000000003) <<< 64) ||| 0xff0000000000000f) <<< 64) ||| 0xf00fff00000000ff),((((((((((((((0x860c6 <<< 64) ||| 0x2208080186381c8) <<< 64) ||| 0x92212c50848340c8) <<< 64) ||| 0x902942403411e02) <<< 64) ||| 0x1200204046180) <<< 64) ||| 0x1e11244441042010) <<< 64) ||| 0x8900000831008043) <<< 64) ||| 0x320000080440081b),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6292308804418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6292308804418e5) [(0x94a400,0),(0x210800,1),(0x4,4),(0x9,5),(0x2,6)] [(0x80,6),(0x120,5),(0x40,4),(0x421000,1)]]⟩
def c87 : List (Nat × List Nat × Nat × Nat) := [cutFact d66,cutFact d86]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r87At0 : treeBlock 0 256 (checkRoot d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r87At256 : treeBlock 256 256 (checkRoot d87 c87) = true := by decide +kernel
theorem r87 : treeBlock 0 512 (checkRoot d87 c87) = true := (@treeBlock_merge 0 256 256 (checkRoot d87 c87) r87At0 r87At256)
theorem n87 : treeBlock 0 0 (checkNode d87 c87) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b87 : Lower d87.mask d87.roots (resultWord d87) (d87.fuel+1) :=
  certificateLower d87 c87 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b86) b66) (by decide +kernel) (by decide +kernel) r87 n87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d88 : SearchCertificate := ⟨32537631,[31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856],6,69,7,12,12,5,#[#[0xde0017c001f80,0x7c002f4003d80077,0x378006e800bf001,0x8007a800ee001da0,0x1a010fa001f2003d,0x334004080080d010,0xc0803810c7018200,0x681c090381a0631,0x20100401a089400e,0x2046260894c10680,0x1a0a3401206827d,0xb034160502cd005,0x4018038300406620,0xd8803406068080dc,0x3f10073200e0101,0x70d0081a0102002,0xfb201ec3c3ac686c,0xa2b640452807d900,0x345c050b8071749,0x7c668e0cd1849a2e,0x3143f628]],#[#[0x2c2282223201010,0x8244238632330130,0x6415e35835234c34,0x680680680680661,0x8268068068068068,0x7427217016e16c16,0x8208207e27c1782,0x2082082082082082,0x8e18648608418218,0x940940940921901,0x6096094194094094,0x9a19819809619609,0xa20a20a209e29c1,0xa2]],#[#[0xee081bc082f8003f,0x82f8285e8407b060,0x4486f080dd0e17e1,0x7b0c0f5161dc283b,0x341e1f4383e468,0x2668048100881a1,0x63858070a98e1404,0x680d0c812180342e,0xe8201c03437280,0xfa420c4c3f29878d,0x2403446680880d10,0x404e068980a129a0,0x7880a8071480828c,0xbb101680c2c0105,0x418e20306405e02,0xa80e3401066020c8,0x37c3c6c050d98d1,0x3475280e5901c32,0x6e068e8cd1c99a38,0x38f0071e49a3b640,0x24d1f81a3e0287a0,0x2080841334800310,0x14436288405108cd,0x402886039118a223,0x4]],52,((((((((((((((((((((((((((((0x685008140 <<< 64) ||| 0x185004140c0302a0) <<< 64) ||| 0xc02030060c0c02c2) <<< 64) ||| 0xc0b0202c060b0102) <<< 64) ||| 0xc300a0b0282a0a02) <<< 64) ||| 0x28060a010283001) <<< 64) ||| 0xb0041c010680430) <<< 64) ||| 0xb0002a0007000) <<< 64) ||| 0x1a000c05c2c170a8) <<< 64) ||| 0x5c1a170185c30140) <<< 64) ||| 0xb0502a140b0301c0) <<< 64) ||| 0xc06830040c0a82c1) <<< 64) ||| 0xc0b0682c1c0a0682) <<< 64) ||| 0x82a0102004060101) <<< 64) ||| 0x40800018000400),((((((((((((0xf000000f <<< 64) ||| 0xf000000000000000) <<< 64) ||| 0xf800000) <<< 64) ||| 0xf0000000f00000f8) <<< 64) ||| 0x1e0000e78f007e1f) <<< 64) ||| 0x701870fffe0000f) <<< 64) ||| 0xf8000001ff00007f),((((((((((((0xcc719ce <<< 64) ||| 0x788404aa49528445) <<< 64) ||| 0x24a1104211822921) <<< 64) ||| 0x4a2884290090401) <<< 64) ||| 0x42108400000000) <<< 64) ||| 0x8000063106) <<< 64) ||| 0x7807338e0008103f),0,[]⟩
def c88 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88At0 : treeBlock 0 256 (checkRoot d88 c88) = true := by decide +kernel
theorem r88 : treeBlock 0 256 (checkRoot d88 c88) = true := r88At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At0 : treeBlock 0 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At32 : treeBlock 32 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At64 : treeBlock 64 5 (checkNode d88 c88) = true := by decide +kernel
theorem n88 : treeBlock 0 69 (checkNode d88 c88) = true := (@treeBlock_merge 0 32 37 (checkNode d88 c88) n88At0 (@treeBlock_merge 32 32 5 (checkNode d88 c88) n88At32 n88At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b88 : Lower d88.mask d88.roots (resultWord d88) (d88.fuel+1) :=
  certificateLower d88 c88 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r88 n88

def d89 : SearchCertificate := {d88 with mask := 32538592, roots := [992, 31744, 1049632, 2099264, 4198528, 8397056, 16794112, 32505856]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b89 : Lower d89.mask d89.roots (resultWord d89) (d89.fuel+1) :=
  dagShiftLower (width := 25) (mask := d89.mask) (stock := d89.roots)
    (goal := resultWord d89) (oldMask := d88.mask) (old := d88.roots) (oldGoal := resultWord d88)
    [([(0x1906400,0),(0x200800,1)],[(0x320,5),(0x80,6),(0x40,4),(0x401000,1)])] b88 (by decide +kernel)

def d90 : SearchCertificate := {d22 with mask := 9741600, roots := [288, 9216, 294912, 1082400, 8659200, 9437184]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b90 : Lower d90.mask d90.roots (resultWord d90) (d90.fuel+1) :=
  dagShiftLower (width := 25) (mask := d90.mask) (stock := d90.roots)
    (goal := resultWord d90) (oldMask := d22.mask) (old := d22.roots) (oldGoal := resultWord d22)
    [([(0x948000,0)],[(0x2520,5)])] b22 (by decide +kernel)

def d91 : SearchCertificate := {d13 with mask := 31359904, roots := [928, 950272, 1081376, 4325504, 8651008, 17302016, 30408704]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b91 : Lower d91.mask d91.roots (resultWord d91) (d91.fuel+1) :=
  dagShiftLower (width := 25) (mask := d91.mask) (stock := d91.roots)
    (goal := resultWord d91) (oldMask := d13.mask) (old := d13.roots) (oldGoal := resultWord d13)
    [([(0x948000,0)],[(0x420000,1),(0x1080000,2),(0x120,5),(0x80,6),(0x200,7)])] b13 (by decide +kernel)

def d92 : SearchCertificate := {d25 with mask := 295200, roots := [288, 32800, 262400, 294912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b92 : Lower d92.mask d92.roots (resultWord d92) (d92.fuel+1) :=
  dagShiftLower (width := 25) (mask := d92.mask) (stock := d92.roots)
    (goal := resultWord d92) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([],[(0x20,4),(0x100,6),(0x8000,9),(0x40000,11)])] b25 (by decide +kernel)

def d93 : SearchCertificate := {d55 with mask := 14071200, roots := [416, 13312, 425984, 1082400, 4329600, 8659200, 13631488]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b93 : Lower d93.mask d93.roots (resultWord d93) (d93.fuel+1) :=
  dagShiftLower (width := 25) (mask := d93.mask) (stock := d93.roots)
    (goal := resultWord d93) (oldMask := d55.mask) (old := d55.roots) (oldGoal := resultWord d55)
    [([(0x94a400,0)],[(0x80,6),(0x421000,1),(0x120,5)])] b55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d94 : SearchCertificate := ⟨24871671,[23, 736, 753664, 1081377, 2162754, 4325508, 17302032, 24117248],5,4,3,12,6,3,#[#[0x1c528040d085d8]],#[#[0x30c29301]],#[#[0x29409328103400bb,0x301cac40]],52,((((((((((((((((((((((((((((0x48500c140 <<< 64) ||| 0x205004140c01c2a0) <<< 64) ||| 0x70981c20070781c0) <<< 64) ||| 0x8070c0142c050a81) <<< 64) ||| 0x4260508814200502) <<< 64) ||| 0x1404050c0042c01) <<< 64) ||| 0x980422010780412) <<< 64) ||| 0x10c0002c000a800) <<< 64) ||| 0x2600088002000048) <<< 64) ||| 0xc000c0502c140) <<< 64) ||| 0xa8501e140b01c220) <<< 64) ||| 0x70481c0c070101c1) <<< 64) ||| 0xe05048140c050a80) <<< 64) ||| 0x4200103004080101) <<< 64) ||| 0x41e00020000400),((((((((((((0xf0000000 <<< 64) ||| 0xf000000000000000) <<< 64) ||| 0xfc000000f8000) <<< 64) ||| 0x3f00000f8f03f) <<< 64) ||| 0xc0fff07070000000) <<< 64) ||| 0xfffc0000f) <<< 64) ||| 0xf0000003fff000ff),((((((((((((0xc3830e0 <<< 64) ||| 0xe8080aa64a992822) <<< 64) ||| 0x12101254484c8094) <<< 64) ||| 0x5090025211e00080) <<< 64) ||| 0x2001040403870e1) <<< 64) ||| 0xc14444c000010303) <<< 64) ||| 0x3203040c0000081b),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a88808809198e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a88808809198e5) [(0x1188000,0),(0x210000,1),(0x4,4),(0x11,5),(0x2,6)] [(0x80,6),(0x220,5),(0x40,4),(0x420000,1)]]⟩
def c94 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r94At0 : treeBlock 0 256 (checkRoot d94 c94) = true := by decide +kernel
theorem r94 : treeBlock 0 256 (checkRoot d94 c94) = true := r94At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n94At0 : treeBlock 0 4 (checkNode d94 c94) = true := by decide +kernel
theorem n94 : treeBlock 0 4 (checkNode d94 c94) = true := n94At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b94 : Lower d94.mask d94.roots (resultWord d94) (d94.fuel+1) :=
  certificateLower d94 c94 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r94 n94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d95 : SearchCertificate := ⟨24894487,[23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248],5,3,2,12,5,2,#[#[0x310103442ec]],#[#[0x840e1]],#[#[0x5881650081a00bb]],52,((((((((((((((((((((((((((((0x9830200c0 <<< 64) ||| 0x7830080c0c02c2c0) <<< 64) ||| 0xb0982c220b0782c0) <<< 64) ||| 0x80b0102c300a0b02) <<< 64) ||| 0x82a0a09828220a08) <<< 64) ||| 0x28080a010283001) <<< 64) ||| 0xb0042601088041e) <<< 64) ||| 0x10700430000b000) <<< 64) ||| 0x2a00098002200080) <<< 64) ||| 0x1c000c0502c140) <<< 64) ||| 0xa8501e140b030220) <<< 64) ||| 0xc07030040c0a82c2) <<< 64) ||| 0xb0702c1e0a0702) <<< 64) ||| 0x82a0108004080101) <<< 64) ||| 0x41e00020000400),((((((((((0xf000000000000000 <<< 64) ||| 0xf00000000f0000) <<< 64) ||| 0xfe01f8000e78001f) <<< 64) ||| 0xe07ff01870000000) <<< 64) ||| 0xffffe0000f) <<< 64) ||| 0xf8000001fff0007f),((((((((((((0xc1c1870 <<< 64) ||| 0xe88409a5254c9822) <<< 64) ||| 0x9205292a244d0094) <<< 64) ||| 0x4801220c602080) <<< 64) ||| 0x10010104e383870) <<< 64) ||| 0xe145240000008102) <<< 64) ||| 0x280106060000101b),1,[permutationMove ((0x11bd84c9cb0473db <<< 64) ||| 0x402928398b01d42b) ((0x11bd84c9cb0473db <<< 64) ||| 0x402928398b01d42b) [(0x480402,0),(0x4000,1),(0x20000,7),(0x1000,8),(0x1,11),(0x10,12),(0x4,19)] [(0x200000,19),(0x10000,12),(0x800,11),(0x100000,8),(0x1000000,7),(0x8000,1)]]⟩
def c95 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r95At0 : treeBlock 0 256 (checkRoot d95 c95) = true := by decide +kernel
theorem r95 : treeBlock 0 256 (checkRoot d95 c95) = true := r95At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n95At0 : treeBlock 0 3 (checkNode d95 c95) = true := by decide +kernel
theorem n95 : treeBlock 0 3 (checkNode d95 c95) = true := n95At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95 : Lower d95.mask d95.roots (resultWord d95) (d95.fuel+1) :=
  certificateLower d95 c95 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r95 n95

def d96 : SearchCertificate := {d95 with mask := 24895200, roots := [736, 23552, 753664, 1082400, 2164800, 4329600, 17318400, 24117248]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b96 : Lower d96.mask d96.roots (resultWord d96) (d96.fuel+1) :=
  dagShiftLower (width := 25) (mask := d96.mask) (stock := d96.roots)
    (goal := resultWord d96) (oldMask := d95.mask) (old := d95.roots) (oldGoal := resultWord d95)
    [([(0x118c400,0),(0x210800,1)],[(0x421000,1),(0x220,5),(0x80,6),(0x40,4)])] b95 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d97 : SearchCertificate := ⟨623219,[19, 608, 32801, 65602, 524816, 622592],3,2,2,10,3,1,#[#[0xca103c]],#[#[0x119]],#[#[0xe5000f]],18,((((((((0x9814200502014260 <<< 64) ||| 0x1078041201098002) <<< 64) ||| 0x48000c000781) <<< 64) ||| 0x4120503014200103) <<< 64) ||| 0x40801078000800),((0x1c <<< 64) ||| 0x738fe3e03807f1f),((0xdb24ada4541 <<< 64) ||| 0x4e0208204da08005),1,[permutationMove ((0x18bdab49ca29239a <<< 64) ||| 0xc5aa083982f188a0) ((0x18bdab49ca29239a <<< 64) ||| 0xc5aa083982f188a0) [(0x80041,0),(0x2,4),(0x200,7),(0x10,11)] [(0x8000,11),(0x10000,7),(0x20,4)]]⟩
def c97 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r97At0 : treeBlock 0 64 (checkRoot d97 c97) = true := by decide +kernel
theorem r97 : treeBlock 0 64 (checkRoot d97 c97) = true := r97At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At0 : treeBlock 0 2 (checkNode d97 c97) = true := by decide +kernel
theorem n97 : treeBlock 0 2 (checkNode d97 c97) = true := n97At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b97 : Lower d97.mask d97.roots (resultWord d97) (d97.fuel+1) :=
  certificateLower d97 c97 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) (by decide +kernel) r97 n97

def d98 : SearchCertificate := {d97 with mask := 688821, roots := [21, 672, 32801, 131204, 524816, 688128]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b98 : Lower d98.mask d98.roots (resultWord d98) (d98.fuel+1) :=
  dagShiftLower (width := 25) (mask := d98.mask) (stock := d98.roots)
    (goal := resultWord d98) (oldMask := d97.mask) (old := d97.roots) (oldGoal := resultWord d97)
    [([(0x88000,0),(0x11,5),(0x4,4)],[(0x20000,1),(0x220,5),(0x80,6)])] b97 (by decide +kernel)

def d99 : SearchCertificate := {d97 with mask := 7569415, roots := [7, 229376, 1081345, 2162690, 4325380, 7340032]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b99 : Lower d99.mask d99.roots (resultWord d99) (d99.fuel+1) :=
  dagShiftLower (width := 25) (mask := d99.mask) (stock := d99.roots)
    (goal := resultWord d99) (oldMask := d97.mask) (old := d97.roots) (oldGoal := resultWord d97)
    [([(0x18003,0),(0x20004,2)],[(0x300000,15),(0x400000,13)])] b97 (by decide +kernel)

def d100 : SearchCertificate := {d97 with mask := 7569632, roots := [224, 229376, 1081376, 2162752, 4325504, 7340032]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b100 : Lower d100.mask d100.roots (resultWord d100) (d100.fuel+1) :=
  dagShiftLower (width := 25) (mask := d100.mask) (stock := d100.roots)
    (goal := resultWord d100) (oldMask := d97.mask) (old := d97.roots) (oldGoal := resultWord d97)
    [([(0x8000,0),(0x10000,3)],[(0x20000,1),(0x100000,15),(0x400000,16),(0x200000,12),(0x20,5),(0x80,6),(0x40,2)])] b97 (by decide +kernel)

def d101 : SearchCertificate := {d25 with mask := 304128, roots := [9216, 33792, 270336, 294912]}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b101 : Lower d101.mask d101.roots (resultWord d101) (d101.fuel+1) :=
  dagShiftLower (width := 25) (mask := d101.mask) (stock := d101.roots)
    (goal := resultWord d101) (oldMask := d25.mask) (old := d25.roots) (oldGoal := resultWord d25)
    [([],[(0x8400,9),(0x42000,11)])] b25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d102 : SearchCertificate := ⟨33554431,[31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856],10,2629,12,13,19,6,#[#[0xc0005ee0000ff000,0x22ff00017e8000be,0x600080d800405400,0x4c6c00262a00102,0x4000149a800a4b00,0xa5680052820029,0x882002c380014ad8,0x162d000b164005,0x5570005eb4002c5b,0xa00492c002020001,0x24a7001253400926,0x6000989c00494f00,0x725900292800131,0x2600180a800c03c0,0xcc4000604e0030,0x65900331a80198a4,0x801a4d400d258006,0xd2b200694e0034a6,0xe004928001b13800,0x2013001005400801,0x5400831e00402700,0x41a60020d080106,0x8a4010c4000834e0,0x863500431a0021,0x32c802190c010c82,0x401126a00892c004,0x89430044a1002250,0xc802253801129a00,0x1189c008c420044a,0x4d0047a200231600,0x23d3c011e9c008f,0x6c00a02a0059280,0x502c0028130014,0x98d8014c5400a05a,0x800a65a00532c002,0x549a802a4d001525,0x401528000a93600,0xa9650054ad002a5,0x2c802b1040158700,0x158ca00ac5a0056,0x55c0057b2002bd68,0x3007001aaca00b,0x8c9800c31c006020,0x8007aae003253001,0x38ca001c08000e02,0xb400e64c00732000,0x74ad003a50001cc,0xd0022ab800ec4c0,0x1032a00818f0040,0x31a80418a4020c40,0x20c9e01064e008,0x94d00849a80424b,0x7004253c02129c01,0x2405401325000862,0x4000a01b00555700,0x52500028cb40146,0x8b2014c3800a4ad0,0xb4a7005d570029,0x2568031280019250,0x801a33600daae006,0xd49b806a4d803525,0x3803529a01a94100,0x1ac3800d4a7806a5,0x27806b1040358720],#[0x3a4a001af4e00d6,0x95a00e4a60070d08,0x7316803988401c,0xeab801cf4d00e7a2,0xd00f49a807a4b003,0x7b16803d2b401e94,0x84025250011aae00,0x1262c00931300486,0x570049e9a024c5a0,0x30f4c01662600a5,0x31480c1880060050,0xc060c84030641018,0xf440184a100c190,0x200ca560065e9a03,0x69280034f590197a,0x4101a4a700d25300,0xd4940069eb0034c,0x280038c5801b92c8,0x1d7ac00e2560071,0x310007a4c803ac64,0xe03e34e01f62c00f,0xf7a200fb13807d29,0x680864a003ef4f01,0x44010022aae010b1,0xac0110d000880980,0x8c09804601c0231,0x4202432c01198d0,0x8120c74090628048,0x686048335024194,0x90243100120d3409,0x2190c090c6a04862,0x88048c4202432681,0x25020012bd14091e,0x13809588004a04e0,0x50634027928012b,0x32c01419000a006c,0x80ad870050936028,0x894c02b4a001580d,0x17a5000b52b005,0xc408406201003162,0x420311a001881300,0x18a5080c46b00623,0x38064f4403162c0,0x3202601901080c8,0x19080c8c68064334,0x8064c5803232c019,0x300f01980480cde8,0x500cc08406603603,0x6632803318e8198c,0x9b8198cd40cc6520,0xcc69a0663430331,0x6350333148199880,0x81998dc0ccc6c066,0xd26c06664d033321,0x203361c019a5300c,0x9bd100cd886066c4,0x800680360347a281,0x3419401a01380d00,0xe00d12b00686360,0x68c4103462001a3,0xf01ac9400d189c,0x80d4c8406a358035,0xcf4403562c01aa50,0xa01b0cd00d805406],#[0xd8c8406c64003631,0x4203649601b19600,0x1b25640d929a06c9,0x62806ef4403662c0,0x3719401b8c740dc,0x8d640dc66a06e329,0x806e62903731001b,0x732c81b98d40dcc6,0x600dd29c06e93403,0x7125003762701ba5,0x8e81c0c500e00840,0xe06520703280381,0x34303819b81c0cd4,0x81c18800e069a070,0xc6c070635038314,0xd03832181c18dc0e,0xc25300e126c07064,0x88070c4303861c01,0x3902701cbd140e1e,0x5600e4c6c0723280,0x72c4103961c01ca,0x4a601d18d80ea4a0,0xecc68076c3803a,0x694203b32101d990,0x1e3d100ed8b007,0xf0c5607862a03c31,0x3703c31b01e18d40,0x1e19080f0c820786,0x25a07892c03c3268,0x3c49b81e24d40f1,0x30e00f129a078943,0x6078c4203c62081e,0xd32001ebd100f188,0xd80f4cb007a64203,0x7ac3803d4a101ea4,0xa201eb1640f58b00,0xf8cb007c34203e7,0xf4403e62c01f2508,0x1fa5000fccc807e,0x5e88080942040632,0x4261c020a56010,0x1253010928408494,0x88084c5904262c02,0x434a60218d0810de,0x4d0110684088c580,0x8894e0444a10222,0x62702231301112b0,0x1152c808b250044,0xec580464ac023319,0x23a56011d28008,0x29898092f4404862,0x4104a62002530e01,0x25993c12cc9c096c,0x882096c3804b4a78,0x4b621825b10812d,0xbd1012d89e096c4e,0x809925004b7a7825,0x10200288070145e8,0x601446380a205805,0xa26640513260288d,0x32028bd901452980,0x1480800a40280529,0x3580521940290160,0x291930148c800a4],#[0x98980a49640524a0,0x40539320293d9014,0x98c7814c09c0a603,0x400a634e05319502,0x5331502998a414cc,0x96414cc9c0a66350,0xa69350534960299,0x4ac829a53814d29a,0x14de9c0a6c4e053,0x804e05492c829c94,0x702a0ca815063c0a,0x50c500a86200541a,0x3405431502a18a41,0x2a1904150c6a0a86,0x26a0a892c05432c8,0x544ac82a2504151,0xc940151e9c0a8c58,0xaa34c05502602a,0x532002a98d0154c5,0x90155e980aac6405,0xaef6405633202b3d,0xb202ba50015cc800,0x16009c0b0f640574,0x62905831402c1880,0x82c18d0160c540b0,0x12580b065905831a,0x90584a782c24d416,0xcc9401618b00b095,0xc80b263405931402,0x5b49602db1601698,0x94016d89c0b69350,0xb894005c92c82dc,0x62002ea500175ec8,0x17866c0bcf6405d,0xc94105e49b02f24b,0xc82f253817929a0b,0x798820bcc3805e4a,0x5805e7a702f31641,0x2fc96417a4a00bcf,0xec80be96405f4a60,0x60632030499017d,0xb13018d8c80c5264,0x80c6f6406362c031,0x57b203231901924c,0x901958c80cac4c06,0xd0f640677a6033c9,0xad03425681a06b40,0x1aeab80d12500687,0x34006c0080364940,0x36c9401b0c800d8,0x92840dd25006d00f,0x6e7a203731081b,0x88cd01c64a00df25,0xa00e26400711a703,0x721a703900701ca4,0x9401c92800e464e0,0xe6334073015039c,0x3200398d381cc680,0x1cd29a0e692c073,0x864e07401b03a494,0x803a31041d18700e,0xd4c840ea63407592,0x420754a103a99381,0x3b49401d5e880eac],#[0x2800ec64c07631a0,0x774a003b80d81dd,0xa5001e24a00eec41,0xc0f601207b92803c,0xb18e83d8c501ec03,0x801ec6860f634207,0xf664207b32083d98,0xf03e3d101ecc860,0x1f40540fb25007c0,0x64e07d31a03e8d38,0x3ea5341f52580fa,0xde880fc64207e928,0x7f32703f98d01f,0x193820006c10125,0x7010094e08049b04,0x81310040c9402018,0x938204c821026290,0x1072500814a70409,0x4a604200d8211e88,0x21a4a010894e084,0x802808c00e045250,0x460d3023068011,0x352b011864c08c32,0x4e08d3200468cd82,0x46a53423525811a6,0x4a011ac4108d61c0,0x8f32604718d023a,0xa53423d25811e336,0x812925008f620847,0x661c04b0cd825a4a,0x802664a012cc4109,0x3264109931504c98,0x2804ca5042652581,0x26926a13492c09a9,0x92c09b19b04dbd10,0x4da50426d280136,0xd882136c3809b4a7,0xc09c4a604e494026,0xea53027408413ac4,0xa013ac3809d4a704,0x9f62084f30e027a4,0x10027d26a13e92c0,0x144f440a14a5050b,0x627051a50828d880,0x82a0c9814f2500a3,0xc380a84a705424d,0x5831302aa4a015,0xcd29816494c0b04a,0x580b64a605b31302,0x5f31042e24a016e9,0x66c17c3350be18a0,0xbe61c05f0cdc2f8,0x31342fd87017ec41,0x81806420c0320060,0x231a0613d34301e8,0x38319eb0186c4c0c,0x8e34e0c792806325,0x28063b0e031d29c1,0x32de9a194f440ca9,0xc580cc626065a4d4,0x670138339eb0198,0x12981a52500ce7a2,0x80d932086ca53835,0xdb0e036d8981b4c3],#[0x981bf2500dc62086,0xe202607100d03898,0x8d838c06c1c6f440,0x1cc3280e661c0719,0x4074bd10398698,0x43a403a1d20110e9,0x204d0e901a87480a,0x48748c743a46281d,0xa469a1d23350e919,0x380ea61c074a4d83,0x758cd03ac6501d6c,0x6681d8f440eb1a10,0xec1a60760d083b0,0xbd103b12581d862a,0xc1da34c0ed01b076,0xe7a2076b0e03b4c6,0xe03c1e881de3580e,0xe26420f131a078b0,0xa207900d83c9e881,0x3e1e881e86580f37,0x9340f961c07c1908,0x7f24b03f40541fa,0xcc501fc3580fe1a0,0xa10049607f98a83f,0x1990040d25820062,0x6c21233610932608,0xa61c084a530424c,0x8d04280b02140341,0x21603410b4ac0851,0x31b085813042c06c,0x42d87021694c10b,0x863610c01b0863d1,0xa086b0e043129821,0x38c6c21c95810d31,0x381104ac087b0e04,0x8900a044a4a0220c,0xc822246361123100,0x1124a60891934448,0x8ca044c050226c38,0x2289581131ac089,0x419b08a0ca045005,0xe045129822834c11,0x2a3361157a208a30,0xa688aa4b04546982,0x45929822cc381154,0x95811761c08b2534,0x8c8d38465870230,0xe4a0232c38119327,0x611b19b08d813046,0xdb0e046d29823663,0x5023802811c7a208,0x1c19b08e0cd04706,0x8d8470c4023834c1,0x23894c11c32688e1,0x408ebd10471870,0x447403823a01111d,0xa04d11d01488e807,0x408e8c7447462823,0x7469a23a32911d19,0x4211d32608e98a04,0x8f0020479e8823a9,0x3a23c01c11e0088,0x11e01a88f00a4478,0xc7447862823c04d],#[0xa23c32a11e19488f,0xe31508f0d3447866,0xd847925823c64c11,0x3e32a11f61c08f24,0x1c08fa4b047cc802,0x4806682403281206,0x6361201a10900cd8,0x9030e0481298240,0x463c2423141217a2,0xa1211948908c7c48,0x8cdc48465624232,0x422426201211a089,0x2131589098a4484c,0x4b0484c822426371,0x24293712149b090a,0x19a09130e4485870,0x488684244336122,0x46361223150910d3,0x6891253048925824,0x8de88244c381224a,0x361231a609180d84,0x91b0e048d2982466,0xc682483581247a20,0x1251ac092a560490,0x30e0498c6c24c958,0x824e64c1277a2093,0x831a09430e049d25,0x304a0c8425063612,0x50c381284a689425,0xa609480d84a5e882,0x4a806c254f441294,0x64c12a31b09518a0,0x9599604ade88254,0x52b025865812c4ac,0x212f7a2096b0e04b,0x7990c4bc68625e34,0x6e25e93612f49609,0x2f4a1897a5084bd2,0x10c4bd87225ec381,0x26ac381307a2097b,0x32c09a8ca04d4038,0x84d803826c940135,0xc92c13632609b0ca,0x209b30e04d926c26,0xdccb026e01c1377a,0x2a13818f09c24d04,0x9c18d44e0c402703,0x26827092c1383268,0x1384a109c24d44e1,0x25004e4cb0272f44,0x827492c13a1a709d,0xa4a109d24d44e926,0x404e9e88274c4e13,0x82c5814002c0a049,0x1c0a098d850466c2,0x50d2b02846341426,0x25014461c0a22560,0xa30cd051806828d,0x8c9828c3581461a0,0x414762c0a3196051,0x38d3051c66c28e33,0x8228e6361473100a,0x474960a3993451cc,0x88052187028e94d1],#[0x29064114831b0a41,0x4a68a42530520c9a,0x4524c40292c38148,0x494c1493268a4990,0xb0a5988052d2b029,0x3187029664114b31,0x5814e4ac0a6a5605,0xa8193854069c2a0c,0x6502a525015061c0,0x1531940a99930548,0x256054cc682a6334,0x2a831e15418a0aa,0x41a68aa0ca455065,0x8550c9a2a862015,0xaa3341557a20aa25,0xac0aa98d05546b02,0x55d2b02ac3581564,0x63415932c0ac18d0,0xad18d85692b02b2,0xde882b464c15a321,0xe15f4a00af256056,0xfbd1057d2842be34,0x222c40081629280a,0x6200e8b100705880,0x13458806a2c40291,0x2c431d16218a0b10,0x19a8b10ca8588652,0x588c982c434d162,0x632a16361c0b124b,0xc0b1a4b058cc802c,0x906682c832816461,0x361641a10b20cd85,0xb230e05912982c86,0x63c2ca3141657a20,0x1651948b28c7c594,0x8cdc5946562ca32a,0x22ca6201651a08b2,0x53158b298a4594c4,0x4594c6e2ca63316,0xca9371654960b299,0x9a0b330e45958702,0x5986842cc3361661,0x6361663150b30d30,0x8b325305992582cc,0xde882ccc381664a6,0x61671a60b38d0859,0x3b0e059d2982ce63,0x682d03581687a20b,0x691ac0b4a5605a0c,0xe05a8c6c2d49581,0x2d664c16b7a20b53,0x31a0b630e05ad258,0x5b0c842d863616c,0x8c3816c4a68b6253,0x60b699085b5e882d,0xb8c502dcf4416d4a,0x4216e3260b718d85,0xb799605bde882dc9,0x2b02e06581704ac0,0x1737a20b8b0e05c5,0x990c5cc6862e6342,0x42e69371734960b9,0x361c0b9a50c5cd28,0x105cd8862e6c3917],#[0xf001c17861c0ba3d,0x950bc8c785e4cb02,0x5e4c6a2f26201791,0x9351794960bc9934,0xbd19605e9e882f2,0xd2582f634e17b4a0,0x417b6270bda4d45e,0x19305fe4a02f6f4,0x6c3052501804960c,0x824a68c124b0608c,0x53060c66c306c381,0x30a95818461c0c1a,0x9280c330e06192b0,0x620c9a310620188,0x26341893100c4a4b,0x10c498d8624c6a31,0x2525831264d18932,0x381894a68c4a4d46,0xc51900629e88312c,0x66c316c5818a32c0,0x18b4960c5990062c,0x188063066c31894d,0x31864d18c3148c6,0xd7a20c6250863128,0x34638c9831c65818,0x2093418f3268c7a5,0x1f0c8b0e06412583,0x64527c32292c1913,0x94c1934ac0c930e0,0xcaa56065129a326,0x989c32cc381964ac,0x81977a50cb3d1065,0xe18a867066c338c3,0x9833892c19c31b0c,0x9d61c0ce25346712,0x8a86792b033a6341,0x33c92c19e31b0cf1,0x61c0d12560681870,0x694c6834a3581a5,0xec381a631b0d3256,0xc0d419386a12b034,0xacc683552501a861,0x2c1af3270d7a5606,0xd88cd86c64a035e9,0x2983669581b24a68,0x1b761c0da25346cd,0xa5306e12b036e64c,0x3752501b93270dc,0xa32c0dd18d06e8c5,0x6f529837894c1b,0x7c9401be3270df25,0x280df3d106f92843,0x73925839c9341c79,0x94e1ce4a08e72500,0xe7310473987039c,0xe4a03a2c381d1625,0x81db0260edc94075,0xe0d007700203b8c5,0x203ba6401dc1ac0e,0xdd1ac0ee8d007740,0xd607798b03bcf581,0x3be3581df1a00efb,0x62c0f03d6077d8b0,0x794c803c2f581e0],#[0xa6401e519a0f2813,0xc0f300707998b03c,0x9c0383ce9401e632,0x581e731a0f38d007,0xf40cd07a1eb03ce6,0x8b03d06401e81a00,0x1e919a0f4bd607a1,0x99607a4c683d2340,0x3d4f581e962c0f4,0xb31a0f5bd607a8cb,0x7b18b03d66581e,0xe2f581ec62c0f625,0x210f880787c40243,0x7c463a3e23141f10,0x34d1f11a10f88c78,0xf899047c4c403e2,0x52843e264d1f1321,0x1f27a68f8bd107c,0xa0d607cd2803e404,0x683ee6581f431a0f,0xfa32c0fc98d07e0c,0x5607f92983faf581,0x40af581ff4a00ffa,0x1941028c70814080,0x8186b040c958205,0xe63420719a103b16,0xc103996081cc8040,0x2065041031c20862,0x2020a4a6104a5608,0x518d4828c524146,0xc68416f4420a6211,0x20c62c105990082c,0x24d0830c80418634,0x41a02a20d62c106,0xd31a90698a8834c4,0xd483525841a64d20,0x1ac4220d4a6906a4,0x2c1071900839e884,0x83ccb041ec5820e3,0x9402124ac108b160,0x10ab16084d8b0424,0x588442a64e215027,0x2157a210ab13885,0xc0d3085c09842f25,0xb043032821818e10,0x1919410c8c708652,0x1608652b04323342,0x436c4021b62010d3,0x62010ea5608718b0,0x888cb0444640222,0xcf5822362c111bd6,0xf1130c7089808044,0x9866844c32822618,0x4122631a91318a48,0x13b1608992b044c6,0xc524506202284a61,0x2297a2114190c8a0,0x18d08a98b0452634,0x45493422a327115,0xb3101158ca88ad8b,0xc8acc6a45662a22,0x5692c22b32691599,0x26115a5348ad26a4,0x8b0c80458f4422b6],#[0xf5822c62c1161960,0x117a5008bd2b045c,0x869c464f5822f62c,0x423262711919388c,0xa81308ce4a0464f4,0x8047494023962c11,0x3f4a011fbd608f58,0x560909eb0480f582,0x488c582437ac1212,0x4a6122bd60911280,0x9192b048cf58245,0xec58247620123bd6,0xc1253160925eb048,0x3409c49af5824a62,0x5024d7a2126b1389,0x2c31609618b04a12,0xc984c4c5825d7ac1,0x2697a2134313098c,0x3d109a58704d2636,0x84e693426e7a2135,0x47a2139a4d49cd25,0x109d4c504ea33427,0xee33427702113bbd,0xa213b99049dcc404,0x9e4c684f03402787,0x3427c7a213d18d0,0x13e0d009f00804f8,0x4c404fa02a27d326,0x527d49613e99049f,0xf18809f9e884fa93,0x704fc93627e32093,0x8019a13fbd109f98,0xd10a00c825006202,0x512636289015144b,0x49a1453d10a25870,0xa4cc68522634290,0x4f442997a214a190,0x14d0d08a6808453,0x6de8853464129a31,0x4229c61c14d8cd8a,0x4e8c50a75e885383,0xe8853a34229d19a9,0x2a619a15330e0a7d,0xd00a9c65054e64c,0x25506202a8015154,0xf7a4156bd10aa0c8,0x10abd25855e02a2a,0x7e6402bb32015cbd,0x9a16280d0b14c985,0xb1cc9858c3402c61,0x64c2c83261638cd0,0x1660d00b2cc98592,0xc825986202cc01b,0x2e07a216624b0b3,0x52500ba0c805d064,0x985e4f442ea49617,0x1049618824b0bccc,0x130c4d2806249413,0x63ac4c3197a218ab,0x19519ba500cbcc84,0xce187066e92c337,0xcc3833d19419d30e,0x41a08070d0587067,0x805068403434101],#[0x4c3430261a100d0d,0xa38ca0d1c0986880,0xc4069c34c34919a1,0x34f0151a7b0e0d38,0xa8d4987069e92c,0x6a432a35218f1a9,0x461c1a924b0d48c4,0xe0d50c406a831e35,0xb23283580261ac30,0x1c1aca4b0d646546,0xdb18706c002a3606,0x32837518e1b68c70,0x1bb9930dd8c986ea,0x8c986f2f44377496,0xa37d3261bd8ca0de,0xea4b0df4c806fa32,0x986fc32837e61c1b,0x7f4961bf8ca8dfcc,0x4b0e04c98700c383,0x708f4438161c1c0a,0x3261c29930e10650,0xe21e8870c92c386,0xe32a38f18a1c7993,0x1c78d04e3c66a71,0x4125871e64138f31,0x4c3923261c89930e,0xca24b0e500847289,0xc9872e04c3967a21,0x39a0201cd00a8e68,0x24b0e68c82734620,0x273664039b61c1cd,0xc61c1cda4b0e6cc8,0xe0e7525873a64c39,0x3c34239e0211cf30,0xa21cf30e0e792587,0xe992587446203a27,0x32a3af0151d7a4b0,0x1d830e0ebd25875e,0x8c9876264c3b0194,0x43b261c1d924b0ec,0xa80a8ed405076af4,0x5476a3143b50201d,0xb53101da8d04ed46,0xe0ed525876a6413,0x76c32a3b618a1db3,0x3209db1900ed8682,0xedd87076c92c3b6,0xe6403b71a09db8c5,0xa1dc9930ee187076,0xe525877232a3b918,0x4c3bb3261dd30e0e,0xde8d08ef408477a6,0xe8877ac383bd4961,0x3c11a01e00070f01,0x8ca0f0405078201c,0x47840083c23261e0,0x200e9e10070f0802,0x4f086287840413c,0x86c383c231b1e10d,0x941e18130f0c0507,0xf1009878864c3c31,0x34c3c61941e29930,0x1e41930f1c65078e,0x58707903403c8195],#[0x63cc0211e61930f2,0x7bd10f3187079863,0x507a001c3d01a01e,0xd13261e800d0f400,0x74f440247a20083,0x7a20293d100f1e88,0x18e9e88c50f44082,0xf446827a23293d1,0x492c3d13151e8988,0x61e900d0f480507a,0x4c0987a664c3d202,0x4c3d40261ea1930f,0xeb8ca0f5c6987ac6,0xc987b064c3d719a1,0x3da1a61ec8c70f64,0x8108f74c987b434c,0x47ba62a3dd3101ee,0xd4a11eea4b0f74c8,0x80f886807c2f443d,0xcaf443e24961f118,0x209f29880f946547,0xf998707ca92c3e53,0x92c3e63201f300a8,0x1f41930f9d8707cc,0x92587d464c3e9326,0x43ed7a21f530e0fa,0x69880fb46827da31,0x507dc3143ee4961f,0xee1951f70ca4fb86,0x880fb86827dc3363,0x7dc6413ee3149f71,0x19a1f7b0e0fb9258,0x8fc12987de34c3ef,0x6413f03101f800a,0xa1f880a8fc58707e,0xc46827e231d3f118,0x4c3f31a61f930e0f,0xfa24b0fd0c407e83,0xc407ea3323f561c1,0x3f64961fa98c8fd4,0x1904fdcc807ee64c,0x87f464c3f93261fc,0xb61c1fd2508fe925,0x7900005480092c3f,0x6204001952000c,0x962001905000c808,0x4650802c384004,0x31e4033262011931,0x201988100c654806,0xcc9880ac38403496,0xc40b61c203a4b101,0x6193102c65081604,0x7081892c40c19520,0xe1a120719310358,0xd1103987081c92c4,0x83264c412194208b,0x49620c9881064684,0x5070054838f44419,0xc64c41d61c20e190,0xc20fa4b107cc9883,0x9068484864c42361,0x1c4267a221230e10,0x148d3109865084c3,0xe88852c384291a12],#[0x43131a21898810c5,0xa4b10c4c84862635,0x886892c43449aa18,0xe00e21f3d110e5e8,0xd110069887e63443,0x8401e44200922118,0x102210d051086288,0x10925888462a4423,0x424441a6221b0e1,0x22218a9110c40888,0x5e88888c38444496,0x444c31422518a112,0xb193113cc6889a33,0x508c494045831a22,0x6a01a23519311946,0xd311a86808d404c4,0x8d634c46b1a02358,0x1a62360d011b1298,0x11b86808da94c46c,0x233547118a238a53,0xa3898811c46828e,0xcc6548e631447332,0x2c4733102398cd51,0x3e99311f0c988f69,0xc9890492c47f4a62,0x4851a1242a53120c,0x8ca1250680924f44,0x893464c49632624a,0x161c24d0d0526862,0x3128c65094464c4a,0x5ac384ad1a125699,0xe25b0d012d5e889,0x2d806896c0284b60,0x124b700425b9931,0xa5b80792dc03a96e,0xc62896e0414b7014,0x4b71a0a5b8ca52d,0xc00a12e125896e62,0x9897004c4b801a25,0xb902625c80d12e4c,0x9312e809897464c4,0x97a3284bd1a625e1,0x19a25f19312f4668,0x130069897e64c4be,0x40424c23262600d3,0x126124b1308c4098,0x1868098af444c24a,0x444c649626318813,0x649881324654992f,0x87099292c4c9320a,0x4ca4962651901329,0x9931330c98996c38,0x99c92c4ce326266,0x118a268bd1133987,0xb1344c409a23414d,0xa43284d218a26924,0x9b2690ca93486529,0x348c409a43414d21,0x92c4d2320a6918a5,0x2698cd134d8709a4,0x66c9a894c4d31a6,0x84d4320a6a188135,0xa8c753546289aac3,0x709aa6364d51a0a6],#[0xd81a626b8d313598,0xe13612589b06204,0x9b26204d919926cb,0x32626d24b1364c64,0x1370c829b66404db,0xa31c4dd00826e993,0x626f0d313746689b,0x7d2849be92c4df32,0x2c4e061f26fb0e13,0x720ca939063c9c89,0xc829c86404e43102,0x4e561c27224b1390,0x9931398c989ca328,0x9ce32a4e718f273,0x961c273a4b139cc4,0xe13ad2589d664c4e,0xe064c4ef61f275b0,0x1c27824b13c06549,0x3c86849e464c4f16,0xf444f261c27924b1,0x27e99313d86509ea,0x52589fa6204fd1a1,0x8500320a803d113f,0x19931408c98a02c3,0x98a0ec3850349628,0x861c2840d09420c,0x8d9430684a18f445,0xa2af4450c61c2861,0x31aa8a98d1454c40,0x5455258a2a642515,0xc4851649f28aa4d,0x228e3d11461258a3,0x98c68a483345237a,0x4052d31a29599314,0x9da4b14ecc98a749,0xc98a8c6415457a22,0x556320aa98d01548,0x1015c0c98ab0640,0x8ae43285721a02b8,0x94962bb19315d0c9,0x31608650b0264c57,0x3864059b3262ca99,0x9a2d600d16b0c80b,0x6d8668b6894c5b01,0x94c5bc6262dbb131,0x2e180a170d898b78,0xcc50b8ac4c5c44a6,0xc5ca01a2e50cd171,0x60d3172c650b96c4,0x98ba0c4c5cf6262e,0xd56262ea0d317512,0x531754698baa3285,0xbb8c4c5d64a62eb2,0x1a62f18131789298,0x17b0c98bd6c4c5e8,0xc01c5fe0082ff313,0x63020cd1810c98bf,0x39298c0c94c6051a,0x286164a630998d18,0xd9931865298c2c6,0xe90c4094c61f31a3,0x62c4a63118101889,0x81018c1280c5a340,0x8c7294c6384a631a],#[0x60083233131904c9,0x75918038c8c01264,0x8e31d6473263230c,0x143240d01920652c,0x924652c926346483,0x31d64a4a63248cd5,0x32a98d1948c98c94,0x5898cae634657626,0xc65b32632db13196,0xe98d1975298cb8c4,0x98cc2c4c65e62632,0x6462633125319892,0xe1991284cc80426,0xccc3406657a23323,0x4a03378d019b9298,0x1a75898d00340671,0x20286a061c34f0c7,0xc3508cd5a84628d4,0xa8680d523286a561,0x346c61a03558d01a,0x718d01b51878d960,0x680dce3406e501a3,0x72900e3900071c5c,0x1881cc8680e62340,0xe6ac38732496399,0x418a3aa0d01cf868,0x81d65258ea862075,0xd801c7684963ac98,0x1abb90021dc8680e,0xdc866aee43147720,0x1e7740043ba24b1,0x3ba1881dd0628ee8,0xc680efa34077c496,0x7834963bf9881df,0x2a4b1e1406cf0a34,0x38f2a03479361c3c,0x9b1a03cb8d01e580,0x4b1e6c06af360087,0xf4801c7a31a03d12,0x4963d680d9eb4680,0x1edc680f6cc387ad,0xa0287ba00e3dd0d0,0x3e08d01f00080f7,0x40680f8e3407c61a,0x347d719a3eb8d01f,0xf41881fa0680fce6,0x66afecc387e84963,0x81e1a04048d01fdc,0xd0208068103c01c,0x104c92c822310411,0x81a041900720c468,0xd21e40810f003487,0x4a64087f32043e00,0x144548d022986811,0x2bc0811580288aa0,0x3408b41a04598d02,0x4600d022f868116e,0xcc411a66348c51a0,0x58e161c469a4b234,0x60d023cc6811c433,0x4122234090f01a48,0x15499488a4b2444c,0xa25100692403409,0x2d634095901a4a28],#[0x8cce19025e5281,0x267803b33c31c99d,0x28a3801a50a990]],#[#[0xac01f3800cc80006,0x87180c72010e0016,0xc1543825d3046940,0x4883106060080b13,0x3d050739a0db3019,0x90858c0ff301f230,0x4221241023450444,0x14820284304e4909,0x102ba3855870a80c,0xf6505d070b418164,0x863510c488185102,0x490d2881a30833c2,0xdd0c1b808364306a,0x61c5143861070030,0x62439a4873400e50,0x408407e4b0efb41d,0x408c1810d2c20c38,0x7db12b1225018490,0x14896287284f4689,0x102ad2c54e30a70b,0xdf145aa50b01515c,0x85e428ba0a172082,0x220c79317ec22f71,0xd04519d0e3351466,0x51ae303503068c50,0xe1a3932471250dd1,0x3c91c78048ea571c,0x5c7cc58f7491e81a,0x306104c5204163f1,0x90ec92169c424248,0x9d22d1044d348884,0x46824861c8fe3918,0x4495149241923842,0x71894231270524d0,0x97a492d87256924a,0x3934c52660e4c618,0xd442731e4df1c9b0,0x283085030c9f2513,0x651d0ca26514289,0x2d10a561148c8290,0xca70614dc12988c5,0x66152c82a3885440,0x5c452b31655f1caa,0x32c41057e28aec41,0xd0459514b2611640,0x5a910b404967042c,0xcb74496d842d692,0x9a4972442e3065c3,0x979c22ec9c5d60cb,0x882f9865ea24bd20,0x1845ff10bfc097d,0x460c14c121981443,0x10c323984c63088,0xc522189c23120662,0x218e443198c62d18,0x2823220c6410cc7a,0x3290664c18c98019,0x665b0ccb2119544,0x651ccc419984132f,0x8ce8119c04336086,0xc099ec333c066760,0xa1c33420667f14cf,0x43468268b08d1409,0xb8069310d2409a38],#[0x69c08d3021a5c134,0xcd4e09a88534f08,0x6001ab82355866a8,0x1adc1359886b00cd,0x135d826b80cd700,0x660a6ca08d7a69af,0xc6e210db441b4493,0x214ddc21bb023730,0xdfc09be8437b866f,0x9c2c4385026ff2c,0x4813888271004e1e,0x38e9071718e2621c,0x673018e5431c945,0x3e00e7a09ce4439b,0x4e7c21cf8039f007,0x629d3853a38e7421,0xd8883ae0c75810ea,0x73ba8a76e1ced421,0x70878914f0241de8,0x7a018f2e49e4853c,0x48f6e89eb0b3d30c,0xd4b1f80a3ed0c7c8,0xa05c84071280038f,0x4a4178c8242d03e2,0x2a0e8463907e3a0d,0x88690d0c04a16c54,0x80d12a1a220d4363,0x15c222ac344da089,0x2a2f0d45c868b21d,0x74346d068ce31192,0x473868e40d1c0223,0xa8f1151d82a3a82,0x61d204223ec747b,0xd2463a46894869a9,0x8324d474969092a0,0x53cd4a48c9421d27,0xd4b28a9620d2b832,0x20e97d1d2ee325a8,0x9933531c2a62c34c,0x93520a69054d008,0x841a6f844d6249aa,0xa76894ea8a9c5413,0xc7502949f8353c6a,0x130aa1c2942c3283,0xaa3a35468328ac95,0xa054a44293065238,0x5041a9d4d52db4a5,0x52a5c254a06a853d,0xc0355392aa311532,0x55c88ab60d5661aa,0x8aac61d5861aaf46,0xdb215ac2ab484566,0x55da82b9c657188a,0xc3ac28c58110afd1,0xc88b59004b1d0d62,0x55a00cb3c1165a7a,0x318b4f5d69622d18,0xb75116e612dc815b,0x1d71032dfc95bc8c,0x402ae6475ca88b8e,0xaec055d608ba51d7,0x4a5e10ebbc1976a3,0xf00ebda197a63af2,0xcbf8197e042f9c95],#[0xc158102301045ff0,0x8363304c860884c0,0x3b0ac36130ac2115,0xf8561d86c351985c,0x62b08c4545886130,0x8ec62158be1b1685,0x72018e0131b82633,0x18ea331cc263902c,0x6131ec063d80c7b0,0x244464706c7d458f,0x465304ca50592a83,0x90acaf0d9581b2a0,0xccb099748b2dc365,0x119a823340466686,0xcc2b384566e0acd8,0xb3c4567688ceb099,0x876808acfd119ec3,0x8c8ed1415a1a3b41,0xad2d11a4e3348076,0xda78a34d866988,0xab61355856a986d5,0x2358026af04d5d05,0xb416b40ad6609ac4,0x6bb06d730dadc2b5,0x82d8005afa1b5e44,0x890db0a2360836c0,0xdb2c0b64846c60cd,0xa7b68446cf06d971,0x6f456dc88db415b4,0x46e48cdc415b8413,0x50ade70dba6a373c,0xdfa0dbe8337bc56f,0x11c082380436fe88,0x261b83c470606e08,0x388c870e0ee1619c,0x4771d84e3129c563,0x28a0e4825c88238f,0x2e6d11cce3398467,0x551cfe339e857389,0xd441ba80274c8ee8,0x23aa8375404ea50d,0xcc075980eb109d5a,0x75d8ceb80dd662ba,0x86ec911d8a23b044,0xdb0dda83bb404766,0x5dd01bb84776f06e,0xea3bd427780aeeb1,0xc34578602f0b05de,0x78e0af1811e2433,0x30ef230de4213c84,0xf371de6233cb4479,0x9e8e1bd10379f0c,0xa213d4017a608f4a,0xbd7047ab8af5311e,0x17b200f610dec00,0xb486f6805eca1bd9,0x2f6d09ed80bdb007,0x205ee20bdc017b78,0xef01bdd827b986f7,0x13e1047bf8af7b11,0x4847c786f8a15f10,0x7d184f9d19f2c3be,0x8faf15f5623e946,0xb909f7203ee017da],#[0x5f7e23ef427dd84f,0xa1bf1017e200fc30,0xf3827e586fc80df8,0x47eb84fd215fa013,0x4fdd0dfba03f64,0xfe71dfcc0bf8847f,0x5fe43bfc027f704,0xf80bff007fd04ff9,0x4028080092ffd11f,0x78078b00c0e0141,0x108b01d120361405,0x702c060541409848,0x306062140c018168,0x6a040d0181a0103,0x240e8181b870350a,0x1818220503f16076,0x824870480608e0c1,0x104f0e09a141301,0x56120a4241480829,0xa0c424178482d090,0xc041b88836050661,0x1f8383c8b0760e0e,0x2843050830e10214,0x78b08c0e11414220,0x970a1281c250084,0x613604268184c83,0x3a14270184e0109b,0x4280084f8309f021,0x2850010a0021400,0x52830a20e1440428,0x30a70614c0c29808,0xb0e1540c2a418540,0x1601c2c00857050a,0x42d8085a830b30a,0xd8085b010b60216c,0x85b010b60216c042,0x810b70216c0c2d80,0xb70216e042dc085b,0x6174142e0285b830,0xc142f4185e810bc0,0x3082861010c00a17,0x1862830c40618804,0x6030cb0618e24318,0xce0219a0c334086,0xa19e1433c086703,0xaa043501869830d1,0x4354086a810d5021,0x4086a810d5021aa0,0x6b010d5061aa0435,0x50d6021ac0435808,0x8021b004360086b0,0x1b004360086c010d,0x14370186c870d806,0x881870050df061ba,0x872850e4061c60c3,0x70ea121ce1c39c0,0xf7021e81c3c43877,0x61f4143e4187b850,0xa043f4087e810fc0,0x4101880090fd0e1f,0x4887031071e20a14,0xd09116122261c43c,0x1270e2442c478488,0xe2600c4b4389507],#[0x6e0c4d0389a01131,0xc4e8289c83138062,0x8089f0113d062780,0x9f8513e0627c044f,0x7145122861450428,0x10a29c1c53028a48,0x2a81455008a98315,0xc57018ac091560a,0x8838af8715e062ba,0x8b5871690a2ca245,0x871770a2e2345b83,0x81162fc1c5f028bc,0xa3162462038c3051,0xc1464848c88318f0,0x68828cd8f1980e32,0x68d4031a60a34814,0x9831b10a35e146a4,0x1b81a36c146d028d,0x1e3882470828df09,0xae1474c48e7891c8,0xc78028ee871d9123,0x428f4031e50e3c41,0xf8051ed0e3d6147a,0x91f60a3e61c7c818,0x2163fe1c7f038fc0,0x4165482429038520,0x34884290e0b2151e,0xc839170922916446,0x9218b23f1246a548,0xb24e2a494249202,0x670a4c42c974592c,0xe4ea1c9b09934872,0x2149ece93d812780,0xa3c49470328b0e51,0x4952892a0165266c,0x9872b10a55a24aa4,0x2bc125721cad8395,0xa5888cb0c196007,0xb614b64296b852d5,0xcb901971832dd1a5,0xc2978852ec165ca3,0x80852f8265ea1cbc,0x730c3660c34c0c39,0xa126463cc70798c8,0x6745ccc0a9970532,0x1cd3039a38b3450a,0xa819b1113524269e,0x9bb0336c2a6d60cd,0xf3840a70024ddc9,0x940e71e2ce3429c3,0x27421ce7c29cb913,0x624eb469d40b3a41,0xf1049e0093b72676,0x29e80d3cc1279024,0x73db167b01cf58,0x3ed0a7ce34f8c49f,0xa7ea1cfc449f785,0x61500429fd0f3f8,0x502c6a04074050e8,0xc2a0c85415128222,0x15874280e83a5d06,0x74350a8641d0b84a,0x90687a650e83a1b8,0x8ac0d12cba250344],#[0x751681a2c0545706,0xb0ca3505469068b6,0xa3e0547a0a8f0151,0x548222900151f82,0x950a926152307a45,0x69360d2642a4b854,0x21d27c2a4e8549c0,0x29c2a52854a40694,0x1a55854aa069520d,0x9054af0e95c0d2b4,0x4b70696c0d2d02a5,0x69760d2e81a5c05,0x7c052f80a5e834bc,0x53081a60054be0a9,0x42a65074c70e9862,0x6a874d11299e1533,0x74df169b81d3604a,0x1069d43d39c3a720,0x9fa1d3e44a790f4f,0x1d4204a820950012,0x502a890550f0ea18,0xa8d0d5180aa2c154,0x75230ea42154801,0x3206a58354a43a93,0xea721d4d83a99875,0xc2550c3a9f8953c0,0x5383aa68354a0ea8,0x2aab055540aaa21d,0xf8755c0eab415560,0x56416ac60d5881aa,0xaada155a83ab483,0xe61d5c81ab88356f,0x55f03abc095760aa,0xc1ac30b58116afe1,0xc80358d0eb180d62,0x359b0ab22556440a,0x6b3c156780ace8,0xb480d6882ad0835a,0x2d6d05ad4975a512,0x1c2ae1895be16b72,0xae8055cc12b921d7,0x855da3ebae1d7485,0xee16bda0d7ac2af4,0x2bea357d01af9835,0x4158002aff835fb1,0x8383b060560422c0,0x6b110761632c222d,0x9876310ac5635894,0x6490ac7e558d89b1,0xeca42593c3b2589,0xe20d9a48b2ca1656,0xd9f08b3d8367226c,0xc2b448d6870ad081,0x4c116950ed2225a3,0x56a512d441da802b,0x42ad6025aac5b548,0xd9015b0c5b5f0b6b,0x25b4c2b670b6ca12,0x804b6e876d912daa,0xb75856e90adc82db,0x8d6f10ade00dbb43,0xfd0edf615be42b79,0x2e101dc0c5b80076,0xa15c2cab858170b0],#[0xc6c2b8c857170ae2,0x3b91877200ee3a1d,0xb837350ae5265c98,0x74406e860dce0bb9,0xaea60dd18dba283,0xc605d842bab17754,0xdd942bb18576302e,0x1bb5057680aece0,0xb78576e06eda0ddb,0x377506ee615dc42b,0x906ef00dddc1bbb0,0xefe15df42bbd0777,0x15e182bc2057810e,0x443bc60b78a0af10,0xbcd057970ef281de,0x857a10af3e15e703,0xaa0ef4e1de942bd1,0xaf621debc2bd6857,0x615ee03bdb057b40,0xefc2bde857bd02f7,0x3be2857c30af8215,0x8077ce0af9425f1c,0x7da06fac25f4c3be,0x2fbc1df741bed85,0xc405f880bf0837e1,0x5fa82bf3097e212f,0x2bf8017ee0afd81,0xfb877f40efe415fc,0x17fe0aff815fe82b,0x20f004060002c000,0x161601c4c028580,0x1e0503c090580d17,0x803c0f0581a1302e,0xc13898250b046160,0x8b8301705a1e0ac2,0x411707c1e0e84c1a,0x309a261205c23058,0x8161682c2a8b8511,0x1842c300385e0b0b,0x4c3301866030c61e,0x70386c0b0d416198,0x875070e41e1bc3c3,0x70f41e1e02c3b05,0x20e1f83c3f0187d,0x62143c42038820b1,0x2c45058880b1100,0x48058900311c1623,0x18940b128062482c,0x9031300e2582c4b0,0x1340e2641c4c8189,0x162741c4e0389b07,0x842c50038a00313c,0xc53058a40b1460e2,0x98ab07152162a01,0xb30b1640e2c02c56,0xb16c162d80c5a838,0xe0e2f42c5d078b80,0x30c2c61038c00b17,0x3c63858c60718a0e,0x9878d00f19826324,0x8dc071b21e3583c6,0x131c61e3803c6e87,0xda163ac2c75038e6,0x63cc0c78078ef071],#[0xc1c79818f3031e60,0x7b838f7031e81e3c,0x18fb031f2163e01c,0xd031fa063ec2c7d8,0x1fe0e3f81c7e838f,0xe4001c800190003,0xc0c810390203202,0xc83839040f2060e4,0x390a032120e4201,0xf0b21c0e42c3c85,0x722c0e44c3c88859,0x2064640c8c039170,0x46c0c8d039190723,0x1c8d8391b0323606,0xf8391d0b23a06470,0x922032420e4801c8,0x324c1648c3c9103,0x5a064a83c9405928,0x64bc0c970392d072,0xc99059310725e1,0x9b07935072680e4d,0x393c03274164e41c,0xe0b27c064f41c9e0,0x2800e5000ca00193,0xe5081ca10194107,0x180ca28394407286,0xca4059460b28c065,0x794c0b294165280,0x54232a60e5442ca7,0x32c62e57c4cae079,0x4165bc3cb6079681,0x5e00cbb059740b2e,0xcbd819780f2f006,0xe8597c072f60e5ec,0x9850b302265fc2cb,0x17314166241cc385,0x2a0e6483cc88398c,0x6670fccc879960f3,0x2cd7839ad0b3561,0xdb059b5073641e6c,0x79bd0b3741e6e02c,0x607388167082cdf8,0x3961e7242ce3859c,0x167402ce7059ce03,0x5c1cea859d4073a4,0xced839d90b3b00e7,0x39e1073ba267701,0xe3033c60678c0cf1,0x73cc0e7902cf1839,0x20e7a40cf4039e70,0x7b40cf6039ea0b3d,0xcf7859ed0b3da06,0x8819f1033e2067c4,0x9f1033e2067c40cf,0xb3e20e7c40cf881,0xec267d41cfa039f2,0xe7f01cfd839fa073,0x82d00839fe0f3fa0,0x303a05074080e80,0x3a0a034140681c3d,0xb034160682c0d050,0x4180682c1d0581a0,0xe8301d0601a0c03,0x440d0803a0e0b41a],#[0xd0881a1103422068,0x81a12074220e8440,0x140f4280684c1d09,0xb434168602d0b83a,0xe0687c0d0f03a1c0,0x87c3d0f81a1f0343,0x1d1101a220344406,0x303a250744616888,0xa280b44e0e89c0d1,0x3458068ac1d1503,0x5a068b01d1601a2c,0x68b81d1683a2d034,0x42d1985a310b45e1,0x1d81a390b46e168d,0x1a3b0b476068ec0d,0xd0347a068f40d1e8,0x47a068f40d1e81a3,0x68f40d1e81a3d03,0xf40d1e81a3d0347a,0xd1e81a3d0347a068,0x81a3d0347a068f40,0x3d0347a068f40d1e,0x347a068f40d1e81a,0xa068f40d1e81a3d0,0x8f40d1e81a3d0347,0xd1e81a3d0347a06,0xe83a3d0347a068f4,0xa3f0347c0e8f80d1,0x347e068fc0d1f81,0x80168fc1d1f81a3f,0x690c0d2181a42074,0x1d2183a43034860,0x2383a460748a0e91,0x1a4803490069200d,0xa134920e9201d240,0x4a00e93c1d2703a4,0x69480d2901a5107,0x4c1d2981a52074a4,0xd2b03a55074a80e9,0x85a5a074b20e95c2,0x5d034ba069740d2d,0x34ba069740d2e81a,0xa069740d2e81a5d0,0x9740d2e81a5d034b,0x3d2e81a5d034ba06,0x83a61034c00e974,0xa65034c6169881d3,0xb4ce069981d3283,0xd6069ac0d3485a67,0xe9b40d3603a6b074,0x1d3783a6e074da0,0x3901a72034e20e9c,0x1a75074e80e9c82d,0x6174ec069d80d3b0,0x500169ec5d3d81a7,0xea102d4183a8207,0x281d4405a870750c,0xd4609a8c035160ea,0x5a91075200ea400,0x990b52a26a501d49,0xb53a16a6c2d4d81a,0xa0ea8c2d5085a9f0,0xa9c1d5381aa60754,0x1d5583aaa0755016],#[0x785aae0755a0eab0,0xab30356606ac42d5,0x756c0ead80d5987,0x720eae40d5c03ab7,0x6af43d5e03aba0b5,0x83d6187ac2075801,0x6483ac90359206b1,0x1ad10b5943eb280d,0x4075a806b4c1d698,0x5ac06b580d6a83ad,0x6b602d6b83ad607,0x700d6e01ada0b5b4,0xd6f01add075b80eb,0x1ae20b5c016b782,0xe4075c806b900d72,0x75cc16b980d7283a,0x816bac1d7485ae80,0xbb81d7701aee035d,0xd7801af0035de0e,0x985af2075e016bc0,0xaf5075ea06bd40d7,0x75ee06bd81d7b01,0xf006be00d7c01af7,0x6be40d7c81af8075,0x85d7c83af9035f20,0x8083b00075fe0ebe,0x3b04036060ec081d,0x60360c06c141d820,0x60c06c180d8301b0,0xec240d8403b060b,0x2c0d8581b0a07612,0xd8601b0c036160ec,0x1b0c0361806c300,0xe0761a0ec301d86,0xb6200ec3c1d8781b,0xa0ec501d8983b110,0xc601d8b83b160762,0xd8c81b190363206,0xd03b190763206c64,0xb1d036380ec6c1d8,0xb63a06c740d8e81,0x4206c7c2d8f81b1d,0xec981d9301b21176,0xc1d9485b280764e0,0x9681b2c0765806ca,0x1b2d0b65a06cb40d,0x20f66016cbc1d978,0x6740ece02d9a87b3,0x16cf80d9e05b3b07,0xc2da103b400b67c,0xda381b470368a16d,0x81b470368e06d1c0,0x480768e0ed1c0da3,0x769606d281da483b,0xc06d341da603b4b0,0xd381da701b4e0369,0x1da881b500769e0e,0x901b52036a406d44,0xb53036a606d481da,0x36a606d4c0da981,0xa606d4c0da981b53,0x6d4c0da981b53036,0xc0da981b53036a60,0xa981b53036a606d4],#[0x1b53036a606d4c0d,0x3036a606d4c0da98,0x6a606d4c0da981b5,0xed582daa05b5307,0x701dad83b590b6b0,0xdaf05b5d076ba06d,0x5b620b6c20ed801,0x680b6ce0ed981db2,0x76d80edac1db503b,0xedbc1db703b6d0,0xdcc1db903b71076e,0x1dbb03b75076e80e,0xd03b79076f00eddc,0xb7d076f80edec1db,0x76fe0edfc0dbf03,0x606e081dc083b80,0xee100dc201b83077,0xdc305b85077080,0xc501b89077100ee2,0x5b8d037180ee282d,0x372006e3c1dc68,0x72406e441dc803b9,0x1ee541dca03b920b,0x740dcd07b990772c,0xdcf03b9d0773a06e,0x5ba2037420ee7c2,0xa70374c0ee902dd1,0x375006e9c1dd381b,0x6ea00dd401ba80,0xea00dd401ba80375,0x1dd409ba80375006,0x703bae0375a0eeb0,0xbaf0775e06ebc0dd,0x376206ec40dd803,0x620eec40dd881bb1,0xeecc1dd981bb2077,0x41dda81bb5037680,0xdb01bb60376c06ed,0x1bb60776c06ed80d,0x70376e06edc0ddb8,0x77206ee01ddb83bb,0xeee41ddc81bb903,0xf40dde03bbb07774,0xdde81bbd0377a06e,0x3bbd0777a06ef40,0xbf0377e06efc0ddf,0x378006efc1ddf81b,0x206f001de001bc00,0xf080de083bc10378,0x1de383bc7037842e,0x583bca077920ef20,0xbcc0379806f300de,0x37980ef300de601,0xa00ef382de683bcd,0x6f4c1de903bd1077,0x43deb07bd6037a81,0xef85bde077b816f6,0x1be1037c206f840d,0x1037c206f840df08,0x7c60ef881df083be,0x6f940df281be407,0x940df281be5037ca,0xdf281be5037ca06f,0x83be5037ca06f940],#[0xe8037ce0ef981df2,0x37d006fa00df401b,0x6fa00df401be80,0xfac2df485be8077d,0xdf881bef0b7da16,0x981bf10b7e206fc4,0xbf50b7e616fcc0df,0xb7f816fe82dfb87,0x60700c0e0007bfe,0x700c0e0181c03038,0xc0e0181c03038060,0x183c03038060700,0x1c060380a0f0101e,0x60380c070180e030,0x80c070180e0301c0,0xf0181e0301c0603,0x2c1e0485c080780e,0xe0681c0c07818070,0x81c0d0381a070340,0xd0381a070340e06,0x381a070340e0681c,0xa070340e0681c0d0,0x340e0681c0d0381,0xe0681c0d0381a07,0x681c0d0381a07034,0xc0d0381a070340e0,0xf81e170342e0681,0x2e0f0581e0a05c11,0xf0641e0c81c18078,0x1e0e01c1b078340,0xf81c1e0783a0f07,0x1c1f0383e0707c0e,0xf0383e0707c0e0f8,0x83e0f07c0e0f81c1,0x70800e1001c2003,0x800e1001c2003840,0xe1001c2003840070,0x1c2003840070800,0x2003840070800e10,0x3840070800e1001c,0x70800e1001c200,0x800e1001c200384,0xe1001c200384007,0x1c200384007080,0xc2003840070800e1,0x3840070800e1001,0x40070800e1001c20,0x70800e1001c20038,0xe1001c20038400,0x1001c20038400708,0x1c2003840070800e,0x3840070800e100,0x840070800e1001c2,0x70800e1001c2003,0x800e1001c2003840,0xe1001c2003840070,0x1c2003840070800,0x2003840070800e10,0x3840070800e1001c,0x70800e1001c200,0x800e1001c200384,0xe1001c200384007,0x103c21078400f080,0xc23038460708c0e1],#[0x384a070901e1183,0x4a070940e1281c25,0x70940e1281c25038,0x40e1281c250384a0,0x1281c250384a0709,0x1c250384a070940e,0x50384a070940e128,0x84a070940e1281c2,0x70941e1281c2503,0x9c0e1381c260784c,0xe1401c280384e0f0,0x1c2803850070a00,0x3850070a00e14]],#[#[0x2fb0008bdc0000ff,0x62fe0018bf4004,0xd800a02a0020bfe,0x28ca800e04c0030,0x2a8038d0200c3368,0x1492c00498d80106,0x4018940005a4d40,0x6a53601894c006a5,0x8007a56c01c95a80,0x2c4d008b104020c3,0xc026c5a009316602,0xc96802af5a00a316,0xb810002d55c80a,0x93500c24b202e334,0x3494d80ca504032,0x13803894f00da538,0xebd3803cc5800eb,0x5900fc94203cf588,0x4402a01080780412,0x7804804e01181300,0x18d3204432a8108c,0x9012988204834e81,0xe64101398d404c62,0x405292c014196604,0xa53605494101524d,0x16a56405894e015,0x2508173d3805cc4e,0x6202a018007805f,0xc7806604e0190130,0x1b0d0806a32a01a0,0x2001c0d3806e34c0,0x7663401d18a40726,0xc07a64101e18d40,0x24b007e65901f19,0x2021250408293502,0xa94d022250c08694,0x808e959023253808,0x3160092c4e024310,0x263d34096f44025,0x2500273d3c09af4e,0xa203602800a809f,0x1680a60580290130,0x288cda0a032a02a0,0x5a8298d620a43408,0xac63602a98aa0a83,0xb00b065a02b99600,0xda4d40b493402ca4,0x102ea5000b893602,0xc94d82ea5300bc94,0xc096502fa56a0b,0x31340c4c41030b0e,0x3231680c6c59831,0xf640333d680cac65,0xcf26483349680ce,0x700d35650345572,0x360c700d60400350,0x5c03725300da64c0,0xe204003800a00df5,0x300e66400390ca00,0xb25000ea65a03a19,0xc03c31300ee95a03,0x202a83580780f355,0x80f631e03d00d20e,0x18a40fa62003e0ca],#[0x3719040fe63503f,0x92c040993c10064e,0xf0941041a4d4104,0x53c10a94e0422534,0x44494010ec4e0432,0x4c04480a80d801c0,0x1232a8360c700f60,0xa011555c83d8d021,0xe013011603603900,0x8458cda0e432803,0x864c04619020f834,0x11c940046996a11,0x30e011e95a847253,0x495570122c59048,0x94e83e8cd00fa040,0xfc04c04a4940126,0x53012a94083f0d00,0x4bd57012c95a84aa,0x3683a0ca80e602a0,0x3292c04618a81303,0x413693704d24d81,0xf253813a94d04e25,0x905030e013e94f04,0x6c4f0513104142c3,0x14b2500523d3814,0xd020da32803f813,0x4aa4d014c342837,0xc42054256814e94c,0x156f440553168152,0xa815b55c0563d34,0x3a8ca810004003a8,0x2c04698aa1003348,0x5e941057a4d415c9,0x6816295a05825361,0x9d572164f5a05931,0x48408d0010204c05,0x94c054250012c93,0x2104334041010215,0x253a13294004ca4d,0x3b00d0169250057,0x34283c0d0010604c,0x13894c04718d016a,0x16016cc4c057a56a,0x5cbd34170c5a05bb,0x40042013017555c0,0x3a94c04ea5021083,0x216ec4c05bb1021,0x9a4b210a33404281,0x5524d413c93404,0x6c4c855250613c94,0xee03485dbd3017,0xd020ee334043013,0x4fa50011e634843,0xc40058256213e94c,0x10e04085c3130170,0xd30176c4c8522500,0x3c80d80de02a05e3,0x368378ca811004c0,0x1462a8440d020f23,0xd412892c04918d81,0x6a50414a94004ba4,0x8856a53614a94c05,0x4c4d05d3104168c3,0x417c62005e80a217],#[0x990818064105f98a,0x61a508184643060,0x34062bd34188f44,0x18c95885f0ca017c,0xd6418ef448633160,0x64a50017e0400643,0x41065a53819494c0,0x9d250066bd60198c,0xd0180040067c9641,0x525001949348600c,0x48683d601a0c5886,0x29408608ca018203,0x21a2c4006925601a,0x1001a6f58869316,0x65a4d2184334061,0xf6406a3192196940,0x18603406ac9921a8,0x1601acc40068a500,0x6324b01b034e06bb,0x42068250619a9350,0xb294f06a250c1a49,0x101b4c4e86bb1081,0xec9401b8f4f06dbd,0xc8620cd018804006,0xc94106724d418e92,0x21b6f5806db16219,0x24b218a334062810,0x867a50419e935064,0xc5a06aa5341a694c,0x1bf55c86f3d681bc,0xd001c204c0700040,0x7200701c63580710,0x5807318d01ca04c0,0xca01e87080481ce6,0x741d2314074010a1,0x60cd41d63290750c,0x770d341da34307,0x263507818a41de62,0x81e664d079190c1e,0x3d141eaf4407a310,0x7c01381ee04007b,0x25007d31381f2c40,0x1d234007481001f7,0x8d21d434c0750132,0x7e80da1f864007e1,0x4c8710c701d604c0,0xfc64007e18a21d83,0xe020093607f99601,0x701301c601c080b0,0x48770d321c631c07,0xe04087f99001fe63,0x81cc0288778d001d,0x8d301e004c08100d,0x822530206940878,0x9588822500208934,0x20cc40083250020a,0xca01e604c07380a2,0x82a5321e634c8738,0x4008325021f23400,0x12042084004020ec,0x821634008501302,0x7250821a3580860d,0xc0883d1021ec5808,0x604c089010822201],#[0x822a63408a0cd022,0x316022e65808b190,0x8d0048232f4408c,0x4208e00d823601e,0x23e31d08f0c5023a,0xcd42423290900ca0,0x920d0c2463370910,0x29093188024a34d0,0x5263609418d424e6,0x3425664309518dc2,0x7253025a93609619,0x3098310825ec3809,0x6f450993d10262c4,0x826a04009a00d826,0x18d826e32809b013,0x9d30e027295809c,0xc4e09e3104276c40,0x21001009f494027a,0xd6023404c09f8078,0xa125082826420a00,0x1c0a23d10286c580,0x3604c0a280a82220,0x28e6340a30cd02,0x519602926420a419,0xd0a6250829692c0a,0xec580a7256429a94,0x82120120a83d1029,0x13823804c089007,0xa90c742a231409a,0x3350aa0ca42a6328,0x2ac3590a08d042aa,0x8d02b06290ab9880,0xa619042b46350ac9,0x4e0ae24d02b66590,0xbec4e0af25602ba9,0x782140120b049402,0x10c502c204208980,0x90b20ca02c631d0b,0xe3370b30cd42ca32,0x2d234d0b40d0c2c,0x18d42d66290b5188,0xb718dc2da6360b6,0x9360b819342de643,0x2e6c380b925302e2,0xd142eaf440ba310c,0xbb813826a0400bb3,0x580bc98d82f03280,0xf8c410bdb0e02f49,0xd823c0400bec9402,0xf18d82c43400a88c,0xc0c030e02fe94c0b,0x634c0a90d0823e04,0x83046400c098d02c,0xb1603089420c1990,0x8a007830cf440c2,0x31e09b8108240040,0x2c83400a98cd828c,0x8a830e6200bc0d08,0xc518d431262b0c41,0x410c618dc3166360,0x1e64d0c7190831a6,0xd432292d0c824b03,0xa250c3269370c924,0x10cb30e032a94d0c],#[0x2c430cc310832ec4,0x824204c0cd3d1033,0x98a02ca34c0aa0d0,0xce19083366400c0,0x9420cf24d833a658,0x342c580d030e033e,0x70346f440d13164,0xd20d0824404c0858,0x340c118a02cc34c0,0x4c9420d299603366,0x70350f440d3b1603,0xa8d0024605808600,0x80b38d6028234c0a,0x26640ce18d030662,0x30894c0d5250035,0x813021a01c0d5b19,0xab0d0828031c092,0x6400ce98d02d234c,0x3589420d4990834a,0x10035af440d0b160,0xb50d002ae3360930,0x380d7256030e6280,0x4e04c08a80a035ec,0x302b03420a38ca02,0x8a5083609400b58d,0x90d9b16036494c0d,0x4c0dabd10368c5,0x36c3420a40ca025,0x24d03146340b60d3,0xdc316036e94c0d8,0x4e094813021c01e,0x2b23340a10c78270,0xd382da34c0dc8d08,0xc598a02fc6200bc8,0x410d518d433e6290,0x749340d619643086,0x6037894e0dda5083,0xfb13837cc4c0dea5,0x808b00a03812500d,0x43400a48ca025405,0x2dc3580a60d302b,0xa5903629340c618d,0xc698d0384c640e0,0x9580dba500364934,0x31c6280e23160386,0x10038c9580e2a500,0x96013022e0280e3b,0x4c0ad8d082943280,0x829420c798d02e03,0x10366c580e1a5303,0xe0cd025a04c0e43d,0xc0dd24d02e234c0a,0x89360ae8cd8392c4,0x394c380e2a50037,0x8078398c410e5b10,0x97010023002a087,0x32a0a18c78272042,0x2e43400af0cd829e,0x8a42fe6200bd0d08,0xd598dc34e6350c29,0x4f0e6993834264d0,0x709350d724b039c6,0x43849370dea4d83,0x9a53438c9420e225],#[0x10e830e039e94f0d,0x6c430e931083a2c4,0x3aac4f0ea31383a,0x49403aef4f0eb3d1,0x8c80a822001e0ec,0x31e09d010825e040,0x2e63400a80ca8288,0x8a43006200bd8d08,0xd198d432c6340c31,0x350d7a4b035a6590,0x94c420e4256436a9,0xd03b2f440e831603,0x4b10037c9400cb98,0x409d81003a2c580e,0x6c400e3a50033063,0x27804c0e9316039,0x98d02f834c0af8d0,0xe6313037e9400cc,0x6340b00d083a6c64,0x3acc580e02508334,0x1003b401c0ecbd10,0xee8c703b80580ed8,0x640ef99303bc3580,0xc4f640f0a5303c06,0x3c80280f1c9903,0x38ca03cc0580f281,0xc0f499003d03580f,0x89640f5a5003d464,0x3dcf640f6b1303d,0x80aa3b601e0f7c99,0xf881383e00348f2,0x34e0f98ca83e431e,0x3ec6290fa98803e8,0x9043f06350fb98a8,0xfd19643f264e0f09,0x410fe24d43f692c0,0xfc94e0fea5343da9,0x38400c4e0ffa5643,0x1c964405250100bd,0xe8f300aa3b801e10,0xc32a1028c7840804,0x4106201038d3840,0x98a841462910498a,0x10698d4418634105,0x92c107996441c641,0x424941108a4d4420,0xd38428c58109a564,0xf880d042d25010ab,0x2810c0d3042e04c8,0x3664010d18d04326,0x6043af4c10e31904,0xe807043cf64100bd,0xc10281603e404c0e,0xa3588f90d023ba31,0x440f6410f999240,0x81303ce028910499,0x8f38ca040c0580f9,0x6409030d623e6340,0x4449409109930442,0xd904469649112530,0xef007a4492641123,0x1e11281383d002a0,0x4a34e8f40caa3bc3,0xa444e62811318824],#[0x518d045262a11418,0x1915190045663511,0xa92c116196645664,0xe45c94111724d445,0xb160460959117a53,0x1194942462f58118,0x33410c01303e8040,0x46662890c0d323e8,0x19246864011a18d0,0xfa810246af6411ab,0x4c8fa8cd041004c0,0x6cc5811319324103,0x3841204c91b3d604,0xc8d3a41234c10c81,0xc119993844e64c90,0x94111c24d446e92,0x2472f4e11cb13a47,0x13047725911d494,0x8fb0d004140580fb,0x9401141962414358,0x47af6491e2530478,0x1603ee04c91ec990,0x58d623ee3401058,0x4c11f25004526589,0x7ec4c11fb10247c9,0xaa4812641203d924,0xd013841804c0f480,0xe1208cda3d432a10,0x464c11098aa43634,0x448492c11a193845,0x250448693611fa4d,0x123253848a94d122,0xc4112430e048e959,0x496f4e1253164492,0x96449b2501263d60,0x681603f004c1274,0x588f08d023be3281,0x78934115996241c3,0x904a0964127a5304,0xc81004a5264128bd,0x4129b1923f23340f,0x2812a49924a6f6,0x41e0580fd01303c,0x8d623f43408f00ca,0x116196043e628907,0xf6492825304a0940,0x3f6040928c9904a2,0xd323f63341080130,0x2124d045a64c9080,0x6412ab1924849401,0xf804c0f580d24aaf,0x623da34010881603,0x719604446349090d,0xc11fa50047c93411,0xec5812b313248894,0x4b326412c3d904a,0xa5023fa3400fe813,0x12bb10248a94c122,0xf6412d31924aec4c,0x3fc04092dc9904b6,0x50048c9348ff0cd0,0x2eb1904b8c4c9232,0x6492ebd924b8f4c1,0xfe04c0f600d04bd2],#[0x23d833410981603,0x198d24263588ff8d,0xc123a50046065811,0xf6412d316248e94,0x40004092c49904b,0xa4d240235890e8d3,0x12e313249694011c,0x2a1303d904bef4c,0x42804c0f700d83c4,0xcda3c632a10e0138,0x308d6a43c34e8f78,0x4c11218d844062a1,0x6c92c11a99384626,0x48093611ea4d44,0x9a53a4a494192625,0x813125684a295912,0x6c4d92cb1044aac3,0x84b0c5912eb1384b,0x49404c6f5a9303d3,0x10101304cb55c132,0x94011d24d2404340,0x4c8f64926a53049a,0xd0040604c9324990,0x2725004769349018,0x5812a256249c94c1,0xce01013349404bcc,0x404d26401340d004,0x380d04d601e13549,0x213400d04d925013,0xef4413731084da94,0x4d203413849404d,0x1004cc01c138c94,0x13819304d831c135,0x3401390cd04e294c,0x4e86401398d3a4e4,0x704eb25093a24d0,0x3a18d04ee34e13b0,0x5013ca5004f064e9,0xec03413d80a84f52,0x384fa34013e0cd04,0x24b04fe64013f0d,0xc141494050294d14,0x831c14180d84e401,0x450ac3814219384f,0x7050f250143310,0x14418d04fa31c939,0x9421451938512642,0x51af441463108516,0xd04e601c1474940,0x4798d04fc31c13b8,0x34148a50052064c1,0x1064014900da4e80,0x452694014799385,0xc00d052b25014a31,0xc145190050863413,0x802814b250052064,0x84fe32813c80d04e,0x2538526934148993,0x13a80a052f25014b,0x6401410ca04f4040,0x52a940147193050e,0x7853001214bb130,0x4d8c7453431414c8,0x421348cd64d23291],#[0x3c62014e8d0c5383,0x44f263593c98a45,0x990c54064214f99,0xe9338040544f4415,0x925014c00d054601,0x54a02a93b007054,0x98d054c34e14c80d,0x15419384fe640153,0x250155253455292c,0x55864214d00a0557,0x8d0536034156bd10,0x58494055e64e1571,0x3693480d24d001c1,0x6464e15718a05620,0xe056894e159a4d85,0xb807856d25015ab0,0x1530c7853802893,0x263515c18a456e62,0x857464e15c990452,0x80d057925015da53,0x15918d055e62814e,0xf4415b990853c028,0x57c03693c80d057a,0x50057064e1538ca0,0x60253857e94c149a,0x3414f80d05832501,0x5862015000a057e9,0xa058494015a18a45,0x40ca054203493c00,0x16024d057264c15,0x401e161250052c94,0x854403493d00aa4d,0x988055632a1520c7,0x15b18d4560629156,0x93515ea4b04e2641,0x4d601014ba504582,0x725460401618072,0x360c7054804c1360,0x2893d80725483409,0x8a34095281005880,0x3058e6401630d305,0xe007059295816419,0xa93e8c7058a02a13,0x66401650cda58c32,0x459a92c166193859,0x310459ec38167253,0x13f00705a3250168,0x33493f0c7054c040,0x5a464016918d254c,0x10058e02a1699932,0x3f8cd259032a1538,0x4e96599005a83369,0xac94d16aa4b05a46,0x5b125016bb1045,0x618d255033415401,0x8169993259864016,0x328154810050002,0x59a6349548cd250,0xa5005aa934966990,0x16480d050202896a,0x3349408ca055404c,0x59c6409550d02592,0x5305ac9409671930,0x55813050402896b2],#[0x409558d025043281,0xb094096899305a26,0xa055803496c25305,0x681005b32549560c,0x6157010255a33415,0x8c4116db0e05b433,0x55e04016ec9405b,0xd0056004c9578cd,0x96ea5305ba940958,0x6201650c7850601e,0x51663516f98a85bc,0x5045c292c1701906,0x6f0ca85c72501712,0x44172a4d45c892c1,0xce33616f8ca85ccf,0x45d294017424b05,0x630e05d694e17525,0x817749405dac4117,0xe94c9458d0251232,0x5e204217831305d,0x98a05c03369440ca,0x17925305de936165,0x25017a30e05e694e,0x5ecc3817925005eb,0x4d45f092c17bb104,0x4200a05f4c4017ca,0x4016618a25143281,0x1a32a14280a85e69,0xd45c892c16798aa5,0xc25085ec94117a24,0x417e3d105f694a17,0xac4017424d05c233,0xa51832a14300a85f,0xa4b05a062a1710cd,0x17824d45d2934172,0x94d17f25085d4936,0x5fac3817ca5385ee,0x4d060125017fb138,0x7d25005fec40175a,0x369470ca850e02a1,0xcc92c16898a85c63,0xe05ea94117724d85,0x88130600c4117e30,0x218099305b462815,0x49361808cda60204,0x60694e981250860,0xc942608f4418230e,0x1598130564040182,0xc4c18125324da328,0x60694015a010060c,0x4d24de32815a8100,0x370ca060894016da,0x4c18331005b89349,0xe23409380ca056c0,0xd060a94c16ea4d24,0x780a256e32815b80,0x89488cd057004014,0x94c183a5005a462,0x57204014800a061,0x98a25723349480ca,0x9842500610934169,0x94c95d0ca0574034,0x576034984b130612,0x100614c4c184a530],#[0x5e810257833415e0,0x4017324d257a3341,0x7c04c14900a25cc9,0x325e264c16a0ca05,0x98100618958185a5,0x69498cd261604214,0xb250183a53861633,0x61833615f810061,0x10061cc41979250,0x979a50252c334160,0x63414a00d061094c,0x52a03418731605ae,0x8d252e3401608130,0x86b1325ea94c16c1,0x1497d24d05840341,0x223361880cd461e3,0x4626c381890cdc6,0xab0e061e01c18a31,0x218b990062cc4d18,0x4f4d18cbd1063064,0x62e62818800a063,0x3130636634188807,0x18c18a062402818e,0x2818d98d063af58,0x63262918a9880626,0x8a462c62018a00a0,0x8e990463864018d1,0x4e18fc94063c94e1,0x44c38190a5386403,0xa062a034191c9406,0x1316064495898a8c,0x498b0ca062c03499,0xe034192bd34648f4,0x64ec4c19324d462,0xbd60650c5818c00d,0x195013864c94c194,0xf44194250864e940,0x6320401964940656,0x100656f581922500,0x94a53064a94018d0,0x4c18d80a264e9341,0x38034996a4d065a9,0x3865c94e98e0ca06,0xe810265093499731,0x194a4d263a33418,0x620196a4d265294,0x65e64199518a464,0xb13065e34c19830e,0x198a50464292c198,0x34e199b104664c38,0x65693519124b0660,0x130669250199313a,0x963104646c38199b,0x4018f00d06692509,0x3e04c19ab13065c9,0x3066c03498f8d006,0xc80d8670f4419b81,0x819d18d866c04019,0x832819b8100676c3,0x67cf4419e8d3067,0x802067a04019e010,0x1a0807468001119f,0x4d1a180d4684029,0x68c31d1a28c50688],#[0xd346903351a38ca4,0xa5b0e06949361a48,0x421a630e067e0361,0x9c3341a68ca06800,0x406a0f441a78d086,0x68c7068204299b00,0xc1a90d086a23341a,0xa92c1aa18a86a634,0x86ae0361ab3d106a,0x8ca069c31c1a1010,0x1ac98d86b034c1a8,0x401adbd106b4c38,0x6a43281a78c70686,0x10a66e0101ae0d60,0xac0cd06a63281a20,0x361aebd106b83421,0x8c0421af30e068a0,0x106c06421af98d06,0x100da67801c1b0bd,0x41af98a068e0421b,0x6281a401006c6f4,0xa67a01c1b219606c,0xbd106c86421a4810,0x99c00486940361b2,0x31d1a60c5267c01e,0x6b63351ab0ca46a0,0x8a46bc6201ae8d34,0xb299346c66351b09,0x361b319086960401,0xcef441b3b0e26cc9,0xd06d00361b424d26,0x480a86ce0409b300,0xc9a70d0069a0401b,0xe04c99c80406d492,0x6d63401b48c726a,0x80a86da6281b60d6,0x9b58cd86a20401b5,0x6361b718aa6a2340,0x6dec381b7a4b26dc,0xd006a60401b600aa,0xb8a4b06e062a9ac0,0x1c1aa01306da0281,0xdc6409ac8d326743,0x706aa0401b819606,0x518a26b434099d8c,0xc1b899606de6341b,0x664c1b919026c404,0x86be0401b900a86e,0x80aa6be3409b90cd,0x1ba98d86e83361b9,0x341bbb0e06ec94c,0x6f20581ba01006f0,0xd06f69581bd18d0,0xbf01306fa0361be0,0x381c025306fe6361,0x60361c13d10702c,0x307086361be01007,0xc00d070cc381c2a5,0x41be81306e80401b,0x20361c4256070e63,0x7126361bf01006f,0xd06ea0101c530e,0x1c38cd06fe04c1bd,0x101c5a560712358],#[0x7000401bd80d86ec,0x4d87103361c28cd0,0xc6c940718c381c5a,0x581c081006ee0101,0x1c0281c631607143,0x47206361c798807,0x9a53072464d1c899,0x81ca80a0728c381c,0xe3581c80d0072c32,0x7320281cc256072,0xd307363361cd0ca,0x1cf30e073a94c1ce,0x361c7004073ef44,0x7403361cc810072a,0x53474492c1d08d30,0xcb00d8748c381d1a,0x4d1d2a5307340401,0x200401d3b0e074c9,0x607403281cd81307,0xe010072e0361d425,0x81d2a5307423281c,0x361c98070752c3,0x875434e1ce810073,0x993874a64c1d418d,0x1d6c940758c381d5,0x3341cf010072801c,0x7526581d398d0748,0xcd875c04c1d63160,0xd8a5307606361d78,0x281d9bd10764c381,0x6c3341da8ca07680,0x8077034c1db8cd87,0xd99347746361dc98,0x41deb0e077894c1d,0x111df802077cf4,0x478401d1e0807078,0x13475e0351e180a,0x1e30c7478a3141e2,0x3351e40ca478e328,0x7946281e48d34774,0xd107989421e59930,0xe7804479c0081e6b,0x291e880747a001c1,0xa804d1e980d47a40,0xa47ac31d1ea8c507,0xc8cd47b032a1eb8c,0xc1ed98a87b434d1e,0xc9361eea4b07b864,0x877e02a1efb0e07b,0x99007c032a1e700d,0x1f1b0e07c492c1f0,0x3281e78108780036,0x7cc3361f28cd07c8,0x5307d06361f38d08,0xf5bd107d4c381f4a,0x361e080a87680121,0xda31e1f60c507a00,0xa87de3291f70c7c7,0x90cdc7e232b1f80c,0x11fa18807e63411f,0xe62b1fb18a47ea62,0x7f26411fc18dc7e,0x24dc7f69361fd24b,0x1ff30e47fac381fe],#[0x31c1e88108784036,0x8003361ff8cd07c8,0x8a880434c2008d08,0x2a4b08086362019,0x38203a53480c94c2,0x14036204bd10810c,0xa07ca31c1e901088,0x618d881634c1ff8c,0x420730e081a94c20,0xe0401e180d081ef4,0x8003281f30c7075,0x19008226342080d6,0x1e981008249581f4,0x3582008ca07ce31c,0x75c01020a2560826,0xca07a80421e200d8,0x80cd88163342010,0x4c20a98d88263422,0x2ef4420b30e080c9,0x707aa0361e280a88,0xca4b083064c1f60c,0x61da8070834c3820,0x66341eb010878c03,0x83a64220e18d883,0x30e083e94d20f253,0x1db0070842f44210,0x3281eb8108844036,0x84694c20d98a07de,0xa07600122123d10,0xec010884a0361e38,0x1d1f80c707c03141,0xd03352088ca48083,0xd884c62820a8d347,0x4bd1085064c21398,0x1e400d076e01c21,0x86281f88ca077404,0x856958215196083,0x98a07e43281ec810,0x216a56085865820e,0x421e480d877001c,0x8546361f98ca07b4,0xe083c94c2161908,0xe500a085ef442173,0x1221318a07b60421,0x9602a1de00787620,0x747c23141ee00d87,0x90cac81a3291f48c,0x22030d0482833720,0x6202188d0c86034,0xc85062a21198a483,0x190485a63721598a,0x219a4b086464320f,0x94221aa4dc868936,0x870c3821ba50c86c,0xd10874c4321cb0e4,0xde807876401221db,0x1d1f10c507ba0361,0x103291fd0ca07d43,0xa483262020b0d348,0x9a53085c64d21018,0x81ef00d8878c3821,0x803421a25307f632,0x886a9581fe0ca079,0x80d877c01e1d9804],#[0x1f58c747c63141e6,0x3352048ca47fa328,0x83462020b8d3481e,0x8d884863521098a4,0x1c253085e64d2149,0x281ef8100878c382,0x7a01c21ca5607fc3,0x87e65821f0ca08,0x10ca888201c22025,0x622224b088664c22,0xef4422330e088a93,0x892658224007088,0x80d087a02a22524d,0x2258c78890042220,0x635226988089832a,0x8a092c227993489c,0x5088a4935228a4d0,0x1f00a08a8f44229a,0x582260c708840402,0x7e02a22b25008aa6,0x3889204222180d08,0xc24b08aa62a22b8d,0x222d24d48b293422,0xaf4422e31388b694,0x88803422f49408b,0xd88b09582280ca,0x22ca5308a2328225,0x6342290ca0880034,0x88a03422d25608ac,0x1008b69582298ca0,0x2ea5608a83282230,0x1223031608be0582,0xc23361d701008be0,0x408c6c3823118d88,0x8d6075e04c1ba00,0x232a5608c863423,0x43581d801306ea01,0x8cc95823218d08c,0x81008c001e1bb004,0x23324d88ca6361d8,0x1023449408cec38,0x8c63581d901006ee,0xcd08d2034233b160,0x360d608d63402350,0x5823719608da64c2,0xd201e1c700408dec,0xd88e03341da01008,0x998808e434c2388c,0xd23a99048e863623,0x94d23ba4b08ec64,0x8d401e23cb0e08f,0x98d88f46201da810,0x23e99348f864123d,0xc3823fa5348fc94c,0x76c0402358078900,0x9049026202380ca0,0x42253090664d2411,0x582388ca076e04c2,0x70040236007890a9,0xd890c6202390ca07,0xf253091064124398,0x1c78070912c3823,0x46282398ca077204,0x90c65824098d08f],#[0x13072001c245256,0x23d98a08e83281dd,0x1c245a56090e658,0x8ea33423680a0722,0x96090464023e18d0,0xc90070918c582441,0x341dd81308dc0281,0x664023e98d08ec3,0x8de02a1c980709,0x218d091a34e1de01,0xe23f193090a63624,0x693624524b091c64,0x91ec38246250491,0x810072801c248494,0x24018d08f23341de,0x40247b160912658,0x92464c2488ca077e,0xcd09263281e00130,0x4b256092a63424a0,0x421e0810072a0122,0x3031e24b8c5087a0,0xd493432924c8ca09,0xe188093634d23a0c,0x424f250893a64d24,0x631c1e1013093ef4,0x9423582500cd092,0x4094695825118d,0x24a0c7078604c1bc,0x6402520d60940328,0x6f2010252a56092a,0xcd09423281e20130,0x5318d08c23402520,0x1c1e281009469582,0x2c01c253996092e3,0x9506341e301307,0xd004895295823d99,0x421f010878e0401b,0x431d24c8c7092231,0x492a3352320ca494,0x99089546362530d3,0x256bd1095864c255,0x62824d0ca079004c,0x72e01c2572560950,0x9009363281e48130,0xe501009529582439,0x12257a5009566281,0x960401cc00786f60,0x7492431421f81087,0x28cd494a32924b0c,0x2580d3894634d23,0xc62925618a094e62,0x895264d24598d495,0xc940964f44258a50,0x24f0ca0880040259,0x328258a56095e940,0x96495825698d093e,0x7096a01125a0020,0x5c00a496e01d25b0,0x1425d01349720352,0x7a32925e0c749763,0x3497e33525f0ca89,0x124b098264c2600d,0xa25a00d8986c3826,0xc92c262990098832],#[0x96a042263b0e098,0xcd89923342640ca,0x26618d8996342265,0xf4426730e099a94c,0x96c0361cc804899e,0xc7c9a231e2680c50,0x6a0ca89a63292690,0x4126b0cdc9aa32b2,0xb262126c18809ae3,0xcc9b662b26d18a49,0xf19049ba63726e18,0x827024dc9be92c26,0xe04227130e49c2c3,0x89c63342640c7096,0xd309ca3422720cd,0x27418d89ce62a273,0x94d27525309d292c,0x9daf4427630e09d6,0xc709700421be0040,0x770d089c63282648,0x4c27818d89de34c2,0xe6f4427930e09e29,0xa099431c1be80409,0xa98d09e83582720c,0x27b256099864027,0xa3282658c7097204,0x9ee3582770cd09c,0x1086fc01027c256,0x2778cd09cc32825d,0x63627b8d089e8336,0x9f4c3827525309f2,0xc7097603627dbd10,0x7ea4b09f864c2680,0x421cd00709fcc382,0x63627f98d09780,0x34a0494c2809908a,0x2bd10a08c38281a5,0x82698ca097a04228,0xe94c28319089fe62,0x86fe0122843d10a0,0xc7098831425f010,0x27a8ca49d031d26a,0x62827c8d34998335,0xa1664c28518d8a12,0x70a1af442862508,0x8018a09aa3281cd8,0x40287a560a1c6582,0x262826b0ca097e0,0x60a2065828318d0a,0x10873801c288a5,0x228718d89ae32826,0x4c382812530a2064,0x8a12628289bd10a2,0x80d873a01e1c0004,0x2668c7498a314260,0x33727b0cac9e2329,0xa283422750d049f0,0x8a49f862028a8d0c,0x8798aca1662a2839,0x432811904a226372,0x3093728ba4b0a2c6,0xe0a3494328ca508a,0xeb10ca38c3928db0,0xe1c08048a3cf4428],#[0xc31426100d873c01,0x49be3282670c7498,0x98809f434d2760ca,0x2891934a0862927e,0x32828fb0e0a2e94c,0xa3095828618d09c0,0xc5073e01e1c10048,0x708ca099e31d2638,0x4d2798cd49da3292,0xa62927f18809f63,0x34a1a63628418d4a,0xfb0e0a3694c28999,0x82710ca098604028,0x26582900070a3895,0x8a4004222080d0a4,0x1880a4632a2910c7,0x2931934a4a635292,0xf4429424d4a4e92c,0xa4631c2210100a52,0xd0a569402951960,0x960d38a420422218,0x35296a4b0a5462a2,0x60f44297b138a5c9,0xa0888034298c940a,0x40ca0a5a9582938c,0x2972560a5663429,0x9582948ca088e04,0x9223281f00100a6,0x80d0a6464c2620d0,0x2628cd092432a1f0,0x250299a4b0a6462a,0x98c3341f100d0a69,0xcd87c8040299a530,0x9a98d89903402498,0x3829ba534a6c92c2,0x723361f28100a70c,0xe0a7494c2648d00a,0xa0cd07cc04c29db0,0xc29e256099434c24,0x834c24a8cd07d004,0xa7a95829a98a099,0x8d0092c3361f4810,0x29e18d8a74634266,0x25029f30e0a7a936,0x99c3401f50100a7f,0xd0a7cc5829c18d0,0x680cd092e32a1f60,0x2c2a09934a806202,0x960421f68100a849,0x89a234024c0cd88,0x218d0a866202910d,0x22a318d8a8a6352a,0x292c2a41934a8e64,0xa9694d2a524d4a9,0x130a9af442a630e,0x2a719009a434c1f7,0x402a83160a9e658,0xaa23362380c707de,0x900a9c62a2698d00,0xaa2534aa692c2a91,0x2822601087e00402,0xa83402aa8cd89323,0xa4aac6202918d089,0xca500ab064d2ab98],#[0xc2adbd10ab49422a,0x231c1f8813074001,0x8e834024d0cd08e,0x18d0ab865826a8d3,0x2af2534aba64c2a9,0x1c2b024d0abe64d,0x8e431c1f98100742,0x8a89ae34024d8cd8,0xae9900ab86362a79,0x382a82534ac292c2,0xe80341d10078ac4c,0xa88ee31e22680d87,0x20cd89b033424e0c,0xa2a998a4a8062029,0x264d2b198f8aac62,0xaca93e2b224b0ac,0x8d007ea0402b330e,0x2b3a560a8662826c,0x62826d0d007ec040,0xad094c2a298a8a88,0xd307ee04c2b4a534,0xab98d0a8c62826d8,0x402270100ad49582,0xd69582a398a0a4a3,0x87f20401d18078a,0xe8cd88f031e22781,0x2930d089bc34024,0x86352a418a8a8262,0x8abc6412ac18d8aa,0xa4b0aa064d2af990,0x2b4a4d4ad09342b3,0xc382b5a508ad4936,0xadcf442b6b138ad8,0xd074801e2b7bd28,0x3c8c788a00361fd0,0x202938cd89be3342,0xc464d2a618a8a846,0xe0ad894d2b224b0a,0x880d0ab26342b830,0x42290100ac063422,0x46342940d0093c33,0x8a9a62a24f8cd8ab,0x2534acc92c2ad98d,0x1ff8100ae0c382b7,0x62a2718d00ae2336,0xae892c2b998d8ae4,0xe0aec94d2baa530,0x500cd080004c2bbb,0x402bc18d09c834c2,0x40402bca560a6a6,0xa89cc3402508cd88,0xe24b0af66362bd18,0xc2018130afac382b,0x46582b919009ce34,0x9443342020130af,0x9900af06342740d3,0x2bf2560af665829a,0x6282748d0080a040,0xaf86582ba18d0a6c,0xd009463362030100,0xbc98d8aea6342750,0x4c2bfb0e0afc9362,0x6e6282758d3080e0,0x8100402bb1900a],#[0xe9960a706282760d,0xc1c18040afec582b,0x232829c8c7081404,0xb026342c00d60ae,0xcd88160402c1256,0x2c198d89de3402c0,0x1c2c230e0aea94c,0xb023342060130708,0x960ae66282780d30,0xc28070b0a9582c19,0x402c10cd881a0401,0xea64c29d18a09e23,0xe0b0a9362c31938a,0x30070b112502c3b0,0x82790d0081c0401c,0x86582bb98d0a7662,0x82004c2c3b160b0,0xd308c23402520cd,0x2bca560b1263427a,0x334208813070e01c,0xaf062827a8d308c8,0x70b149582c49960,0x528cd082404c1c40,0x2827b0d308ca3402,0x149342bc9960a786,0x3071201c29ea500b,0x30cd08c431c20a81,0x42bd98a09f234c25,0x401c2bf2560b1263,0x8c631c20b010071,0xb160afa63427d0d0,0x2538ca88300342bf,0x92c2c599389f8334,0x8320342c6c940b18,0x560a8462827e8cd0,0xc70cd88360402c62,0x4c2c7a5349fe3402,0xf63402540cd08380,0x30b209582800d308,0x280a0b2494d2c8a5,0x623f0ca083c0401d,0x9362810d0095233,0xb26c382c8a500b2,0x8ca083e04c1d300a,0x2c7a500a0634c23f,0x401d380a0b2494c,0xa083402400ca0840,0xca084404c2c9b160,0xca1930b1c6282a88,0x282ca0cd8b2a9582,0x460402cb2530aa46,0xb2a3362420ca08,0xb2500b2e64e2838d,0xc2128130b312502c,0x46342cc98a0aaa31,0xb3894c2cd9960b3,0x8d00b3232a213010,0x2550ca084e04c284,0x94c2850d30b34334,0xb3c9402558ca0b3a,0x1088500401c58078,0x560ca08cc31e22a8,0x422858d00b363362,0x146292991880a543],#[0x38afc64d29e98d4b,0xa508b409402cf99,0x62d1c940b44f442d,0xa9362ac98a0b3833,0x8ac0402d02530b3,0x2500ab46282958d0,0x2568cd0b429582cf,0x4c2d12560ab6628,0xa1c34c2438d00854,0xa0b209582ae18a0,0x428ca085604c1d40,0x4c2458d0095c3342,0xba6282c82560a1e3,0x30b2c9342c8a530a,0x18a0b489342c8a5,0x1d480a0b4894c2b,0x43402448ca085c04,0xb26c582b118d0a2,0x78b3c9342578cd,0x22b80d88600341d5,0x3342580ca891a31e,0xb166202960cd8a28,0x4b0b3e62a2cb98a4,0xd3a504b4c9402d2a,0x412d4b0e0b5094e2,0x620402d5b128b54c,0xa0b0c63428a8d008,0x70ca08640401d580,0xa1c60078a2c34024,0x3621980d075802,0x91e32a2338c788b,0x9880a5a33628b8cd,0x2bf9934a7c629299,0x94d2c624b0b4a64e,0xb5b2502d630e0b26,0x4d08b20342d024d0,0x588cd08b40402d22,0x342d0a4d0a5c3402,0x4c64028c8cd086c0,0x30a3434021b8100b,0x499389643362d399,0x2d630e0b449362d,0xe34022e0100b5d25,0x871a02a2d51930a5,0x13887604c1d680d,0x2480cd88d032a22f,0x34e28f0d30966342,0xa7e93529a24b0a62,0x104b1ac382c42504,0xd6bd10b46c422cc3,0x582b818d0b5d2502,0x60c582d78130b58c,0xb62010ad83d60b,0xa1900b663582d90d,0x82db0d00b6a0102d,0x20342dc3d60b6e35,0xb72c582da8130b6,0x8d00b5e0102dd3d6,0x2deb160b783582dd,0x4c2d900d0b7cf58,0xb7ec582dd8d30b6c,0x130b660342e03d60,0xe09900b7834c2db8,0x582da00d0b80f582],#[0x7231c2d80070b826,0x70b7e6402de8d30b,0xd0c70b7004cad800,0xc2e01960b7c34c2d,0x63402e18cd0b8404,0x2b889342e21902b8,0x72b8af582e2b16,0x2e39962b886342e3,0x3402e48070b90940,0xb986582e598d0b94,0x130b8c0342e6bd60,0xe78d00b9c3342e48,0x582e8b160ba06402,0xa63342e10070ba4f,0x60baa6342ea0d00b,0xc3d60baec582eb19,0xc2e70c70b8601c2e,0x4f582ec9960ba634,0xb9404cae18070bb,0x98d0ba834c2e78c7,0x2eeb160bb86582ed,0x34c2e58132b88034,0xbbc9402ed9900baa,0xd0bc0f582efb160,0xeb0d30b9804c2e38,0x582ee1900bb26342,0x900342e200a0bbec,0xa0bbc9342e80ca0b,0xb8d30ba23282e280,0x82efa560bba6402e,0x43282e68132b8a02,0xbb46402ec0d30ba,0x78bc20122f0250,0x2f20c50bc60422f1,0x3292f30c78bca31d,0xbce3422da0cd6b68,0x8a4bd26202f40d34,0xf51904b90635ae41,0x422f61934bd66422,0xdcf44af6b108bda9,0xbe00402f7bd34b,0x88040bda94c2f8a5,0xc2f90d60bc2034ad,0x66342f100d2b8c01,0xbe86582e81900be,0xa0be00402f180a,0x2fa98d0bca0342f2,0x1c2fb18d0bcc034,0xbea628ada00d2b64,0xd60bce0282fb9960,0xf400d2b6601c2fc3,0x402fb98d0be431c2,0x900342f480a0b826,0xbec6282f98ca2b,0x500d0bf294c2ef25,0x82fd2560bf29342f,0x8f582fda500bd602,0xbd8034ae380a0bf,0x8100bf494c2fa0ca,0x2fda500bda04c2f8,0x342f700d2bda034,0xbf894c2fc1930bde,0xca0bfc31c2fe8100,0xda8040c009582ff8],#[0x1c3013160c02358a,0x86343018cd2b920,0x60c0c6583029900c,0x40c70bfa040303b1,0xc3052560c1232830,0x3422ff0108c1694,0x4c1a6293061880c1,0x3d10c1ec4230718d,0x3091900c22634308,0x64030a18d0c26c58,0xc2ec5830b24d0c2a,0x108c3002aae50078,0x48d08c0631e2ff8,0x2a30b18a4c326203,0x3864d30d98d4c346,0x34c3c93530ea4b0c,0xbd10c40c4230fa5,0x30898a2b6c01c31,0x8c583119960c4464,0xc4463430918a0c4,0x8070c4cc58312996,0x31198d0c0231cadb,0x6283123160c4a640,0xc08328313a560c32,0x500c2c63430a18a0,0xe580a0c52c583142,0x3430a98a0c0a328a,0x54c5831424d0c366,0xd0c0c328ae600a0c,0xc0078c52c5830e18,0xe300010ab9a02aad,0xe32a3010c78c5604,0x4c166203050d08c0,0x18d4c2e62a30998a,0x3161938c4864d313,0x94d31524d4c4e92c,0xc5cc4e316b108c52,0x8a0c61250317bd10,0x16b160c406343079,0x283190d30c6204c3,0x5ec5831098d0c206,0xd0c683283198c70c,0xab160c6a958b1a0c,0x831b0c72be0028b1,0x295831c0cd0c6e32,0xc6604031d3160c7,0x100c76c4031b0d0,0x31e3100c6e34031a,0x340b1a0100c7ac58,0xc6a04031f2560c70,0x100c7c63431c8d00,0x1d98a2be203431fb,0x4031fb160c786343,0x7a63431d0d02c6a0,0xd0c0204c2f90100c,0xc8072c0234caf90c,0xcadd0c70c0404c2d,0xe31c3018130b9c01,0xc826583201902b9,0x130be60403213d6,0xb028d32ba0334302,0xf58321b162c80640,0xc0c04c2fa0100c88,0x8d2c0c34cafa0cd0],#[0x21b162c826403209,0x4c2e880a2c86f583,0x84640ae90ca0c0e0,0xc86958b222502c,0x38c78c8c31c32281,0x93248cd0c9032832,0x864132598d4c9462,0xc9cc58326a560c9,0x10ac9ec4c327a53,0x3281882c8c342323,0x643b2898d4ca2629,0xca8634329bd10ca4,0xd60caac58b2a1900,0x238d38c8e04eb2ab,0x4eb2b1900cac634b,0xb094032c24d0cae6,0x7acb2f5832cb162c,0xa0c78c900422e980,0xb248d08cb432aae,0x862a32c18a4cb662,0x4cbc64332e98d4cb,0xa4d4cc092c32f993,0x331b130cc494d330,0x628add8c70cc8f44,0xccc6583329900ca8,0x70cd0f58333b160,0x3318d2b7831c2de0,0x58333b162ccc6403,0xb663432d98a2ccef,0xa2cd2c58334a562c,0x58d38c9404e2ea80,0x32c18d0cac628b2,0x6c583352502cba64,0xc9804c3363d60cd,0x18d0cae628b260d3,0x2eb00a2cbc64032f,0x64032f98d2bac328,0xcd6f58335b162cbe,0x108bae02a2de807a,0xec0caab7c31e3268,0x203368d3ac9c342a,0xb262a32a98a4c9e6,0x36cd0635b3198d0c,0x4a4b0cdc64e33399,0xe335a536cd893533,0x32503383d10cdec4,0x2ce434c3390130ce,0x1900cc863432998a,0xb383d60ce0c58b32,0x40b1b0d00c6c040,0xce6c58b1c0d00c6e,0x8d2c7434031c8100,0x279900c16040b399,0x40b060d00c180403,0x1c34c3068130ca06,0xce89403289932c,0xa8100ceac40b1d8d,0xcb090d30c2204c2f,0x604c33b3d60ca864,0x2cec94032a9930c2,0x8d30c2804c2fb010,0x33ba500cac64cb0a,0x64c30b0130cf0f58,0xcf2f58b3ba500cb0],#[0x500cb264c30b8130,0xc0132cf2c40b3c2,0x5833d2560cb434c3,0xb664030c8100cf6f,0x30c3404c33e3160c,0xf3d60cfa94032e19,0x8aed8ca0c3604c33,0xe93432e9930c8062,0xd00f5833fa532ce,0x3d60d0295833fa50,0x3423160d06c40341,0x4c2ec80a0d0af58,0xc82628aee0ca0c38,0xd60d0294c32f9930,0x301900c3a0403403,0x4c30f0130d0cc583,0xec5833ea4d0cc26,0xd0c3e04c3443d60d,0x3b100cc464c33d0c,0x31e0100d10f5834,0xa0422ed00a8d0694,0xabba32a3448138c7,0x18aac7c34233d8cd,0x3399908cc6640321,0x93633ca4d4cf892c,0xd089423412504cfc,0x134d0cc383402534,0x45bd10d14c4e3443,0x4c345bd60d192503,0x4434c3110130d0a9,0x60d1ac583329932c,0x18130bee040b46bd,0xcb128d32b8233431,0x804cb46bd60ccc64,0xcce64cae00ca0c4,0xd32b7e328346a50,0x33b24d0cd064cb13,0x3342fc0102d1a958,0xcd26403138102bf0,0x130bbc040b3e24d0,0x140d32bbc3343140,0x40b3ba4d0cd464cb,0xfe9402fc8100cee9,0xd0d1ef583473162c,0x198d0c5204c2ef80,0xcb402500cd664c32,0x434c2f000d0d1cc4,0xcd864c32218d2c5,0xb130cf294033c24d,0xafd0cd0bf4040347,0xc58b40a500d02934,0xd04940b473d60d1c,0xd0d1cc58b47b102,0x483162d069342fd8,0x40b483102d089343,0xa934afe0cd0bf80,0xcea934b42a500d,0x58100d20c40b1f8d,0xcb4498d0cda34031,0x234c3160100d2264,0xd24c4c3371900d2,0x9900c5c040b45316,0xb452560d2494c337,0x6583180162d16940],#[0xd26f44b463130ce2,0xd10d2ac3834a18d8,0x498040d2ef4434b3,0x3434b9900d2c3403,0x3093434a00a0d260,0xd0d2a03434c24d0d,0xca4b0d2e03434b00,0x434dbd10d3493534,0x8342b4e18a0d3833,0xd3cf4434e98a0d3,0x1902d3634034d8cd,0x34f810ad3c93434f,0x6413509880d40334,0xd3e010351bd10d44,0x8d0d48340b4e0ca0,0x5318d0d483403529,0x283528d08d4001c3,0x4ef443531908d3a6,0x2d3c6343518070d,0x48100d50034353a5,0xe3559930d5434035,0xa62035600a8d5001,0x4d5e92c3571904d5,0x8078d62f4435824d,0x3599904d64620354,0xf4435ab0e0d68936,0xd6e33434f80a0d6c,0xd08d400283550078,0x5c9904d7062035b8,0x2835080a0d74f443,0x706343590cd0d5a3,0xd0d4403435580a0d,0xc9900d663403570c,0x3588cd0d4603435,0x801035d1900d6c34,0xd5e31c34c8070d5,0x8070d6031c34d007,0x35d80a8d6231c34d,0xf4435eb0e0d78636,0xd7862835fa4d0d7c,0x8d0d6831cb4d0070,0x5a8c72d3201c35f9,0x1cb4d8070d7a6343,0x3802835f18d0d6c3,0xd0d4802836018d2d,0x280a0d3801c36098,0x36018a0d6e31c35,0x464035d8d00d8264,0x8d8402a34e80a0d8,0xd0d86f44360190,0x361a500d7c640b4f,0x283609900d4c028,0xd7432835380d0d3c,0x108d88f44361a4d0,0x500cd2d403283628,0x413639880d8c3423,0x94336364bd10d906,0x10d98342365b0e0d,0x70c50d8a012366bd,0x53528ca6d4a31d36,0x2f443680d08d9e33,0xd9c3363660c70da,0x70d9431436930e,0xb5318a0d9e340363],#[0x1e3620048d4c634,0xd9a31d3658c50d92,0x880d2e335b4b8ca4,0x5398d6d4e6293691,0x3436200d2d260103,0xa864c3550d00da63,0xa0d8a028b4f8040d,0xb0d00d6e33436a8c,0xab5000a0da601e36,0x62036a8d08dae02,0xdb4f4436c9904db,0x8070dac34036300a,0x36c18a0d8e028b50,0x28b510070d70634,0xdb263436400d0da8,0xd2d4601c35c9900,0x5d1900db46343648,0x2836dbd20d9401c3,0xba92c36e00a8d960,0xd0d9802836f3d10d,0xe0c70dbc63436680,0x8b4a8072d2801c36,0xe034b4b0070dba62,0xd9c01c36f18a2d2,0x18d0daa31cb5280a,0xb520070dbe640360,0x62836b0c70d9e028,0xda001c36098d0dbe,0xa0dc06403701900,0x6b8070da40283688,0x2a3709930d846403,0xbe640b5300a0dc20,0xdb4328b5380d0d,0x10100dc4034361a5,0xb718d00dc6334b7,0x83403710072d5201,0x2d500103729930dc,0x9930dcc334b71007,0xb5500d0dc601c373,0x1c3741930dcc340,0xdc8334b6980d2dc6,0xd2d5601c3749930,0x738d00dca334b6a0,0x103749900dd06343,0xc801e3750d00d580,0xaadcc31e37580d8d,0x69904dd86203750c,0xc377bd10ddc92c37,0x8634b590c70d5a01,0xdca0283570070dd,0x9902dce328b598c7,0xb5a8c70d5e01c376,0x31c3580070ddc634,0xd6c31c3588072d68,0xca0daa0343779902,0x6b0ca0dac034b5b8,0x34b758d00dae040b,0xd8634b5c0ca0db00,0xa0db204037400a2d,0x69902d72334b748c,0xb5d0cd0db4040b7,0x632836d80d2dde64,0xdba03436e0102db,0xc70de064036f010],#[0x37818a2d78634375,0x32a3792500de2640,0xde8f44379a4b0de2,0xcd0de69343780ca0,0x5e0cd0de89403790,0x1cb5d8072d7e328b,0xea03637a9930dd63,0xa2d7a32837b24b0d,0xf0ca0dec94037718,0x437b24d0dde628b5,0x34b4c0ca0de893,0xdbe034b600ca0d8,0x100dc0028b608ca,0xb7a9900dc2040361,0x92cb618cd0d86040,0xdf294037c2504dee,0xc50dee31437d3130,0x7d0cd4df233437c0,0x1c37b8070df6f443,0xf864037e3130df00,0xa0dfa64237c8070d,0xe98d0df862837d00,0x837e00d0df603437,0xc93437f2500dfa02,0xe0092c37f8ca8df,0x80d0e04c38380b0e,0x3818ca0e0404c380,0x3437f8100e06028,0xe0ac3838230e0e00,0x70e0a34c3820ca0,0x8400d0e0e0283830,0x3438480a0e0c0103,0xe0103858130e140,0x40e1804c3848070e,0x68130e1401c38400,0x438600a0e1601c38,0xe3343870ca0e1a03,0xe1e31c3870c70e1,0xd8e203343880d3,0x38930e0e22620383,0x92c38380d8e2602a,0xe1003438ab0e0e28,0xa8e2a3343890ca0,0x8b8c78e1203638b0,0x2c38c9880e3032a3,0x1403438db0e0e349,0x80e3831e38580d8e,0xf8040e3cc3838e98,0x38e0d30e2e334b7,0x23283888c72e0001,0x2e0201038e8d30e3,0xd30e363343890c7,0x38b0070e2601038f,0x2a3900ca0e3e04c,0xe4232a38600d8e3e,0xa0e46c3839124b0,0x908d30e3031c3900,0x4c38d0ca0e2831c3,0x3632838a8c70e443,0x40e1a0343918d30e,0x18cd0e3c328b8100,0x838700d8e4802a39,0xa63438780d0e4ac3,0x2e0801c3920c70e4],#[0x8070e2003439298a,0x38880d2e26040b82,0x31cb8b0102e28334,0xe4e31cb8f8100e4c,0xcd2e40040b818040,0x930070e4e34c3930,0x34b8c0d00e2e0403,0x4e01cb8d0cd0e320,0xd2e4234038e0100e,0x20102e4433438e80,0x83949930e50328b9,0x232a3951930e5032,0xe5692c39518a8e5,0x9930e5694c3963d1,0x39400a0e5c328396,0x283979930e5c04c,0xe5e62839480d0e5a,0x4b0e626403980ca8,0x9a0ca0e66c383992,0x2c39b0ca8e6a64c3,0x6802839c30e0e6e9,0xa0e7264c39b0130e,0xc98a8e6a02a39880,0x439db0e0e7492c39,0x494c39b8130e78f4,0xe7004c39980d0e7,0x1930e7a32839da53,0x3980100e7a02839f,0x3439f00a8e7e64c,0xe8092c39f98a8e62,0x530e640343a0bd10,0x9a0100e500283a02,0x3439680a0e8464c3,0x8462839a8100e520,0xd0e6c04039700a0e,0x780a0e5401039b80,0x3a10ca0e7204039,0x801c39d00d0e5601,0xe8264039e0130e5,0x8cd4e8832a3a18c5,0x3a39880e8c3413a2,0x1c3a4a4b0e90641,0xe8801c3a51930e86,0x530e8a0283a59930,0xa68108e8c0283a62,0x353a598a8e946203,0x9ef443a724b0e986,0xd0e9c94c3a480a0e,0x89930ea004c3a200,0x43a89930ea001c3a,0x402a3a88d30e9633,0x4ea86203a98100ea,0xb0e0eac92c3aa990,0x3ac9904eb06403ab,0x1c3adb0e0eb492c,0xea601c3ae1930ea4,0xe0eba92c3ac1900,0xae0ca8ebe0423af3,0x2c3b00d08eb03403,0xc6f443b130e0ec29,0x30eb43283ab00a0e,0xb80a0ec294c3ae8d,0xc3af0d30eb63283a,0x40403a200d0ec494],#[0xea60343a800a8ea,0x8040eca92c3b2188,0x3b20d30ea80343a3,0x103aa8100e90010,0xeca34c3ab00d0e92,0x4b0eb00343a880a8,0xad00d0eb20403b32,0x403a580d0ecc94c3,0xca3283ae80d0eb80,0xd0e9a0103b32530e,0x70070ec00343af80,0x83b31930ec20343a,0xe02a3b18130e9e02,0xed292c3b40ca8ec,0x8ca0ece04c3b530e,0x3b40130ed864c3b5,0x32a3b69930ed6328,0xedc92c3b698a8ed8,0x130ee0f443b7b0e0,0xb50130edc94c3b48,0x2a3b880a0ede94c3,0xe83143b98100ee40,0x80eec3413ba8ca8e,0xca4b0ef06413bb98,0xa3bd8c50ef4c383b,0xc6403be8d04ef832,0xf0092c3bf9904ef,0xc50ee201c3c0b0e,0x3c21900f063413c1,0x64c3b90070f0ac38,0xf0e3143b98070f0c,0x4b0efc6403c40ca8,0xba0070f14c383c4a,0x4c3c10ca0ef631c3,0xea01c3c59930f0e3,0x30f1034c3be0c70e,0xe8ca0eec0283c619,0x83c68108f063343b,0xc3403c30ca8f0832,0x8f166203c70d08ef,0x30e0f1e92c3c618a,0x3bc80a0f22f443c8,0x94c3c48d30f00328,0xf023283bd00a0f1e,0x530f1434c3c28cd0,0xc98d00f2401c3c82,0x283ca80a0f2801c3,0x300083cb9930f2c3,0x74f3401c3cc8048f,0xe0104eea0293cd80,0x63cf0d04f3a3143c,0x80103d030e0f3e63,0xf4404c3d080a0f2,0x8040f4864c3d18ca,0x3d28130f4201c3ca,0x1c3d31930f2c334,0xece0343d280a0f44,0x40f4864c3d38ca0,0xd48ca0f5034c3cc0,0x83d51930ef83343,0x460113cd0040f240,0x4f2c0293b58074f,0x60d00f5632a3d381,0xc3cd8070f5ac383d],#[0x801c3d71930f5231,0xf5464c3c40cd0f3,0x74f2e0113c9802,0x3d20104ed80293d3,0x31c3d40c50f5e042,0xf183293d70c74f58,0xe0f606363d50d04,0xcf8070f64f443d8b,0x283d00070f6064c3,0x663403d89930f5a3,0xd0f6a0283da0070f,0xc0020f6e64c3db00,0xe3dd0074f720123d,0xa0413de00a4f7601,0x4f7e31d3df0c50f7,0x1880f823413e00ca,0x3e224b0f8662a3e1,0x343e280a0f68010,0xf9064c3e38130f8c,0x130f8a01c3da8040,0xdb0040f9464c3e48,0x4c3e58130f8c01c3,0x920283e38070f986,0x40f9064c3e580d0f,0x70ca0f9a34c3dc00,0xc3e81930f9e3343e,0x264c3e70c70f7401,0xfa431c3dd8040fa,0x8c70f7801c3e98d3,0x3ea9930fa834c3e7,0x64c3ea0cd0f7a01c,0xf660083e90c70fa0,0xa4f9401d3db8044,0xeb0108f900413e60,0x1e3e88c74f9a3143,0xa03413ea8ca4fa63,0x8fb062a3eb9880f,0xda508fb492c3ec99,0xc3e10070fb8f443e,0x64c3e18070fae64,0xfb464c3e20070fb,0x8078fba3403c9007,0x3ee8c78f6602a3c9,0xf443efa4b0fbc620,0xfbe6403ef1900fc0,0xca8f680363ca00a8,0xf19904fc46203f08,0x2a3f2b0e0fc892c3,0xce6403da80d8fcc0,0xa0fd2c383f424b0f,0xb00d0fd464c3ca80,0xc3cb00a0fd664c3d,0xe02a3f61930fc231,0x8fce3283db80d8f2,0x18a8fd63363f50ca,0x3f730e0fda92c3f6,0x94c3f20ca0fdef44,0xfd23343f28ca0fda,0xa8f3001e3f72530,0xf88d04fe03143dc0,0x2a3f9a4b0fe46203,0xe83143dc80d8f320,0xa8fec3293fa8ca0f,0xc8d04ff03363fb8c],#[0x13fd98a4ff46203f,0xcc383fea4b0ff864,0x100034c3ff8cd0ff,0xa8ee2010400a53,0x3ff8c78f74036401,0xc384021905006620,0xc02a3cd007100a,0xc7500e3143dd80d9,0x530e10123414040,0x343cd80a0ee40104,0x780344058d30eea0,0xa8ee60104060d30f,0xc78f7a0363ce00,0x4060cd901632a40,0xc92c400990501a62,0x8eee012407b0e101,0xc50f7c02a3ce807,0x4038c7900631d3f8,0x6204068d05020332,0x2692c40918c9022,0xd902864c3fa0c71,0xfb0c78fea31c3df8,0x1c40b190502a6403,0x2e64c4040ca0fee3,0x30ff031c3e000d10,0xf00a8ef001240c19,0xe3f88c50f820363c,0x232a4020ca4ff231,0x10286204008d0501,0x98a902c62940a98a,0x40ca4b103063640b,0x1240db0e1034942,0xfe43143e100a8ef2,0x88101c3413fe8c78,0xe24b10326414089,0x123cf80a0f8602a4,0xe63143d000a8ef40,0xa900a3293ff0c78f,0x9988101e3414050c,0x440e24b103664140,0xa03640e80a8f8803,0x103e32a40f0c78f8,0x1905042640410188,0x41230e104692c411,0x3344128ca0f42028,0xf8c0344131930fc2,0xd8f4402a4139930,0x148ca905031e3e38,0x38415a4b10546204,0x5034c40f0cd1058c,0xd104a3283d180a10,0x6993105234c3f08c,0xc4100ca0fc431c41,0x363d200a905434,0x904c32a4108ca0f9,0x24b105a62a4138cd,0x3f18c7105ec38417,0x34c3f20c71044334,0xfca31c4172531056,0x53105834c4120cd0,0xe8070fcc010417a,0x4c4188ca106004c4,0x9203641800a90646,0xb10426404198ca8f],#[0x880a106ac3841a24,0xc4198d3103e31c41,0x403641900a906c64,0x90423403f38c70f9,0x24b106c62a41b8d0,0x41d3d11072c3841c,0x34c4118ca0fd031c,0xfd231c41c2531068,0x53106a34c4120ca0,0xb380d0f4a02841ca,0x2841319310763283,0x7634c4128c70ed60,0xd0f4c02841e19310,0x30d30fd431c3b600,0x43f618d107862841,0x80344139930f9603,0x104e34c3f58c70f9,0x8c70f4e0283b4004,0x4169931076328414,0x94c4158ca0ed2010,0x583283b5004105c,0x7905e94c41a8cd1,0x1e8d08f9a02a3d40,0x4441fa4b107c6204,0x7c64c3f90c71080f,0xa907e64c3f98c710,0x11904f9c03642080,0x43d480a1086c3842,0xe0344221930ef803,0x8efc01c4229930f9,0x18a8fa00363d500a,0x42324b108a636422,0x6343bf807108ec38,0x8c94c3c00071084,0x5310866343c08071,0x208c7100401c423a,0x2a3c2007109064c4,0x923423e880d90900,0x71096f4442530e10,0x198a100a3283c280,0xc403004109494c42,0xc34c4268ca109831,0xfa4036426007909,0x804909a0283d5807,0x42700a8f5801c3b6,0x31d3ee8c50fa6036,0x5a3413f60ca5078,0xd110a0c384278d09,0x50c70f5a028428b,0x1c3c400d10a064c4,0xc01c42219310163,0x30f180343d700a0f,0x60c70fa803442219,0xc3ea80d108a64c40,0xc3283c4807108a64,0xf1401c423253101,0x804908e94c4078ca,0x3eb00a8f5e01e3c6,0x31e4248c7507a314,0xa6634429188109e,0x4b10aa64242a18d5,0x1b8ca10ae93542b2,0x1e3b70048f1c01c4,0xbc3143eb80a8f1e0],#[0x905c3413f68c74f,0x3190507c6204290d,0xa42cbd110b092c42,0x202a3d800a0fb002,0x90a83404298cd0fb,0x80a8f2001e3b7804,0x3f70c74fbe3143d8,0x3424178d05072329,0x9462941f98810ac,0x4b108e64142818a9,0xed00d10b4f4442c2,0x1e42b8d00fb60343,0x640363c880a8ee00,0xa4fc06203ee0108f,0x24b10746353f798,0x8428a4d909693542,0x832842d3d110b2c3,0x10b601c42c253103,0x8d310b601042e18d,0x42f18d10ba31c42e,0x1242f19310b801c,0xc231443000790be,0x8a90c66204310d05,0x3330e10ca92c4321,0x424338d310c00104,0xd26204338c790d00,0xe10d692c43518a90,0x180710daf4443630,0xc43200710d264c43,0x664c43280710d464,0x10d864c43300710d,0x710de62843718a,0x42f80d10de64c437,0x3442d80710e0334,0xc202843898d10c0,0xd10e464c4380c71,0x3180a10e46344310,0x2842e00a10dc02a4,0xca03443200a10e23,0xd10ce03442e80710,0x999310e231c43998,0x843a25010d002843,0xc02843780a90d202,0x10d402843998a10b,0x81010d603443a0d0,0x43a8ca0ece040436,0x3443a8ca0ed0040,0xed60403940040ed2,0x410ec64c43a8d30,0x3b18a0ed80403948,0x283b68100e540104,0xdc03439580410ec6,0xd0ee004c3960070e,0xc8d010f004c43b80,0xc43d8d010f434c43,0xe02843ea5310f834,0x10fe34c43f0d010e,0x8d010f0028440253,0x43c80a10fa94c440,0x34c43f0cd10f6328,0xf40284412531102,0xcd10fe33443e0ca1,0x4119010fa34c4400,0x143b880d10ee0124],#[0xa3414420cd51063,0x110e64144318811,0x980d10f00123b901,0x54448ca91103143b,0x892c445988111433,0xee80343a1804111,0x4111034c4418ca,0x4448d30eea0403a2,0x33443c8070e8a010,0xe8c0104450d31108,0xcd0eec04043d0070,0xbb80d0e8e0104428,0x104458d3110c3283,0xe3343bc0100e900,0x30ef20343a480411,0x69930ef60344460d,0xc4471930ef804044,0x801c447a5310f601,0x10fa01e3be81010f,0x18a911a6203bf00d,0x44824b111e635447,0x94c3c000d0efe040,0x10631c3c100d1120,0xca10fc01c4489931,0x3f807112494c4420,0x1e4428ca0f060404,0x263423c200d11000,0x1112463544898811,0x380d0f0c04044a3d,0x446993111031c3c,0xc64c4448c70f1004,0x1114328440807111,0xca0f12034447a53,0x3a5007112094c446,0x64c44898a0f16034,0xf180403a5807111a,0xa0e9801c4471930,0x4799311246344410,0x283c680d0e9a0104,0x9c01c3c700d11263,0xa112064c3c780d0e,0xa2500f2204c3a780,0x444a8d00f2403444,0x804044a8c70f2603,0xf2a04044b0ca0f2,0xc70f2c04044b993,0x3cb810113064c44b,0x3444c18a112e328,0xf340343cc8100f30,0xd0513231442d80d8,0xcd8101136c3844d0,0x343ce0100ea00103,0x3231c3ce80d11123,0xd11343283cf01011,0x810113632842e00,0x44e193112c3343d,0x604044e8ca0f4404,0x113a34c44b0cd0f4,0xca0f4804044f193,0x3d2810113c62844e,0x40396804113864c,0x13834c44b8c70f4c,0x100e5c01044c18d1,0x3a8ca113a31c3d38],#[0x403d400d113c64c4,0x540403a88070f520,0x48f5604044718d0f,0xe80d8f5803439780,0x943b0c7512a31442,0xe34244f0d0513032,0x1142f4445030e113,0x10114064c44d8c7,0x44f8c70f5e0343d7,0x4c45018a10bc034,0x144340450a4d0f64,0xd11480284518071,0x53802114c64c4528,0x1e45480751500124,0x5804145580a51540,0x515c3294568c511,0x8a4b11606204578d,0x445900a114601045,0xa64c45a013116603,0x116401c452004116,0x193116e04c45b00d,0x459807114a01045c,0x64c45c813116c028,0x16e02845a0071174,0x4116a64c45c80d1,0x5e0ca117634c4538,0x1c45f193117a3344,0x7e33445e0c711520,0x3115401046019311,0xe8c7115601c4608d,0xc4610d3117e32845,0x4334456007118664,0x514400845f193118,0xa517001d453004,0x462010916a04145d,0x31e4600c75176314,0x17c3414618ca5182,0x50918c92c4629881,0x580071190f44463a,0x4c458807118a64c4,0x4402a4648d0118c6,0xb11946204648c791,0x51901198f44465a4,0xa45180d919664046,0xe641467188119a32,0x91a2c3846824b119,0xa4b11a464045200d,0x46a99311a8c38469,0x31c46b193114a034,0x14c03646b993119a,0xcd91aa32a4690ca1,0x6c24b11ae62a46b0,0x2846d3d111b2c384,0xa232846c25311a03,0xa91b294c46a0cd11,0xe0d051b631445380,0x646f24b11ba62046,0x32846f8c5115003,0x91c432a4708ca51c,0x98811c83414718cd,0x47399051cc629472,0x334474b0e11d092c,0x1d894c4758d311d4,0xcd91d431e45480d9],#[0x7799051dc6204768,0x1445500d91e0c384,0xe63414790c751e23,0x411eac3847a18d91,0x580d11ec34c3a900,0x47b8d311da32845,0x631e45600d8ea601,0x11ee33647b0ca91d,0xa4b11d864147c188,0x3aa00491f4c3847c,0x31d46d8c5115a02a,0x1f63324788c791dc,0x8c91f862047c0d05,0x6f8c711fc92c47e9,0x1e4700c711fe64c4,0x264148019011c23,0x311e43284710c712,0x20c7120601048119,0x44830d3120a33448,0xe64c4718c7115c03,0x115e0363aa804920,0x8ca51c831e46e0c5,0x4760d051e632a477,0x62948018a11fe620,0x20e63648118a9202,0xe121294248424b1,0xab0049216c3e4853,0x1e46e8c5116002a3,0xf862047c8d051d03,0xa121892c48419051,0xf0c50eae01247a0c,0xa4780ca51d231e46,0xc62047d0d051ea32,0x121892c48519051f,0x8c7916403645880d,0x487988121c32a486,0x92c4889905220640,0x228328489b0e1224,0xd122a64c4668cd1,0x5a00d922c64c4598,0x2048c0ca922e31e4,0x36c3848d24b12326,0xa122e34c4868cd12,0xc0d3119a33448a0c,0x84670c7123864c48,0xa03648c8d3121e32,0x922a32a4880ca116,0xa4b123862a48b0cd,0x48fb0f923cc3848e,0x31c4888cd119e31c,0x23a94c48d0d311a0,0xd312263344688c71,0x5b00d123c94c48d8,0x2a45b80d924064c4,0x4492c48819012423,0x70e60010491b0e12,0x2193124234c4870c,0xc45c00d8e6201049,0x3404900cd91a431,0x124862a4928d0922,0x3d1124ec3849324b,0x4698c70e64010494,0x94c4910d31224328,0x1a831c399804124c],#[0x53124634c4898ca1,0x8a9931252328493a,0x4c48a0c70e680104,0x6a01049519312523,0xa122a34c46a8c70e,0xc80d11ae63449518,0xc45d00d122c64c45,0xc34c4900ca11ac31,0x123031c39b004122,0x804123864c4948ca,0x48ea53123432839b,0x33448d8ca0e70010,0x17602a48f2531246,0x4b12586204958d09,0x6e8c7125cf44496a,0x4c46f0c7125864c4,0x5e64145e00d925a6,0xd126264c49830e12,0xc007126464c45e80,0x649898a917c0363a,0x8c38499a4b126463,0x125e6343ac807126,0x807126694c3ad007,0x49a25312606343ad,0x64c4768c7117e034,0x26c34246000d926a,0xd1126ec3849a98d9,0x9818a11e032849c3,0x3639c804926e94c4,0x5431d4648c511820,0x923834146b8ca52,0xdb0e127463649c8d,0xc47a0c71278f4449,0x664c47a8c7127464,0x126264c47b0c7127,0xd126264c3ae007,0x49919311ee31c461,0x64c49a98a1186034,0x1f23283ae8071264,0xca0ebc01c499a531,0xaf804926894c47d0,0x1d4958c5118802a3,0x7a62049c8c7926c3,0x927e63549f18d12,0x124d528292c4a019,0x84928ca128693e4a,0x40123b00071288c4,0x118a02a3b08078e7,0x8d051b031d4650c5,0x496188127a34248e,0xf444a2a4b1266641,0x27c33449d18a128c,0x78e7601249f8d01,0x6c8c751963143b10,0x4248f0d0524e3294,0x6e62949698812823,0xb126864149d98a92,0x300d128ef444a2a4,0xe4a10d0118e03446,0x423b180a8e7801,0x51b4629466188119,0x24d525c92c49418d,0x4a330e127893649c,0x94c4860ca128ef44],#[0x29033442f80d128a,0xa129263443000d1,0xa5193129031c4308,0x284a518d10c40344,0xcc0344a48ca10c60,0x7129663443380d10,0x400a129664c4a48c,0x843480a129894043,0x80344a60d0129662,0xfba03443681010d,0xa119233444a8c7,0x3f001011943283ef,0x3283f08101198340,0xfc40344668d0112c,0xd00fc60404670cd0,0x680cd0fc80344678,0x344a69930fcc0404,0xa43344a68ca8fce0,0xd129ef444a724b11,0x725311a63343f400,0x44b8ca0fd40404a,0x3283f601011aa34,0xfda03446b8d0113,0xd30fde04c46c0cd,0x3f800a129e94046d,0x3343f880d11b6328,0x1ba3283f900a11b8,0xd11be3343fa00d1,0xa819051c03343fa8,0x4c4708d00fec0404,0xc43403fb81012a26,0x129033443800d11,0x898d11c83403fc81,0x4728cd0ff40344a,0x80404730d00ff604,0x12a06344738d00ff,0x81011d03343fe80d,0x40001011d43403ff,0x34040081011d6340,0x2a434040101011d8,0xd12a66414a90ca9,0x770cd110c31c4018,0x404438c710080404,0xc0404a999011de3,0x7100e0344aa19010,0x401011e233444c8c,0x4aa99311e434040,0x634044d0ca101204,0x12a832a4aa98a11e,0x8ca129233443880d,0x4448cd101604044d,0x1c4a998d11ec340,0x11631c40680d0ec8,0xd0eca01c47c0cd1,0x7c8cd111831c4070,0x2847d8cd10200344,0x2403447e0ca10220,0xd102803447e8cd10,0xcd102a03447f8c,0x84808d0102c04048,0x434040b81012a262,0x10e40344aa98a120,0xcd10320344a50cd,0x4848cd1034034484],#[0x404ab8d012ac040,0x2b264c4ac0ca103a,0x10121a34040f0101,0x870d012b032840f8,0x3441000d12b464c4,0xb232a41080d121e3,0xb12b462a4880cd12,0x88d010440404ada4,0xc4890cd104603448,0x834041281012b694,0x104c0404ae193122,0x18a122a34044e0ca,0x48b8d010500404ae,0x34044e8ca1052040,0x23233441500d1230,0x10123433441580d1,0x8e0d0113c3284168,0x3441700d12b86284,0xba328418010123a3,0xe7a0104ac99312,0xe8d312b031c41881,0x39f00412bc64c4a,0x234c4a68c7106404,0x10660404af18a12b,0x19312423404ae8ca,0x4910cd10680344ad,0x4039f80712b694c,0x2483404af0ca106c,0xcd106e0344ad1931,0x1c00d0e8001c4928,0x4c4a718a124c3344,0x7404c3a080a12b66,0x129e9344940d310,0x48d010ea32841d81,0x3a100712b864c49,0x434043b0ca107804,0x107a0284ae193125,0xca107c0284958ca,0x4970d01080040496,0x3404210101082040,0x11c334422010125e,0xd0ecc0284988d01,0x998cd11203284230,0x404af99312a431c4,0xbe32a4af99010900,0xd112631c42480d12,0xa0cd109604c49b0c,0x426010127034c44,0xc0404b0190109a04,0x12a831c4b0990109,0xca12c264c4b018a,0x44f8c7109e0344b0,0x344b08ca9272334,0x1403284a58cd10e6,0xd311423344288131,0x9e8ca10a402849e0,0x3449f0ca10a60284,0xaa02849f8cd10a80,0xd10e80344a00ca10,0x18cd12c40344a60c,0xc4a30d010b20404b,0x8040cb231312c894,0x12ca34c4b28cd12c,0xb1312cec4c4b3313],#[0x4b38d312cc0104b3,0xc4c4b425312cc040,0x2c80104b4b1312d2,0xd332c80104b40cd1,0xb381012d03404b48,0x284b280a12d23404,0xd694ccb500d12d40,0x312d4040cb5b1312,0x581012da6284b631,0xc4b70cd32d83344b,0xe0344b698a12dc01,0x12de0104b831312d,0x8cd12e434c4b88ca,0x4b90cd12e6c4c4b8,0xc4c4b998d12e001c,0x2ea94c4b781012e8,0x1012ea3344b700a1,0xb500412e83344b80,0x104bbb1312ec34c4,0xf234c4bc0ca32d40,0x312f03344bd25312,0xb0ca12f8c4c4bda5,0xc4bda5312f23344b,0x664c4bd0cd12d601,0x12ee334cb580712f,0x712ec3404be18d,0x4bb8d012e831c4b6,0x94c4bc0d012e2040,0x2f23404b901012fa,0xc732d801c4bea531,0xbe99312f43404ba8,0x344bd8d012da0284,0xf83404b981012fa6,0xd32dc3284bf01312,0x31312fe34c4b70c,0x4cb28ca12fc0104c,0x4c4c4c099312ca33,0x13026404bf807130,0xa13046404c00d0,0x4bf80a32dc0284bf,0x284c000a32ca028,0x3060104c100a1302,0xd130a64c4c20071,0xc280d13080344c18,0x34cb780432cc0104,0x1094c4c38d3130c3,0xa131294c4c30ca13,0x8007131094c4c38c,0x44c41931312634cb,0xa0344c200d130603,0x13146284c518d130,0x18a13166344c5a53,0x4c618d131a94c4c6,0x6344c7193131a634,0x30c31ccb8807131e,0xc732e401c4c618a1,0xc8253131e6284c38,0x484c824d131c0284,0x2694c4c90101322f,0x31326634cb380713,0x999313166284c9a5,0x84c40ca13186284c,0xa6284c48ca32e602,0x13280404ca0d0131],#[0x10132a6404caa50,0x4cb25313243284cb,0x94cccb8ca132e94c,0x3323284cc9931330,0xcd132e0344cc0ca1,0xcc8cd332e0344cc0,0x404cd313130c0404,0xe801c4cd313130e0,0x133464ccba8c712,0x48d033346344c401,0xc4ce0049336010cc,0xc31dcce80a133a01,0x133e64cccf0ca533,0xc75336034ccfa53,0x4ce01013423294d0,0x6344d198a1344340,0x34631d4ce80d1348,0x53134c3354d28ca5,0xd40c7733a0344d3a,0x404d499313483294,0x503344d18ca133c0,0xd134a328ccf01013,0x30ca134431c4d20c,0x44d48ca133e0344d,0x424d38ca333e03,0x1354634cd08d0934,0x18d33566344d5b13,0x4d1010135ac4c4d6,0x3424d1810b344340,0x35cc4ccd618d3348,0x93335c934cd698d1,0xd8a531360c4c4d79,0x424d9b1313646344,0x50342cbc0c7134a0,0x1368c4ccd618a33,0xc8c712ec01c4d301,0x84daa531368c4ccb,0xec4c4db253136462,0x136c9344d78ca136,0x80d92ee01e4dbb13,0xcbd0c793700424d3,0x620cd48cd936032a,0x36662a4d718a5362,0x50536a92c4da1905,0xdd30e13729424dba,0x4c4de0d01376f444,0x7ac4c4dea531374c,0xd32d231ccdeb1333,0x598a32d031c4de98,0x8cd898a337a64c4d,0x60284d618d335862,0x12f8028cda18d12f,0xca135c6344d698a,0x4df0d0137c340cdc,0x640cdca53137e940,0x380340cdc993137e,0xcd3376940cdd18d1,0xcc00d3380c4ccde0,0x404c501033323344,0x163404d519033143,0x33183404d599033,0x6990331a3404d619,0x4c7010135c6404d,0x26344d80d0135e34],#[0x13646404c7810136,0x8ca1382c4c4d9990,0x4da1901334628cbe,0x94c4e0b131382940,0x3200404da98d1382,0xcd136e6404db1901,0xdd99313726344dc0,0x344de99013260404,0x7c3344ca00d33829,0x7137e6344ca80d13,0x1b0e13843364e10c,0x64e200a13866284e,0xc3354e28c5138803,0x138a3284e3b0e138,0xca138e3344e30cd,0x4e10c713880104e4,0x1c4e40cd1390334,0x3923404e198a138e,0xa13963404e50d01,0xe58cd13940344e48,0x1c4e5007139201c4,0x9601c4e280713880,0x7138e0284e300a13,0x180a139001c4e100,0x44e200a338801c4e,0xa31c4e600d139803,0x338c3284e28ca338,0x8cd338e3284e30cd,0x4e6004139ac3c4e3,0x3404e40ca339031c,0x3963344e70ca139c,0x7139801cce20071,0xe300a139c01cce28,0x1c4e6807338e028c,0x9e0344e780d33900,0x413a03404e780433,0x780413a0334ce500,0x8ce480413a2340ce,0x2334ce580a13a232,0x13a0328ce700a13a,0x733a231c4e8007,0x4e980713a401c4e9,0x1c4e981013a4010,0x3a6034ce900d13a6,0xc713a831c4ea0d03,0xea8d013a801c4ea0,0x2c4eb18813aa31e4,0xac6404ec30e13ae9,0x713b23404eb99013,0xb80a13b201c4ec8c,0xc4ed0d013b03344e,0xa0344ed00713b431,0x13b00404eb00a13a,0x8c513b20344ea007,0x4eea4b13b86204ed,0x404ee01013b6040,0x3be92c4ef18813ba,0x713be6404ef1901,0xee80713bc6404ee0,0x404ef0d013be6404,0xb80284ed80a13be3,0x713c001c4ef00a13,0x8d013c00404f000,0x84f08c713c231c4f],#[0x83144f180d53c400,0x13cc92c4f28cd53c,0x8c513d001e4f3802,0x4f5a4b13d46204f4,0x404f381013c401c,0x3c801c4f180a13d0,0x1013ca0284f48101,0xf581013cc0284f50,0x144f68d013d83404,0xdc6204f68c793d83,0x13dc6404f7a4b13,0x80d013c40104f799,0x44f880d93c601c4f,0x6c384f924b13e031,0x13e46404f300713e,0x413d83404f3804,0x4f500713da3404f4,0x6404f580713dc640,0x3d83404f80c713de,0xd013e201c4f68d01,0xf78d013e43284f70,0x104fa00d13e66344,0xec3404fa80713e80,0x713ee3404fa80413,0xc00213ee31c4fb00,0x84fd24b13f20354f,0x201c4fc00413d002,0x13ea0284fd00713f,0x80a13f801c4fd8d0,0x4fe8d013f80404fa,0x3404fe8c713f601c,0x3f60404fb00413f6,0x713f80104fb8ca1,0xf68ca13fa3404f00,0x1d4f080453e80084,0xfc0364fe80d53ee0,0x41400c384ffa4b13,0xf00413fe3404fd00,0x50018a13fe31c4f,0x201c5010d0140234,0x140601c50100a140,0x80a140a04050200a,0x5030d01406010502,0x31c5038d01408010,0x4103405038ca140c,0xa141001c5048d01,0x80414103405048,0x105048d014100405,0x1434050481014040,0x140a0105050ca14,0x58cd14143405050d,0x450580d141863450,0xa01c4fa004141803,0x941a01e5068d013e,0xa4b141c62050080a,0x5071901420c38507,0x284fb007141e640,0x41e3284fb8071404,0xcd540602a50818d1,0x200a14243405088,0x105088ca14243285,0xcc0104f280413c80,0x714263404fc00413,0xd007142631c4fc80],#[0x50280a13d00284f,0x60104f500413d201,0x142431c50300a93d,0x7140e0285098c7,0x50a007142a34050a,0x2a50a807942c340,0x42e62050b0c79410,0x90142e64050c24b1,0xfd807143234050c1,0x1c50480a143231c4,0x3231c4fe80713f80,0x143401c50c0ca14,0xd010142801050a8d,0x506804143634050,0x401c50d8c7142a04,0x142e64050b0d0143,0xd0143601c50c190,0x50b8d0141c31c50b,0x62850c0d0141e31c,0x4323404f00071420,0xa14323404f08071,0xf700714140284f68,0x1c4f880413de01c4,0xfc0104f980a13e40,0x794000284ff80713,0xd141802850580,0x44f080d13a80104f,0xc03450e810143803,0x143c04050e00a143,0x8cd143e64050e80a,0x510190143801c50f,0x1c5100cd143a01c,0x44032850f990143c,0x413c402850f8d01,0xf180d143a01050e0,0x284f280d13c80284,0x3c0104f400d13ce0,0xa13d40284f480a14,0xf80713da0344f600,0xc4f800a13dc02850,0x60404f880a144001,0x13ea0344fa00a13e,0xa13ee0344fb00d,0x4fd80d13f20344fc,0x284fe80d13f8034,0x44234050001013fc,0xa144201c5110d01,0x1200a14460285110,0x28512810144801c5,0x4c340511804144a0,0x144e3405130ca14,0x400a144e01c5140d,0x5138d0145234051,0xe04051480a144201,0x14440105140d0144,0xd01450040514807,0x5120041454328515,0x105158ca1456340,0x45631c5150d0144a,0xd14586345150d01,0x16988144202a5160,0x40517b0e145c92c5,0x44028517190145a6,0xd545e6345170ca14],#[0x180a14623405180c,0x85180ca146232851,0x431c5190d0144802,0x13b601051280a146,0x8c713ba0104ee004,0x51300a146431c518,0x2a51a0d01466034,0x46a62051a0c7944e,0x90146e93251b24b1,0x1c0d0146c64051a9,0x1c51400a147031c5,0x7203451b0ca14703,0x145202851b8ca14,0xb190146a64051a0d,0x51a0d013aa01051,0xa3405168c713ac01,0x145c31c4eb804146,0x98a13b001c51b0d0,0x4ec8041470340517,0x1c51500a1470340,0x4560284ef80713bc,0xd147402851600a1,0x700a141a03451d8,0x40508010145a3285,0x6033450880d145e3,0xd146233450900d14,0xa00d146433450980,0xc50a80d147834050,0x831c50b00d147831,0x142e02851a0cd147,0xcd143203451a8ca,0x51e0d0143403451c,0x34050d80d13b4010,0x47a02851ea501478,0x90147a01051e80d3,0x1e804147c64051f1,0x3451f0ca147c340d,0x7e01d51f804547c3,0x474803285200c734,0x1190148201d52000,0xcd2080a148001c52,0xe03451f80d348401,0x348003452000d347,0x80d148402852080d,0xd1f0c73484028d20,0x105218041486034,0x48603452180d1486,0xa148801c52200a1,0x5218]],52,((((((((((((((((((((((((((((0x40000c000 <<< 64) ||| 0xc05c2c170a85c1a1) <<< 64) ||| 0x70405c06170c0502) <<< 64) ||| 0xc140a8501e140984) <<< 64) ||| 0x82212080481e1206) <<< 64) ||| 0x8481012018482c0c) <<< 64) ||| 0x88301c0c0683004) <<< 64) ||| 0xc0a82c200b0702c) <<< 64) ||| 0x1a0b0302c1e0a070) <<< 64) ||| 0x281a0a0b01c22070) <<< 64) ||| 0x481c10070301c040) <<< 64) ||| 0x7078141205040140) <<< 64) ||| 0xc050a80420010300) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((((((0x3f <<< 64) ||| 0xf000000000000000) <<< 64) ||| 0x3f0fe000) <<< 64) ||| 0x1f00fc0) <<< 64) ||| 0xf8003f0c) <<< 64) ||| 0xf0000703c0f000f) <<< 64) ||| 0xe0000000000001ff) <<< 64) ||| 0xf0000000000000ff) <<< 64) ||| 0xc00c0000000003ff),((((((((((((((((0x38 <<< 64) ||| 0xe010808020020880) <<< 64) ||| 0x422210448700e211) <<< 64) ||| 0x1082210441900c40) <<< 64) ||| 0x11482200c8087800) <<< 64) ||| 0x11000402008001f) <<< 64) ||| 0x844421080400863) <<< 64) ||| 0x300000c200400839) <<< 64) ||| 0xc800100210004077),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288308809418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288308809418e5) [(0x19ce400,0),(0x210800,1),(0x4,4),(0x19,5),(0x2,6)] [(0x80,6),(0x320,5),(0x40,4),(0x421000,1)]]⟩
def c102 : List (Nat × List Nat × Nat × Nat) := [cutFact d34,cutFact d48,cutFact d67,cutFact d68,cutFact d69,cutFact d72,cutFact d73,cutFact d7,cutFact d74,cutFact d45,cutFact d76,cutFact d77,cutFact d79,cutFact d50,cutFact d80,cutFact d81,cutFact d22,cutFact d5,cutFact d82,cutFact d83,cutFact d84,cutFact d64,cutFact d85,cutFact d87,cutFact d25,cutFact d52,cutFact d6,cutFact d0,cutFact d78,cutFact d88,cutFact d89,cutFact d90,cutFact d71,cutFact d91,cutFact d41,cutFact d42,cutFact d39,cutFact d40,cutFact d32,cutFact d92,cutFact d46,cutFact d47,cutFact d55,cutFact d93,cutFact d2,cutFact d27,cutFact d94,cutFact d95,cutFact d96,cutFact d97,cutFact d98,cutFact d99,cutFact d100,cutFact d101]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r102At0 : treeBlock 0 256 (checkRoot d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r102At256 : treeBlock 256 256 (checkRoot d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r102At512 : treeBlock 512 256 (checkRoot d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r102At768 : treeBlock 768 256 (checkRoot d102 c102) = true := by decide +kernel
theorem r102 : treeBlock 0 1024 (checkRoot d102 c102) = true := (@treeBlock_merge 0 512 512 (checkRoot d102 c102) (@treeBlock_merge 0 256 256 (checkRoot d102 c102) r102At0 r102At256) (@treeBlock_merge 512 256 256 (checkRoot d102 c102) r102At512 r102At768))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At0 : treeBlock 0 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At32 : treeBlock 32 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At64 : treeBlock 64 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At96 : treeBlock 96 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At128 : treeBlock 128 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At160 : treeBlock 160 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At192 : treeBlock 192 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At224 : treeBlock 224 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At256 : treeBlock 256 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At288 : treeBlock 288 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At320 : treeBlock 320 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At352 : treeBlock 352 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At384 : treeBlock 384 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At416 : treeBlock 416 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At448 : treeBlock 448 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At480 : treeBlock 480 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At512 : treeBlock 512 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At544 : treeBlock 544 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At576 : treeBlock 576 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At608 : treeBlock 608 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At640 : treeBlock 640 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At672 : treeBlock 672 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At704 : treeBlock 704 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At736 : treeBlock 736 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At768 : treeBlock 768 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At800 : treeBlock 800 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At832 : treeBlock 832 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At864 : treeBlock 864 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At896 : treeBlock 896 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At928 : treeBlock 928 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At960 : treeBlock 960 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At992 : treeBlock 992 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1024 : treeBlock 1024 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1056 : treeBlock 1056 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1088 : treeBlock 1088 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1120 : treeBlock 1120 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1152 : treeBlock 1152 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1184 : treeBlock 1184 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1216 : treeBlock 1216 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1248 : treeBlock 1248 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1280 : treeBlock 1280 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1312 : treeBlock 1312 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1344 : treeBlock 1344 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1376 : treeBlock 1376 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1408 : treeBlock 1408 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1440 : treeBlock 1440 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1472 : treeBlock 1472 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1504 : treeBlock 1504 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1536 : treeBlock 1536 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1568 : treeBlock 1568 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1600 : treeBlock 1600 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1632 : treeBlock 1632 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1664 : treeBlock 1664 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1696 : treeBlock 1696 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1728 : treeBlock 1728 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1760 : treeBlock 1760 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1792 : treeBlock 1792 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1824 : treeBlock 1824 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1856 : treeBlock 1856 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1888 : treeBlock 1888 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1920 : treeBlock 1920 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1952 : treeBlock 1952 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At1984 : treeBlock 1984 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2016 : treeBlock 2016 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2048 : treeBlock 2048 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2080 : treeBlock 2080 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2112 : treeBlock 2112 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2144 : treeBlock 2144 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2176 : treeBlock 2176 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2208 : treeBlock 2208 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2240 : treeBlock 2240 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2272 : treeBlock 2272 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2304 : treeBlock 2304 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2336 : treeBlock 2336 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2368 : treeBlock 2368 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2400 : treeBlock 2400 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2432 : treeBlock 2432 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2464 : treeBlock 2464 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2496 : treeBlock 2496 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2528 : treeBlock 2528 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2560 : treeBlock 2560 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2592 : treeBlock 2592 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2624 : treeBlock 2624 5 (checkNode d102 c102) = true := by decide +kernel
theorem n102 : treeBlock 0 2629 (checkNode d102 c102) = true := (@treeBlock_merge 0 1312 1317 (checkNode d102 c102) (@treeBlock_merge 0 640 672 (checkNode d102 c102) (@treeBlock_merge 0 320 320 (checkNode d102 c102) (@treeBlock_merge 0 160 160 (checkNode d102 c102) (@treeBlock_merge 0 64 96 (checkNode d102 c102) (@treeBlock_merge 0 32 32 (checkNode d102 c102) n102At0 n102At32) (@treeBlock_merge 64 32 64 (checkNode d102 c102) n102At64 (@treeBlock_merge 96 32 32 (checkNode d102 c102) n102At96 n102At128))) (@treeBlock_merge 160 64 96 (checkNode d102 c102) (@treeBlock_merge 160 32 32 (checkNode d102 c102) n102At160 n102At192) (@treeBlock_merge 224 32 64 (checkNode d102 c102) n102At224 (@treeBlock_merge 256 32 32 (checkNode d102 c102) n102At256 n102At288)))) (@treeBlock_merge 320 160 160 (checkNode d102 c102) (@treeBlock_merge 320 64 96 (checkNode d102 c102) (@treeBlock_merge 320 32 32 (checkNode d102 c102) n102At320 n102At352) (@treeBlock_merge 384 32 64 (checkNode d102 c102) n102At384 (@treeBlock_merge 416 32 32 (checkNode d102 c102) n102At416 n102At448))) (@treeBlock_merge 480 64 96 (checkNode d102 c102) (@treeBlock_merge 480 32 32 (checkNode d102 c102) n102At480 n102At512) (@treeBlock_merge 544 32 64 (checkNode d102 c102) n102At544 (@treeBlock_merge 576 32 32 (checkNode d102 c102) n102At576 n102At608))))) (@treeBlock_merge 640 320 352 (checkNode d102 c102) (@treeBlock_merge 640 160 160 (checkNode d102 c102) (@treeBlock_merge 640 64 96 (checkNode d102 c102) (@treeBlock_merge 640 32 32 (checkNode d102 c102) n102At640 n102At672) (@treeBlock_merge 704 32 64 (checkNode d102 c102) n102At704 (@treeBlock_merge 736 32 32 (checkNode d102 c102) n102At736 n102At768))) (@treeBlock_merge 800 64 96 (checkNode d102 c102) (@treeBlock_merge 800 32 32 (checkNode d102 c102) n102At800 n102At832) (@treeBlock_merge 864 32 64 (checkNode d102 c102) n102At864 (@treeBlock_merge 896 32 32 (checkNode d102 c102) n102At896 n102At928)))) (@treeBlock_merge 960 160 192 (checkNode d102 c102) (@treeBlock_merge 960 64 96 (checkNode d102 c102) (@treeBlock_merge 960 32 32 (checkNode d102 c102) n102At960 n102At992) (@treeBlock_merge 1024 32 64 (checkNode d102 c102) n102At1024 (@treeBlock_merge 1056 32 32 (checkNode d102 c102) n102At1056 n102At1088))) (@treeBlock_merge 1120 96 96 (checkNode d102 c102) (@treeBlock_merge 1120 32 64 (checkNode d102 c102) n102At1120 (@treeBlock_merge 1152 32 32 (checkNode d102 c102) n102At1152 n102At1184)) (@treeBlock_merge 1216 32 64 (checkNode d102 c102) n102At1216 (@treeBlock_merge 1248 32 32 (checkNode d102 c102) n102At1248 n102At1280)))))) (@treeBlock_merge 1312 640 677 (checkNode d102 c102) (@treeBlock_merge 1312 320 320 (checkNode d102 c102) (@treeBlock_merge 1312 160 160 (checkNode d102 c102) (@treeBlock_merge 1312 64 96 (checkNode d102 c102) (@treeBlock_merge 1312 32 32 (checkNode d102 c102) n102At1312 n102At1344) (@treeBlock_merge 1376 32 64 (checkNode d102 c102) n102At1376 (@treeBlock_merge 1408 32 32 (checkNode d102 c102) n102At1408 n102At1440))) (@treeBlock_merge 1472 64 96 (checkNode d102 c102) (@treeBlock_merge 1472 32 32 (checkNode d102 c102) n102At1472 n102At1504) (@treeBlock_merge 1536 32 64 (checkNode d102 c102) n102At1536 (@treeBlock_merge 1568 32 32 (checkNode d102 c102) n102At1568 n102At1600)))) (@treeBlock_merge 1632 160 160 (checkNode d102 c102) (@treeBlock_merge 1632 64 96 (checkNode d102 c102) (@treeBlock_merge 1632 32 32 (checkNode d102 c102) n102At1632 n102At1664) (@treeBlock_merge 1696 32 64 (checkNode d102 c102) n102At1696 (@treeBlock_merge 1728 32 32 (checkNode d102 c102) n102At1728 n102At1760))) (@treeBlock_merge 1792 64 96 (checkNode d102 c102) (@treeBlock_merge 1792 32 32 (checkNode d102 c102) n102At1792 n102At1824) (@treeBlock_merge 1856 32 64 (checkNode d102 c102) n102At1856 (@treeBlock_merge 1888 32 32 (checkNode d102 c102) n102At1888 n102At1920))))) (@treeBlock_merge 1952 320 357 (checkNode d102 c102) (@treeBlock_merge 1952 160 160 (checkNode d102 c102) (@treeBlock_merge 1952 64 96 (checkNode d102 c102) (@treeBlock_merge 1952 32 32 (checkNode d102 c102) n102At1952 n102At1984) (@treeBlock_merge 2016 32 64 (checkNode d102 c102) n102At2016 (@treeBlock_merge 2048 32 32 (checkNode d102 c102) n102At2048 n102At2080))) (@treeBlock_merge 2112 64 96 (checkNode d102 c102) (@treeBlock_merge 2112 32 32 (checkNode d102 c102) n102At2112 n102At2144) (@treeBlock_merge 2176 32 64 (checkNode d102 c102) n102At2176 (@treeBlock_merge 2208 32 32 (checkNode d102 c102) n102At2208 n102At2240)))) (@treeBlock_merge 2272 160 197 (checkNode d102 c102) (@treeBlock_merge 2272 64 96 (checkNode d102 c102) (@treeBlock_merge 2272 32 32 (checkNode d102 c102) n102At2272 n102At2304) (@treeBlock_merge 2336 32 64 (checkNode d102 c102) n102At2336 (@treeBlock_merge 2368 32 32 (checkNode d102 c102) n102At2368 n102At2400))) (@treeBlock_merge 2432 96 101 (checkNode d102 c102) (@treeBlock_merge 2432 32 64 (checkNode d102 c102) n102At2432 (@treeBlock_merge 2464 32 32 (checkNode d102 c102) n102At2464 n102At2496)) (@treeBlock_merge 2528 32 69 (checkNode d102 c102) n102At2528 (@treeBlock_merge 2560 32 37 (checkNode d102 c102) n102At2560 (@treeBlock_merge 2592 32 5 (checkNode d102 c102) n102At2592 n102At2624))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b102 : Lower d102.mask d102.roots (resultWord d102) (d102.fuel+1) :=
  certificateLower d102 c102 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b101) b100) b99) b98) b97) b96) b95) b94) b27) b2) b93) b55) b47) b46) b92) b32) b40) b39) b42) b41) b91) b71) b90) b89) b88) b78) b0) b6) b52) b25) b87) b85) b64) b84) b83) b82) b5) b22) b81) b80) b50) b79) b77) b76) b45) b74) b7) b73) b72) b69) b68) b67) b48) b34) (by decide +kernel) (by decide +kernel) r102 n102

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def target (r c : Fin 5) : Bool := (9706659 : Nat).testBit (5 * r.val + c.val)

def witness : Circuit := ⟨[
    ⟨.or,[0,2]⟩,
    ⟨.or,[1,2]⟩,
    ⟨.and,[10,6]⟩,
    ⟨.or,[12,5]⟩,
    ⟨.and,[11,7]⟩,
    ⟨.or,[14,13]⟩,
    ⟨.not,[3]⟩,
    ⟨.or,[3,4]⟩,
    ⟨.and,[15,16]⟩,
    ⟨.and,[8,17]⟩,
    ⟨.or,[18,19]⟩], 20⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧ Represents target C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

theorem noSmaller : ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 10 ∧ Represents target C := by
  let raw : List (BitVec (5*5)) := [0x1f,0x3e0,0x7c00,0xf8000,0x1f00000,0x108421,0x210842,0x421084,0x842108,0x1084210]
  let goal : BitVec (5*5) := 9706659
  have cert : Lower (fullMask 25) d102.roots goal.toNat 11 := b102
  have rawBound := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) cert
  exact promiseLower raw goal target (by decide +kernel) (by decide +kernel) rawBound (by decide)

end PEqualNP.Outside.V_meta_123648__k11.Certificate

open PEqualNP.Outside.V_meta_123648__k11.Certificate in
theorem PEqualNP.Outside.V_meta_123648__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706659 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨upper, ?_⟩
  intro C fan _ rep
  by_contra! small
  exact noSmaller ⟨C,fan,by omega,rep⟩
