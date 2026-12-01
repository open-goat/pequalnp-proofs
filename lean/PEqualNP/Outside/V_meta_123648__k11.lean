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

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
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
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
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
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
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
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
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
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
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

def checkNode (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) :=
  dagCheckNode d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) d.count
    (nodeStates d) (nodeMoves d) (edgeLinks d) (d.samplePairs,d.sampleWidth) (nodeTags d)

def checkRoot (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) (token : Nat) :=
  let state := rootState d.roots d.fuel token
  !dagAllowedRoot [] state.2.1 ||
    dagLocal d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) state ||
    dagRef d.count (nodeStates d) (nodeMoves d) (edgeLinks d) 0 token state

def descriptorOK (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) : Bool :=
  (d.mask &&& fullMask 25 == d.mask) && (resultWord d &&& d.mask == resultWord d) &&
    (resultWord d != 0) && (resultWord d != d.mask) &&
      (d.roots.all (fun w => w &&& d.mask == w)) && decide d.roots.Nodup &&
      cuts.all (fun c => d.mask &&& c.1 == c.1)

set_option maxRecDepth 100000 in
theorem certificateLower (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat))
    (known : Known cuts) (ok : descriptorOK d cuts = true)
    (sym : d.symmetries.all (dagMoveRecordOK d.mask (resultWord d)) = true)
    (roots : treeBlock 0 (2^d.roots.length) (checkRoot d cuts) = true)
    (nodes : treeBlock 0 d.count (checkNode d cuts) = true) :
    Lower d.mask d.roots (resultWord d) (d.fuel+1) := by
  simp only [descriptorOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mask,goal⟩,nz⟩,nm⟩,stock⟩,nd⟩,sub⟩ := ok
  apply lowerDag (mask := d.mask) (goal := resultWord d) (stock := d.roots) (width := 25)
    (fuel := d.fuel) (count := d.count) (bounds := cuts) (witnesses := [])
    (forest := trail d) (moves := nodeMoves d) (links := edgeLinks d) (tags := nodeTags d)
    (sample := (d.samplePairs,d.sampleWidth)) (chart := none)
    mask goal ⟨nz,nm⟩ _ (dagMovesOfCheck sym) (stockMaskedOfCheck stock) nd _ known _ roots nodes
  · intro c eq; cases eq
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
def d33 : SearchCertificate := ⟨16220655,[15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640],8,1104,11,13,17,5,#[#[0xb80002f80001f800,0x5d80003f80003,0x6d80005f80005e8,0xf80006f00006e800,0x7a80007980006,0x7e80007d80007b8,0x500100f00107f800,0x131000102000101,0xf00249a8014960,0x400218f002015002,0x231000219500219,0x31a80231a0023148,0x6002321802321002,0x24a080249a80249,0x6210024a18024a10,0x300f0037a2002,0x331480331400331,0x4a10033218033210,0x400400f0047a2003,0x402000401500401,0x3148043120043100,0x600431a80431a004,0x432700432680432,0x92800449a8044960,0x480531000501a005,0x600f00600900631,0x3100061a080618a0,0x631a806314806,0x701500732080632,0x3150073100070200,0xa807496007326807,0x84a68074a600749,0x31a8083148083100,0xb00831b80831b008,0x861c0084a000849,0xf0090090096208,0xa00901b00901a009,0x919400918e80918,0x3100091a08091948,0xb00931a809314809,0x949b00932080931,0x900a61c0094a00,0xb00a00f00a00e00a,0xa18e80a18a00a01,0x31000a1a080a1948,0xb00a31a80a31480a,0xa49b00a32080a31,0x1500b00f00b61c0,0x400b02100b02000b,0xb1a100b19500b19,0x31480b31400b3100,0xa80b31a00b31500b,0xb32680b32100b31,0x4a080b49a80b4960,0x100b4a680b4a100b,0xb7a200b62600b62,0x61c00c31b00c7a68,0x900d62080c62000c,0xd18a00d01b00d00,0x19480d18e80d18e0,0xb00d31b00d1a080d,0xe01400e61c00d49,0x31400e31000e0210,0x680e32100e31480e],#[0xe7a200e4a100e32,0x1a00f7a680e7a60,0x600f31480f31000f,0xf7a600f7a200f4a,0xe0100090107a68,0x101002001000f010,0x1018e81018a01002,0x19a8101948101940,0x101a68101a0810,0x1031a81031481031,0x4a10103268103260,0x40117a20104a6010,0x1102001101a01101,0x3120110270110260,0x5011314811314011,0x1131a81131a01131,0x49a8113260113240,0xc01162c0114ac011,0x1301a01200801292,0x31a01301a01300e0,0xa0140140144a0013,0x1419b81419b01418,0x31b8143148143100,0x1761c81461c014,0x190140180080184a,0x1a101919a01900e0,0xa01a32101931a019,0x1b00f01b4a101a19,0x19401b18f81b18a0,0xb81b19b01b19481b,0x1b31081b31001b19,0x61c01b49b01b31b8,0x101c1a101c19a01c,0x1e31a01e31b01d32,0x31001f19501f3210,0xb01f31a81f31501f,0x1f49601f31b81f31,0x32102061c01f49b8,0x48213100214a1020,0x2132102131a82131,0x4a00247a20214a10,0x802a49a0264a1024,0x2c61c02b19a02a00,0x31482c31002c18f0,0xc02c49b02c31b82c,0x2d32102d31a02d61,0x7a202e32102e7a20,0x803218f03149a030,0x3201a03201403200,0xf0333200321a00,0x483318a033014033,0x3319a83319a03319,0x1a10331a08331a00,0x2033314833310033,0x3401a03400e0347a,0x1a60341a003419a0,0x40354a003431a034,0x3518e83518a03501,0x1a003519b0351948,0x351a10351a0835,0x3561c03531483531,0x3210373140377a20,0x3919503931a038,0x3931a83931503931],#[0x7a203949a8394960,0x483b31003b32003a,0x414a003f7a203b31,0x18e84118a04100e0,0x6841496041195841,0x4431a04349a84149,0x1940453200440200,0xa04919a0461a0045,0x4b19b84b01b04b31,0x1a04d00e04d61c0,0x4d32604d31a04d,0x4e18a04e01404e4a,0x31004e1a084e18f0,0xc04e32084e31484e,0x5331a05032004f61,0x3200567a20544a00,0xb05731a0574a0856,0x594a005862085731,0x4a00593200593140,0x605c62605a4a605a,0x5f7a205e4a105e49,0x140604a005f0200,0x601a0060194060,0x610088610040614a,0x1586100e86100e0,0xe86118a06101a861,0x6119a86119586118,0x49686149606131a0,0xa06332006200e062,0x654a006419406431,0x19486518f06518a0,0x6519a865195065,0x6531a86531586531,0x4a00661a00664960,0x6931a069320068,0x6b4a006a32006a4a,0x49606e32006b3140,0x4071020070014070,0x7100e87100987100,0x18a87118a07101a8,0x507119a871195871,0x731a007249607131,0x19407531407319b0,0xa0793150761a0076,0x7f31407b32007a31,0x62607f1a607f0140,0xa08019a08000e080,0x8162608032608031,0x18e08118a08100f0,0x408118f08118e881,0x811a088119488119,0x3208813148813100,0xe08261c0814a0081,0x8218e08201a08200,0x18a0834a60821940,0xb083194883194083,0x833100831a088319,0x62088361c08349b0,0x608432608419a084,0x8519408518e08562,0x4a00864a608549a0,0xb087314887310087,0x8862088761c08749,0x31a08962608831a0],#[0x8a62608949a089,0x8a31a88a31508a31,0x49608a32088a31b0,0x88a61c08a4a088a,0x8c62608b32608b62,0x4a608e62608c4a60,0x609062608f4a008f,0x9149a0916260904a,0x61c0946260914a60,0xc89961c099314097,0x9b01409b7a209a61,0x19b09c00809c0200,0xe89e18a09e31409c,0x9e19a89e19589e18,0x19409f49609e3150,0x60a01a00a01a009f,0xa50140a53140a249,0x1940a518a0a501b0,0x8a519b0a51948a5,0xa561c0a549b0a51a,0x1a0a66208a56200,0xa0a61940a618e0a6,0xa83100a86200a749,0x49b0a83208a83148,0xa0a96208a861c0a8,0xaa7a60a93260a931,0x3210ae49a0ac6260,0xa0b000e0b07a20ae,0xb04960b018e8b018,0x6200b061c0b04a08,0x60b13260b16208b0,0xb26260b231a0b262,0x7a20b561c0b37a60,0x60b70260b701a0b7,0xb80040b84a60b732,0x1a8b80148b800e8,0xe8b818a0b80208b8,0xb831b0b81a08b818,0x140b961c0b83200,0x60b91a60b91940b9,0xba0088ba0040ba4a,0x148ba00e8ba00e0,0xe8ba18a0ba0208ba,0xba1a00ba1948ba18,0x61c0ba3200ba1a08,0x60bb1a60bb00e0bb,0xbd3200bc1a00bc32,0x3260bd19a0bd1940,0xf0be18a0be4a60bd,0xbe1a00be1948be18,0x3208be3100be1a08,0x60bf19a0bf61c0be,0xc04a60bf3260bf1a,0x4a60c03260c01a60,0x60c13260c11a60c1,0xc431a0c43260c34a,0x210c64a60c54a60,0x20c661c0c631b0c6,0xcb0140cb61c0c97a,0x4a60cb1a00cb19a0,0xa0cc0200cc01a0cc,0xcc6260cc1a00cc19,0x18f0cd0140cd7a60,0x48cd1a00cd19e0cd],#[0xce18e0ce7a60cd31,0x1940ce18f0ce18e8,0x48ce19a8ce1948ce,0xce3260ce31a8ce31,0x18e0cf0200cf4a60,0xc0cf19a0cf1940cf,0xd03140d062c0cf4a,0x7a60d13148d17a60,0xa0d331a0d331a0d2,0xd431a8d462c0d349,0x3200d56260d43260,0xd83260d67ac0d5,0xdf19a0de7ac0d84a,0x31a0df1950df0150,0xf0e20040e231a0e0,0xe218a0e200f8e200,0x3108e23100e218f8,0xb0e718e8e43158e2,0xef01b0ee0140ee31,0x19a0f01940f019b0,0xa0f70140f531b0f3,0xf818a8f818a0f819,0x3100f81958f818f8,0xb0f94960f83158f8,0xfa1948fa18a0fa19,0x19b10161c0fa31b0,0xb10761e10419a102,0x1331010b31b10919,0x61c11e31a11531a1,0x612031b12049611f,0x2661c12461c12049,0x1a12c31a12718e1,0xa12d01a12d19a12c,0x3102013001a13019,0x1493100f1310041,0xb13101a93101a131,0x3131013118a13101,0x18a13419a13361c1,0x613431513418e934,0x3618a13661c13449,0x1413c61c13618e9,0x13d19a13c02013c,0x4019413f31a13d02,0x31a14131a1401941,0xf143008943004143,0x4301a94301a14300,0x31014318a14301b1,0xa14819414561c143,0x4849614818e94818,0x31a15b31a15461c1,0xa15e00995e00415e,0x5e19495e18f95e18,0x19a16f1951603109,0xa17131a1701a0170,0x7400917400417431,0x19a97418a17401a9,0x183194176310174,0x9101a19031b1884a,0xe19519419431a1,0x419631a195015195,0x9600f99600919600,0x18f99618a1960149,0x996310196194996,0x9701a19701519731],#[0x32019802019831a1,0xa19b19519b19a19a,0x9e32019c1a019c31,0x91a131099e3101,0x51a719a9a118e9a1,0xac19a9a919a1a819,0x18f1b931a1b23201,0xe1c601a1bd0141bc,0xd10201ce18f1c918,0x1a01d24a01d10141,0x1d60141d64a01d3,0xd831a1d74a01d61a,0x4961d818e9d818a1,0x41da4a01d91941d9,0xdb4a01da3141da19,0x19a9db18f1db18a1,0x61db31a9db3101db,0xde4a01dc1a01dc49,0x4961e14a01df3201,0xe1e40081e400e1e3,0xe918a1e93201e400,0x4961e931a9e93101,0x1eb1a01ea49a9e9,0x53141f41a01f14a,0x4a02114a02063202,0xaa1f00ea1f00421f,0x2218e22018e21f01,0x1a022419a2233102,0x22a310228496225,0x2d01522d00422d31,0x49a22d49622d01aa,0xa22f00e22e49aa2d,0x3031aa3031023049,0x1a023149aa304962,0xb2364a0232620231,0x3900823861c23619,0x62024332023e3142,0xaa4a18a24a00424a,0x4a49a24a49624a19,0x62024c4a024b49aa,0x25461c2504a024d,0x5d3202591a025962,0x2025e01425e19a2,0x25f02025f32025e,0x6232026002026032,0x202684962661a02,0xa26c01a26c320269,0x6d01426d00e26d19,0x426e32026d1a02,0xa26e00ea6e00926e,0x6e18a26e01aa6e01,0x1426f49626e19aa,0x26f1a026f02026f,0x701a027002027032,0x1942731a02723202,0x6275320274320273,0x7949627761c27549,0x1a027f1a027e0202,0xb28532028332027f,0x8549628518a28501,0x32028a1a028a61c2,0xa2a132029e01a29d,0xa20142a26202a101,0x182a70092a74a02],#[0x42a86202a701a2a7,0xad18eaad1a02a919,0x19a2ae1942ae194a,0x42af19a2af1942af,0xb0194ab04a62af31,0x19a2b13192b01a02,0x62b431a2b34a62b2,0xb700e2b70082b74a,0x3262ba4a62b93262,0xa2c231a2bf6202bd,0xcd6262c36262c231,0x19a2cf19a2ce18e2,0x43094962d30042d3,0x1949630918a30900,0x19431b18e31a0143,0xa32400432419431e,0x4918e33849632418,0x1a34d00f34c19a3,0xa35a19a35419a350,0x7219a36100e36019,0x3143a401a39a01a3,0x63a80153a831a3a5,0xbd31a3ba31a3b949,0x1a3d419a3c74963,0xa3d919a3d501a3d5,0xdb3103db0043db19,0x19a3e001a3e04963,0xe40a19440501a400,0xf18e40f32040a18,0x84263204151a04]],#[#[0x356011c806540019,0x5602e2415ca08360,0xc045bc1ea20e2906,0x60c02dd4164509a,0x84883bf41b740d15,0xe8846c421ec10b20,0xc494a246211f208,0x84f84274412d6895,0x54d229c514260a00,0x9442c2415f10ae0c,0xc42e2216c28b3945,0x82f0617708ba885c,0x30e218510c10c5f8,0x42719468c794624c,0x41bd18dc906a223,0x41d550e71c711438,0x1ec30f39478c83be,0x110ff887e0e3e46,0x8090384814440622,0x2905848244412020,0x90ba8848a422120c,0x15088a0444842211,0xb888cc8462222c29,0x8c8f864782239191,0x8928248a52440920,0x95da4a6425111259,0xad84d03266113208,0x884fe327b213b909,0x251a528a194310a0,0x542229f1149b0a48,0x6012ae115684a8d4,0x402b7195914ac425,0x22bd095d88ae8257,0x2c4196184b00657c,0xde596c94b31a58e5,0x641798cbb8a5d252,0x2982c0c0485fc32f,0x1910cc74a6343315,0x9998cbc865643253,0x894d34867b033921,0x84d5c46ae035609a,0xcd7c06b8335a11ac,0xdb066d0436611af9,0xd166e6137019b784,0x870e938419bf94d,0x8736439721ca0ce4,0x75e83aa29d19ce7c,0x8643c019de10edca,0x6b3cf21e688f1cc7,0x43ef19f134f7887a,0x40639fdacfd8a7e4,0x211a0ca1054881a8,0x92216350a0884844,0x2226910fdc87a243,0x2312d16ce8aa6451,0x3e911d8e8e6346d3,0xc8d250a916948152,0x252a88944849c324,0x92f4097a04b73257,0x314698624bf225e8,0x6c29b034d70a643d,0x29c234dd226e053,0x9d004e612728539,0x9d834ea1274093a0],#[0xe614f20a78093bc2,0xc84f50a7a813d029,0x25040a80113f849e,0x50a02840941c2a0a,0xf12868942c4a141,0x20a89014480a2215,0x128a0144c2a26051,0xa8d094604a2c2514,0x8f814782a3a151c0,0x2894902a42351f12,0x814a02a5005270a9,0x54a40a5205290294,0x4b82a56352a0a948,0xcc0a64152f1a9781,0x80a6c05350a99894,0x4a6e2537029b054d,0xa7e253d129d894e4,0x9e654c1aa5855054,0xa155c0aab955544a,0x556312b0895786ab,0x56e12b6855a86aca,0x7c7abc115d08ae04,0x312c7916344b1625,0x12cf896744b2a859,0x2d4896986b4635a1,0xd6016ac2b5605ab0,0x7056b42b5815ac02,0x96c84b6215af12d,0x56f86b7445b622da,0x7304b9615ca0ae0a,0x440ba015cf0ae705,0x40ba205d102e8817,0xba205d102e88174,0xba635d112e881744,0xb895d91aec057584,0x215e80af3097942b,0x5ef0af6897a86bd,0x5f302f8897c02be0,0xf30af9817cc0be60,0x502fa817d40be815,0x2fb057d80bea15f,0x2fc017e00bee15f7,0xfd097e42bf015f80,0xa57f86bfa15fc0a,0x898486c1c460a230,0x58746c324617130a,0x8b46c56262913102,0xc82c6216300b1801,0x2c6e16341b19858,0x8c7a363c0b1c8d8e,0xc8a16440b2201900,0x9626481b23859182,0xc064e0327019342c,0x164f0327819382c9,0x6530329059404c9e,0x5303298194c0ca60,0x40b298594c0ca606,0x32b899544caa065,0xb2c859640cb20659,0x2e8996c4cb6065a0,0x20d9884cc0265f0b,0x8d9ac4cd036670b3,0x99ec4cf036704336,0xa150d04367f1b3e8],#[0x502d2236900b468d,0xcd3006970b4a89a,0x2d40269f0b4f05a6,0xd4826a30b5181a88,0x5a26ab135489a986,0x416b10b5805abc2d,0x6b50b5a05acc2d6,0x6b70b5b05ad80d6c,0xbb0b5d05ae42d701,0xf235f05af42d7816,0x136385b144d8626b,0xb6681b302d9426c8,0x680db3c2d9c16cd0,0xb01b580daa16d313,0x81b5c0dae06d60b6,0x1b5c0dae06d7036b,0xb704db616d7236b8,0x8c8dc226e00b6f09,0xc0dd416e8137385b,0xcddc06ec137585ba,0xdee56f5137a05bb8,0x40700137f09bf04,0x827091b8215c084e,0x27120b8885c386e1,0x717138b05c542e26,0x1c0b8d85c682e321,0x2039009c784e3a17,0x139321c904e44272,0xb9985cc44e60172e,0x9d81ce82e6a57340,0xf09cf80e7a173b13,0x1d084e802740039,0xdd182e8a17440ba2,0xd3c8e9a274a1ba38,0x500ea8075403a985,0x2eb6175a0baa19d,0x8ec0275f0bae89d7,0xee6576e2bb321d88,0x377e13be09de08,0x8378c43c509e0cef,0x179903cc05e5c2f2,0x79e1bce09e684f32,0xa713d305e904f423,0x313d889ea8ef5217,0x1bdc11edc2f6a27b,0x3e291f086f7e37bc,0xe981f482f9a57c92,0xb09f542fa817d30b,0x5f680fb217d80be,0x5f782fba17db13ed,0xf884fc217e00bef8,0xa02fce17e60bf209,0x4fdc27ea23f485f,0x4fea17f40bf909fc,0xffc57fa23fc09fd8,0x1648081c028e00c4,0x218142c081203c30,0x281e140e0a068503,0x8251c118a0883040,0x2f1c15160a050500,0x8241b860d4506438,0x241f8a0f83078283,0xc2486120308a3841,0x27821383096384a0],#[0x98614830a4084f1c,0x615010a80854042,0x215810ac08550c2a,0x15810ac0856042b0,0x5810ac0856042b02,0x810ac0856042b021,0x10ac0856042b0215,0xac0856042b02158,0xac0856042b021581,0xc0856042b0215810,0x856042b0215810a,0x856042b0215810ac,0x56042b0215810ac0,0x6042b0215810ac08,0x42c8215870ac085,0x42d8216830b21859,0x2d8216c10b6085b0,0xe0216c30b6085b04,0x8a17450ba085c0c2,0xa19410c62861142f,0x1b010d428671c328,0xc810d8686c043602,0x10e618720c39021,0x50ea28740c3a021d,0xf6287b043c8a1dc,0xfa087d043e821f41,0xa187d043e821f410,0x87f0c3f061f810f,0x8800440022001100,0x8004400220011000,0x44002200110008,0x440862003100088,0x4420620c31041882,0x440221c310a28850,0x4862241110188804,0x862341116288a0c4,0x2244311e288e0c46,0x24c5124189204490,0x5c112e08960c4a86,0x11300898044b862,0x11300898044c0226,0x1300898044c02260,0x3408990c4c062601,0x4089a044d0226811,0x89a044d02268113,0x89a044d022681134,0x9b044d8226c11341,0xb044d8226c113608,0x44d8226c1136089,0x44d8226c1136089b,0x4d8226c1136089b0,0xe022701136189b04,0x62701138089c044,0x2278113c089d0c4e,0x27c113c189e044f0,0x80313e189f044f82,0x314238a10450822,0x114c08a50c528229,0x14c08a6045302298,0x5018a70c53062981,0x208a90454822a411,0x8ab0455062a4315,0x8af0c57822ac9156,0xb20458862c031600],#[0x20c59022c8116408,0xc5a062cc316608b,0x45b022d8116c08b5,0x5b022d8116c08b60,0xc8a2dc516c18b604,0x822f0317808bb0c5,0x6304318208bd245e,0x318318828c30c610,0x30519428c90c638a,0x11a008d004670a3,0x11a218d00c680234,0x1a618d20c6902348,0xac18d6046a863503,0x228d80c6b8635c11,0x8db046d8236c11b,0x8db046d8236c11b6,0xdc046e0237011b61,0xf046f0637431b818,0xc6f8a37c11be08d,0x4720238c31c418e1,0x730639811cc08e41,0x4863a031d008e70c,0xa3b011d618ea0c7,0x23c011de18ee0c76,0x3c011e008f004780,0xc011e008f0047802,0xc31e418f10c78063,0x11e808f4047a023c,0x1e808f4047a023d0,0xe808f4047a023d01,0x808f4047a023d011,0x8f4047a023d011e,0x8f4047a023d011e8,0xf4047a023d011e80,0x4047a023d011e808,0x47a023d011e808f,0x47a023d011e808f4,0x11e808f40]],#[#[0x81bc0040be00003f,0x600607f00203bc00,0x505f00282f401017,0x7401c1b600c0bf80,0x140df00906f00403,0x7740483b601c1d60,0x2c1e70140ef8080,0xf780c07b00603d4,0x783f40381f601a,0x403c0200ff80f07f,0xe01302000900a804,0x98cd204865502231,0x6a02a92c01431040,0x1700f40b25040592,0xca006463c03002a0,0x3862001b19500d0,0x31a80f18d0074c52,0x84c8604064201f,0x894102349a81124b,0x1013250c09528404,0xa403c050f4402762,0x2802a3104148c780,0x1598d00b0c520566,0xc8605a64282c31ac,0x82f621017a5080b8,0xa00c403c060f44,0xc068040033015019,0x31954190ca20c463,0x900d4c4106833483,0x7063403731481b18,0x20c1c19000e4c6a0,0xecc9a07464c8393,0x93503d49601e1938,0x1fc9420f928207c,0x4c4108032804001a,0x284231a82118a410,0x28c5011003c08601,0x5208e6200461a082,0x4a32002498d4120c,0x1001300540966410,0x9a33484c1950268,0x32682798a8138c41,0x414926a0a292c050,0x894d0534a6429250,0xa82b18a4154c400a,0x64c6e0b063605731,0x3805b4a002d24d81,0x2f00481758820b8c,0x6c0c003405f00f0,0x6318e8310c50184,0xd041946520c8328,0xa0d0629067310033,0xb32083518d81a4c6,0xe01b52800d893606,0xe001c06f00903730,0x8a03900d81c403c0,0x1d46520e831d0731,0x62907731003b0d04,0x83d18d81e4c6a0f0,0x58700f893607b320,0x7f01503f00781f,0x10ca020408410004,0x4010834208319504,0x8731484318a0214c],#[0x8d4224c6811062a0,0x11864d08b3210451,0x4a084724d4235258,0x824529a12094208f,0x8f44093626049310,0xb04b18d8255e9a12,0x6188012ec3889649,0x3609a00904cb1042,0x4e8c702706281360,0x68213e32909e18e8,0xa249b05098d8280,0x8108290050146c38,0x114a3428a419a052,0x831485398a0298c4,0xa2a0c6b14e6340a,0x569420aa32685499,0xa60563d122ad8841,0x2bc06815cf4d0ad7,0x6290b03104578ca0,0x5925322c4c6a162,0x1e98166f448b2626,0xc0b600905abd342d,0xc81002e003c16e01,0x3a1763140ba02105,0xbe19485e8ca02f06,0xd3430068217e3350,0x1866290c23100608,0x3268629930310c6a,0x32129818e9420c6,0x60340ca014064bd1,0x7066813033008019,0x306691943280ce02,0x4e8cd1a64658d023,0x6818a033cc4919c3,0xc681a462a0d13148,0x8d332006a18d434c,0x1930354c911a8641,0x11ae9410d749a86b,0x97ac06cb1603612b,0xd036c0201b52588d,0xbc0340dd00e06e00,0x9070250037cc681,0x3840511bc01e8dc0,0x3370e319b0710c50,0x87318a4394c401c8,0x18701ce6370e031a,0x80e201a074b0e43a,0x28ca03940691c432,0x681cc0400df01447,0xeb00807525023806,0xcd03b40381d80280,0x1e06340ef1a10770,0x19a07580403c4c84,0x83b00241e69420f2,0xc31f0f518a07a007,0xb07c0ca43dc6501e,0xecc401f43370f919,0x360fd31b87e18843,0x7680703fd8701fc9,0xc8420234210019a0,0x10331b07a8c70408,0x78414c84208634,0x420031e0f718e077,0x8315083988041865],#[0xdc428c6c21263510,0x1a93710c49608598,0x940790c704398702,0x43cc842086280f81,0x31c0ef00f0882508,0x888988040463c1f2,0xc84226635112314,0x81167a208aa50845,0x798d0414c501f432,0x5022263610731408,0x174a008919083c00,0x4d0424c682309421,0x2066200f318f08ba,0x49a08818a4428c50,0x4086501e2028119,0x93411332008598d,0x408ca4d03f865023,0x6802021c6340ff19,0x1e11c61c08d8cd04,0x8f98a4478c4023a3,0x87024293612031b8,0x12331a48d8c70489,0x1908495e88248642,0x24ef449264a1093,0x131449218d0490c5,0x804a463c25093492,0x4a62912231408e18,0x849298d6488c682,0x4b006825602812a0,0x1212e3200968d00,0x9800a04bc03d256,0xc66826432913118a,0x11351a009a0cd44c,0xc18804dc68426c34,0x38274f4413931489,0x3d19a09e00d04ec0,0x8d04fc69827c3401,0x2580121414a00a01,0x1449e007a4c0039,0x451063a286314142,0xc33612e19a8a28ca,0x10a40d0451c68028,0x2cc522946201491a,0x4414c61c0a098d45,0xa180d04c403829af,0xc5128632893118e0,0x14f3214a718d0538,0x18d2510668288040,0x827a01e9503200a8,0x119549f0c7a4cc63,0xd454cc542a462015,0xac9351554960aa18,0x2009900a055de882,0x4d065125a31c1450,0x6401503144970cd2,0x9f80784d40382b0,0xc63d26a31c14701a,0x91593104a38ca24f,0xdbd12568c6a2b462,0x502900401360140a,0x3700e4a40cd24d86,0xca24dc6382920341,0x29432814a01a4a48,0x3204a918d0548c51],#[0x52c080280028159,0x464c9543204a08cd,0x9d00a05712802b,0x3466927432814d02,0x1c9573200ab98d25,0xaf8c745786282ba0,0x25a2c292c1601958,0x15e0140b1a4d4589,0x18d057c0692bc31c,0x2cc6401650200b2,0x919a0b40d0059c65,0xd059c0382ca01016,0xcc01216a3140b518,0x9b8b48c505ac06c2,0x5a00382dac3816c1,0x63416f01a0b70070,0xb925005c4c982e0,0x6282e602896f00f,0x1761a08ba8c785d,0x918d45e0c522ee62,0x682f4c381793208b,0x7b3204ba0ca05d00,0x8d25d46682ea0401,0x2ec04097c3200be1,0x1940bb80d25d8668,0x5e00802e0028977,0xa94017c3144b90cd,0x40bf3d105ecc402f,0xc46502f204017101,0x4117f3204bc8cd25,0xc118d8604c683009,0x2803026281836208,0x1863200c298a0611,0x2530608c5030e940,0x30a6281896260c4,0x63150c218a45fcc4,0x62925831062b18,0x66291803100c525,0xa10c498d461cc683,0x634080318f4418b4,0x32818f0140c72500,0xc92500644680320,0x4038328011193004,0x51970158cb007465,0xd0c7466462833003,0x6833833519b1958c,0x9f4968cf24b0674c,0xa0684c8034001c1,0x3280341a231a0c98,0x90d2250068c650,0x68005432a02818f,0xe3291a618f0d28c5,0xd48cd46a065434,0xb0c6a35662b1aa31,0x1c19601a0d6a4b06,0xd7a5006b86803463,0x65033003418d0080,0x1990140d7a5006b8,0x706c0c8034a31c,0x36263419a01a0c8,0x13140d38ca06c928,0x706d12803666401b,0x6c6401b53140d40c,0x940ce00d06440383],#[0x6c92803666341a91,0x1e18e0090da98a0,0xd080a8674050324,0xc66a34831d1a218a,0xa1b43148d818806b,0xba4b06c8c6a36c62,0x5036e9401ad1940d,0xba0040dc81006e00,0xd46f003a3760131,0x37e3151be18a0de8,0x3150e08cd4700656,0x871068038692c1c2,0x40101c63140e28cd,0xe0dc004071c65037,0x2068038e31c1bc00,0x1c1b90080e498a87,0xe518d072065037a0,0xc503966401ca3140,0x1cb31a0e20070730,0x18a071805038401c,0x839a0281c300e0e6,0xe0e7b13073869,0x30748c683a23341d,0xaa01e1d46260e999,0x8e8eb8c707586283,0x7686503b231e1d81,0x6201dc1a08ed8ca4,0xef9904778c523ba,0x80383c2c381e04a0,0x81e418e0f180d078,0x680487992983ca32,0x503ce3141e201b0e,0xea19b0f48ca47a06,0x4d87b0c403d63411,0x3dec411ee61c0f6a,0x19a0ea8100740038,0x7c98983e264c1f0,0x83281f318e0f180d,0xa0fb25307d52683e,0xdd2803ce31c1d601,0x361e401b0eb80d07,0xfc98a47e0c403e63,0x8823f6c381fa49b0,0x1fd31a0ec01007f1,0x98d07640803fcc4c,0xc402c4c20049a0ff,0x501b0ed00d074403,0xd87c063c3d031c1e,0x6292023100fa0c,0x1b10218d480cc544,0x81d25840c6412053,0xc4120961c1042504,0xf48ca076c080414,0x189841664c1fd314,0xc20d4a60f50c7083,0xe010073803841cc4,0x984166341eb1940e,0x23140ee80d08318,0x10074805041e94c2,0x4006341ff3140ef0,0x31a108b130841280,0x849298420934204,0x8934205314109b13,0x410b313085529842],#[0xc46503be0401d301,0x4c2124a010318d07,0xfa8cd07b4650422c,0x3c4289341fa3140,0x1e001a0ea00a873c,0xcd87c86543cc036,0x43fc6291f73100fb,0xc32090698d8804c5,0xd884d26a41e92c20,0x2ec382114a090aa4,0x1a0fd98a07b86504,0x7bc65042ec4c2093,0x64020a31a0fe18a0,0x10c18a085928041c,0xde88434c3921961c,0x21d02010e00a086,0x18a087c66c43c01,0x3a44231421e01511,0x2419a9118cac8886,0xca089925844a62a2,0x4380102281a01138,0x4961148d0089c638,0x8a063843a01022a,0x2822b3141148ca,0xe11598a089463844,0xb406c45802822618,0x2922f1941170c508,0x190d048c466c4603,0x880468c3823349b1,0xa2d01411b31048d5,0x8ca08e063846e034,0x45c01c23a49a11c,0x801b11db1028b865,0x828e466d45e32823,0x7c64123d31491e18,0x2092030e08fd26c4,0x908c694603342416,0x1c2447a61219930,0x122b1328c4650462,0xcc51464334232014,0x4a3319452198d090,0x324d28fcc5147433,0x5146833423401412,0x3501452018d0900c,0x8a48ecc4146a3342,0x48e642a4431a9221,0x19a11b00a0921e88,0x2904c68482628a36,0x431424900e122990,0x92624b092c63a49,0x3d88049cc3824d4a,0x1c24a01412831049,0x28a530944c994943,0xc684960342526265,0x2557a612a313094c,0x30e2950c524a2620,0x949c32824e01a12b,0xf01a52b313095929,0xa4948c4149e32824,0xaef44a5531a92a98,0x1a5280ca09400684,0x968c984b204c2580,0x1d25c00412da530,0x92f80d49780524ba],#[0x863a4c2314260020,0x26431b1318d0498,0x380a09998704ca64,0x984d234c26819413,0x6c00893580209a92,0xa49b803a4da01c2,0x4e23142700209378,0x1a01398ca49c863a,0x9d8c804ea341274,0x234c27800e13bb0e,0xa12e00409e8c984f,0xf0c804f634026b01,0x3427d19413601009,0x4025309fcc984fc3,0x6c4da0342670091,0x28218f1408c509e0,0x8d04a10680506329,0x50e641286310142,0xe02012e8070a2187,0x30a246684fa31c26,0x1894c28b3261450d,0x2012f00709600205,0xa246504fc31c26f0,0x94c28e3261468d30,0x1480d3097c03851e,0x402052494c291326,0x8270020130007096,0x80d00a3466851432,0x6851894c27f32614,0x933261408c709c40,0x8d09c80804d001c2,0x4e60402954a614a1,0x4a614a18a0a0c650,0x89d00684b4012296,0x631429702113c80d,0x49458c74a106384f,0xfc68252233528e19,0x4429961c14c18d89,0x3a81009a4038534f,0x3852a94c2851941,0x25b00914c1930990,0xd09a803c4ca01c,0xa4f831427a01b13b,0x219a9478ca4a0063,0xa4a4cc4051834129,0x36c3829532094b18,0x261440ca09980385,0xa7005053694c2993,0x94c29e1a014e8cd0,0x1508100a8006853e,0x18985463402a219a,0x8a9c00e152bd30a9,0x40cf0a9c63c54c02,0x985546292a91a015,0xac18e55080d0aade,0xca0ab863c55a31d2,0x5623352b01949578,0x32615998d4ac8c52,0xad808056a94c2b4,0x23342b819415b8c7,0x415db160ae92b057,0xf5e995786342bc31,0x402b70211560100a,0x5f18a6adc6855583],#[0x9857ef4cabe31a9,0x2c031a5568d30ab4,0x130a9c081580640,0x955c34caa719a157,0x249a5609900b04c6,0x60b0d8b15849402c,0x700422af020561bd,0xa15510cd2a746385,0xb10c6a584629ab91,0x4c2c66261629930,0x16018a2ac4698560,0x80590f582c7320,0xc2c93265540cd0aa,0x480d0a8c05053c01,0x69552328a9e18e15,0xb20261550102a8c6,0x8d0b04c5156634c2,0x594940ac43201611,0x1a015a0100b2deb0,0x2b14c6858a628ab4,0x40422b502014f80a,0x555d8d0aa9066857,0x20c6b58c6342c331,0x402a501a565a4d6b,0x528d02aac6685560,0x66857e6282bd3125,0x2cd01556618a0b30,0x98d0b38655598328,0x85a0634acc014167,0x31416780a0b3003,0x7cb4803c5a20082d,0xa602bad201516980,0x8fd678c74b506295,0xb5465659e3292d51,0x62b2d731096b1882,0x56ba4b6b592585b0,0x803959a0122d100e,0xcad301416c8c76b4,0xc8cdab3c0505a801,0x385b46362d031a16,0xda31456a80a2b380,0xd2b5c0515ac0282,0x5b6028ad01941680,0x19b16d8040b7006c,0xb786505b80102dd,0xa3282de19b16f8cd,0x417018d8b7c6685b,0x886685c20282e019,0x152e318a1708048b,0x730cacb9463e5c83,0x2585d062b2e73101,0x2ea19b1710c78ba5,0x98d8bb06525d6314,0x85d43282ee61c176,0x41941758ca8b8c63,0xa0bb06685cc3282e,0xde3362db0081748c,0x941780cd0b700205,0xbc58785e03342ef1,0x31e2f331b1790cd8,0x16e8070bd0c405e4,0xc545ce31c2ef18e,0xc2f33141740c70bd,0xc70ba86385d231],#[0x385ea6342de00e17,0xf53141780c70b7c0,0x8d0bb46385ec6342,0x5ea6342ee18e17b1,0x31b17c24b0bdd870,0xbed8705f492c2f9,0x6202f718f17c98a,0xe17e30e0becc525f,0xf8c685f86342fd18,0x342ff01a17e8ca0b,0x810cd0c040686003,0x386020282ff00e1,0x30301a18100a0c00,0x74c14010608040,0x860e02930600f580,0xa01b18480d4c2006,0xe0c30c4061631430,0xfe01030500e186b0,0x91870cd2c000515,0xc4063a61e3143030,0xc3831249618898a8,0x1870ca0c1c050626,0x62861001c304009,0x831661c18a8c74c5,0x58070c2803861202,0x6862833430f19418,0xd01418a8d00c406,0xd0c5c0506263343,0x63233431802058b8,0x19418d0102c64c50,0xc5c020636634b19,0x1031c19458b804,0xa18e8ca0c6805063,0x7066963202831e31,0x1c31f31a18e8d00c,0x8f0d00c6c0506320,0x2264000831f3141,0x32200f5810074c84,0x80d2c88054604029,0x864a03632401a991,0xb194d8d8c74c9862,0xe2c9d25864e62031,0x4001cb0500819430,0x81948ca0c840506,0xc0805160e01cb010,0x1cb060081948c72,0x58d004ac20021644,0xc63a65431432300e,0x832c49618f0ca4ca,0x200a2c2403865ac3,0x3864a01cb0a00819,0x1b0141950cd0c980,0x70c7cc68656340b,0x658334b270145860,0x1a19400a2c34038,0x2c7063865c634329,0xc628b1118e5890c7,0xe1870072c4c63865,0xa8638654028b0e18,0x2832b01a18e8072c,0x8b0070cbcc6963c3,0x65162c31c32d01a1,0xb1f19418f80d2cb4,0x804ccc001065e640],#[0xe664314b3100f998,0x231019a0ca4ccc63,0x42cd0c5266a621b3,0x6201c33619519800,0xe5990070cd86396,0xcdc66966801c3350,0x340b3719459b98a0,0x59b80a0ce4c68670,0xc03867002833a31a,0x833a31419c80a0cd,0xe80d4cf002467600,0x5367231d33e18a19,0x4031019f8cd4ce46,0xa0cec03968092c3,0x67a02834119419e0,0x18e59c80a0cf8038,0x2ce0038674634341,0x2034b4001419f80a,0x59d0ca0ce806868,0xcc6c6846343424a,0x343433141a118a0d,0xa20070d14c686880,0x65068a33434531a1,0x3480151a38070d18,0x8048d28010692634,0x869a02934c00f9a5,0x1949a78c7cd3862,0x40d48c426a262035,0xa80343530151a380,0xe1a40040d54c686,0xd5cc806ac0403530,0x6343560151aa0070,0x1ac0cd0d280206aa,0x386b4634359195,0x35b1a01ac8c70d3,0xd8ca8d340386b864,0x2268c00835a31a1a,0x550149ab807cd240,0xca4d7063e6b03143,0x6bc62135d3101ad0,0xe1ae98d0d44038,0x4d7c0246bc640352,0xc01c36119a9b00c7,0xe1a480a0d1c05068,0x7c05469602834a00,0x3536319a1b10ca8d,0xa680a0d100206c83,0x5069c01c3631941,0x3653201b10c70d80,0xca8d840546a0028,0x6a80283653151b2,0x631a1ac0070d5405,0xa0d6805068a01c36,0xcc63436318e1b318,0x141b38c78d98c686,0xda40686d00123680,0x31e36a18e1b48070,0x1b58c78da40206d4,0x806d6340367008,0x36d0141b60070db,0x78d00db40206dc94,0x806de3283704a01b,0x703201b70070dc12,0x500dc86806e20283],#[0x6ea31437431a1b9a,0x1941bba4b0dd863a,0xde86506f2940378,0x201237c4a01bd98a,0xf1bd8c74df46286e,0xc406fe33537e18,0x1c3824961c098d4e,0xc22500e0c6806f03,0x6387089403831941,0x37a18e1c29900df4,0x70e192806f6328,0xc70c94037f1941b9,0x918e9ba0c50dcc03,0x80e1066a6f831e37,0xe92c38631a9c298,0xa01c10ca0ddc6387,0xe2402071001c3874,0x2838b3201c50070,0x1c500a0e20020712,0x62871002a38b014,0xc38e31a9c69880e3,0x88d00e4126a71e92,0x506d80103924a01c,0x8f1941c60c70e446,0x40e486687203283,0x72634037101a1b68,0xe1c98ca0dc8068,0xe240506e603436e,0x831c38a0141ca18a,0x41ba00a0e2c05072,0x506506ec03437501,0x3437901a1bc00d0e,0xbe00d0dec0686f40,0xc806fc03437d0141,0x36f00e1cb2500e54,0x98d0e4c6386fe034,0x871a31c3800141ca,0xf18e1c70c70e0406,0xd0e58c6872031c38,0x803439118e1c180,0xa01c280a0e486387,0xe180686e00283974,0x9403953141cba4d0,0x1cb18a0e5d28072e,0x806a73201d398004,0x39c18e1cd8c70e6,0xc0078e7063c73601,0x5073c33439d3101c,0x9a0151cf8d00e640,0x4b0e7c65473c31c3,0x73a31439b00e1d02,0x3101d09880e8066a,0xe8868074231c3a2,0xa0353a40151d1802,0xa9d3a4d0e9925874,0x8c03875201c3a849,0x203a90151d524d0e,0xd6a4b0eb0c6a7566,0x88075e3403ae49a9,0x3b14a01d20070ec1,0xa0ebc65074a028,0x874e0283ad1941d3,0x219b1d80ca4ea862,0xa0ea0050766c383b],#[0x680103b119a1d70c,0x145d48072ed00387,0xed005076a6283b40,0x3283aa00e1da8c72,0x1db1902eac639754,0x405076c628bac194,0xbae1945d68ca0ed,0x80cd2ebc65076ec4,0x5076201c3b731a5d,0xb21941d90072ec46,0x22ecc680766034b,0x7743353b918a1dc0,0x4965dd18d6ee4c40,0xef526a7789343bb,0xec403be4a01dc004,0xe1e02502ee403877,0xf003877601cbba00,0x2c3bf18e9df0c50e,0xde8070f058707809,0x88177c31c3be0141,0x3c231a1df80d0f09,0x8d02f04668782040,0x7860283c43201e1,0x60141e28cd0f1005,0x70f20c8078e0403c,0x946403c90201e300,0xe1e61900f2c0807,0xf2c0687920283c70,0x83cd1a01e41900,0x9e600a4f2803a78a,0x925879a3143c801a,0x3cf0201e71900f3,0x81900f3c0387a064,0x687a20343d01a01e,0xd40141e98070f486,0x20f58c807aa3403,0x7b201d3d80091eb8,0x18a1ed80d4f68068,0xf792587ba3353dc,0x403df0141e9804,0x81f11900f846807c,0x8c0807be01c3d400,0x1c3e53201f20d00f,0xea8d00f8c0507c00,0x6807ae0103e23201,0x3e83201f38ca0f98,0x9900f9c6387b201c,0x27b40103d10041f4,0x501a9f20074f8402,0x70fad8707d492c3d,0xa40083e83201ed80,0x1a9f28074f580227,0xfa463a7cc3143e20,0x1c3ec4961f40cd4,0x1f61900fa86807bc,0x40507da0103ed020,0x43d20141e28040f4,0xa00d0fb86807a603,0x687e06403ef1a01e,0xef1941f70c70f540,0xa0fc06507ac0343,0x7e26403d801a1eb8,0x151ed00a0f64068,0x4fcc6287e40363ed],#[0xac383f44961f88cd,0x41ed80d0f3c0207e,0x740687e63403dc01,0x103f41a01f88d00f,0xfb0d00f7c06878c0,0x6878e0103f73201,0x3e101a1f70d00f80,0x70fb86807ec328,0x7ee3283e201a1e4,0xf1a01f180d0f2402,0xd0f0c0207ee6403e,0xde3403f618e1f200,0x1a1e50070f100207,0xfdc6807e031c3e50,0x283cc00e1e58040,0x1e80070f9c0687cc,0x80207d20343e801a,0x83eb0201fa0c70fc,0xc00d0f380387ea62,0x507f001c3f93201f,0xfb6201fd00d0fe46,0xd0ff52807f80283,0x7fa0343fa0141fe0,0x181ff0048fec068,0x10058808000343ff,0xe0284021941ff00a,0xe5fc004100c6807f,0x405080431c40000,0x28405194a020c750,0x40ca101c66880c3,0x29881462840919a2,0x40a18edfe00a102d,0x18c9034680818329,0x881e33440618e207,0x4a62078ca101c63,0xd102865081031c41,0x1832840918e20898,0x8e2092531044c508,0x2c63d7fa02840d1,0x10412314a080ca5,0x60a00a1050038826,0xc06982a94c415326,0x44164a620a00d104,0xa80d105cc9982803,0x5182a03441719420,0x1831420c31010586,0xd010100818306344,0x80c04041931a6028,0x2020100d301c680,0x1068c69812340408,0x463440a02020db13,0xa205810107189983,0x30081838934c1b31,0x3640d01a60d18a10,0xb8cdafe463882c0,0x68081e04041c314e,0x40301a6080d0303c,0x8d01044081806328,0x834634c1a314608,0xc31a20d98a304868,0xd107866883a31c41,0x3a31c41e00f20f8c,0x420e807107c63c8,0x8525883c0294200],#[0x1c41f19a2100049,0x211002307c03983c,0x805084892c42318a,0xc42200821180a108,0x28c7109405084801,0x3884c31c42501a61,0x2701a2138ca30940,0xca309403884c31c4,0x84e01c4250082140,0x19a21300710a0638,0x709c022852008428,0x462042a18a213807,0x421480a10ad25985,0x9c03885201042a01,0x1cc230082140ca30,0x1580730900218540,0x63985031c4280142,0x42c00e2160c710b0,0x790b403c85a334,0x85e01e42f01a217,0x18f2180cd10b802,0xd10c403c86233443,0x6203442d0082188c,0x82190c790c86688,0xc866886433442f0,0x3344330082198071,0x21980710d0638868,0x403886a03443400e,0x443501421a80410d,0xb00710d803886c03,0x1087063443731421,0x3a49621c80a90dc0,0x710dc0388700284,0x87403443900e21c0,0x421e18d10ecc68,0x30f0c4087831443b,0x801c43b00821ea4b,0xe21f0cd10f405187,0xf806887c33443e00,0x3444001a21f80d10,0x2000710fc0208823,0x1088433444100e2,0x44431022100a510c,0xd110c06888a92c,0x888c03444401a221,0x600e21f80d111c66,0xd111c03887e03444,0x8c01044719a22000,0x1a22080411000688,0x1146388880104470,0x2844001421f80a1,0x2218071108050882,0x802088c02844501a,0xc44801a22380a10f,0x48c7112465089001,0x5089664044a18e22,0x4a18e2258ca11286,0xc7113468089831c4,0x89c64044b18e2250,0x1422700a3138038,0x3124668892034c4e,0xe010c4b19a6250cd,0x8227804113c05089,0x44f00]],52,((((((((((((((((((((((((((((0xb0482a120 <<< 64) ||| 0x304804120a81c200) <<< 64) ||| 0x70781c06070b0142) <<< 64) ||| 0xa050881420050181) <<< 64) ||| 0x404050b004220107) <<< 64) ||| 0x80410010b0002a00) <<< 64) ||| 0x88002000040000c) <<< 64) ||| 0xb05c2a170405c) <<< 64) ||| 0x6170b0502a14078) <<< 64) ||| 0x502212080481e120) <<< 64) ||| 0x404806120b01c220) <<< 64) ||| 0x70401c0c070101c1) <<< 64) ||| 0xe05040140c050a80) <<< 64) ||| 0x4200103004060101) <<< 64) ||| 0x41e00018000400),((((((((((((0xfe <<< 64) ||| 0xf00000f1f00) <<< 64) ||| 0xf0000000f8000) <<< 64) ||| 0x3c000000f800fc) <<< 64) ||| 0x3f0e00707f000000) <<< 64) ||| 0x1f00000ffc00000f) <<< 64) ||| 0xf000003ff00000ff),((((((((((((0xc8c230cc <<< 64) ||| 0x808001084230322) <<< 64) ||| 0x1290a728890c8096) <<< 64) ||| 0xc501544811e00200) <<< 64) ||| 0x80024040406318c0) <<< 64) ||| 0x3c44442000432023) <<< 64) ||| 0x320110c00101081b),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92308804418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xc5a92308804418e5) [(0x948000,0),(0x210000,1),(0x4,4),(0x9,5),(0x2,6)] [(0x80,6),(0x120,5),(0x40,4),(0x420000,1)]]⟩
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
theorem n33At1024 : treeBlock 1024 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At1056 : treeBlock 1056 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At1088 : treeBlock 1088 16 (checkNode d33 c33) = true := by decide +kernel
theorem n33 : treeBlock 0 1104 (checkNode d33 c33) = true := (@treeBlock_merge 0 544 560 (checkNode d33 c33) (@treeBlock_merge 0 256 288 (checkNode d33 c33) (@treeBlock_merge 0 128 128 (checkNode d33 c33) (@treeBlock_merge 0 64 64 (checkNode d33 c33) (@treeBlock_merge 0 32 32 (checkNode d33 c33) n33At0 n33At32) (@treeBlock_merge 64 32 32 (checkNode d33 c33) n33At64 n33At96)) (@treeBlock_merge 128 64 64 (checkNode d33 c33) (@treeBlock_merge 128 32 32 (checkNode d33 c33) n33At128 n33At160) (@treeBlock_merge 192 32 32 (checkNode d33 c33) n33At192 n33At224))) (@treeBlock_merge 256 128 160 (checkNode d33 c33) (@treeBlock_merge 256 64 64 (checkNode d33 c33) (@treeBlock_merge 256 32 32 (checkNode d33 c33) n33At256 n33At288) (@treeBlock_merge 320 32 32 (checkNode d33 c33) n33At320 n33At352)) (@treeBlock_merge 384 64 96 (checkNode d33 c33) (@treeBlock_merge 384 32 32 (checkNode d33 c33) n33At384 n33At416) (@treeBlock_merge 448 32 64 (checkNode d33 c33) n33At448 (@treeBlock_merge 480 32 32 (checkNode d33 c33) n33At480 n33At512))))) (@treeBlock_merge 544 256 304 (checkNode d33 c33) (@treeBlock_merge 544 128 128 (checkNode d33 c33) (@treeBlock_merge 544 64 64 (checkNode d33 c33) (@treeBlock_merge 544 32 32 (checkNode d33 c33) n33At544 n33At576) (@treeBlock_merge 608 32 32 (checkNode d33 c33) n33At608 n33At640)) (@treeBlock_merge 672 64 64 (checkNode d33 c33) (@treeBlock_merge 672 32 32 (checkNode d33 c33) n33At672 n33At704) (@treeBlock_merge 736 32 32 (checkNode d33 c33) n33At736 n33At768))) (@treeBlock_merge 800 128 176 (checkNode d33 c33) (@treeBlock_merge 800 64 64 (checkNode d33 c33) (@treeBlock_merge 800 32 32 (checkNode d33 c33) n33At800 n33At832) (@treeBlock_merge 864 32 32 (checkNode d33 c33) n33At864 n33At896)) (@treeBlock_merge 928 64 112 (checkNode d33 c33) (@treeBlock_merge 928 32 32 (checkNode d33 c33) n33At928 n33At960) (@treeBlock_merge 992 32 80 (checkNode d33 c33) n33At992 (@treeBlock_merge 1024 32 48 (checkNode d33 c33) n33At1024 (@treeBlock_merge 1056 32 16 (checkNode d33 c33) n33At1056 n33At1088)))))))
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
def d66 : SearchCertificate := ⟨16235535,[15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640],8,1081,11,13,16,5,#[#[0x780002f80001f800,0x3f80003b80003,0x5f00005e80005d8,0xe80006d80005f800,0x6f80006f00006,0x770000768000758,0xa800079800077800,0x7b80007b00007,0x7f00007e80007d8,0x400202000107f800,0x232100231a00219,0x7a20026210024a10,0x40030140037a2802,0x332100331a00319,0x7a20036210034a10,0xa0043140047a2803,0x44a100432100431,0x7a28047a20046210,0x4005020005014005,0x532000531a00519,0x9280053270053260,0x832000701a006,0xa4a600902000932,0x4a000a49b00a31b0,0x80a61c80a61c00a,0xb01b00b01a00b62,0x61c00b49b00b31b0,0x400c00e00c61c80b,0xc31b00c01b00c01,0x61c80c61c00c49b0,0x400d02100d02000d,0xd1a100d19a00d19,0x32100d31a00d3140,0x600d62100d4a100d,0xd7a280d7a200d62,0x49b00e31b00e7a68,0xc80e61c00e4a000e,0xf00e00f62080e61,0x49b00f31b00f01b0,0xe01061c80f61c00f,0x1019401001b01000,0x4a001049b01031b0,0x401161c81061c010,0x1119401102101101,0x3140111a101119a0,0x101132101131a011,0x116260116210114a,0x31b0127a68117a20,0xc81261c01249b012,0x1362081262001261,0x31b01301b01300e0,0xc81361c01349b013,0x1401b01400e01461,0x49b01431b0141940,0x401561c81461c014,0x1519401502101501,0x3140151a101519a0,0x101532101531a015,0x157a20156210154a,0x1a0167a68157a60,0x20166260164a6016,0x177a68167a60167a,0x2001701401700e0,0x2017326017021017],#[0x1801401800e0187a,0x19a0180210180200,0x6018621018326018,0x190140197a201862,0x2601902001901a0,0xa019194019027019,0x191a60191a001919,0x31a0193140191a70,0xc019326019320019,0x197ac01962c0194a,0x19b01b00f01b92c0,0x481b31081b31001b,0x1b49b01b31b81b31,0x31501c61c81b61c0,0xb81c49601c31b01c,0x1d61c81c61c01c49,0x49b01d32101d31b0,0x201d61c01d4a101d,0x2249b01e49a01e7a,0x19b02219402200f0,0xb02231b822310022,0x2361c82261c02249,0x31002319b02300f0,0xb02331b823314823,0x2461c82361c02349,0x31b0243150240150,0xc02449b824496024,0x2531b02561c82461,0x4a102549b0253210,0xa0267a202561c025,0x2a31002a49b02649,0x31b82a31482a3108,0xc82a61c02a49b02a,0x2b31502b01502b61,0x49b82b49602b31b0,0xb02c61c82b61c02b,0x2c49b02c32102c31,0x7a202c61c02c4a10,0xf03149b02d49a02d,0x311a003119a03100,0x3148313100311a10,0x3200e0327a2031,0x337a20321a10321a,0x1a10331a003300f0,0xa833314833310033,0x343150347a203331,0x7a203449a8344960,0xb03531b03501b035,0x367a203561c03549,0x31503e31403e7a20,0x83e4a003e32003e,0x404960404a083f4a,0x4a10437a60424968,0x68444960447a2043,0x4531504519504549,0x31404661c0454960,0xa84a18a04a315046,0x4a19584a18e84a18,0x49604a31504a19a8,0x504b18f04b49684a,0x4b31084b31004b19,0x49684b49604b3158,0x504c19b04c19504c,0x4c49604c31b04c31],#[0x31504d31404d61c0,0x405118e05101b051,0x5161c0514a005119,0x1405200e05261c8,0x405218e05201a052,0x5361c0524a605219,0x31005319b05300f0,0x5349b053314853,0x5462085361c0534a,0x31505419b0540150,0xc05449605431b054,0x5518e05562085461,0x61c0554a60551940,0xc85661c05649b056,0x5731505762085661,0x4a085749605731b0,0x85761c85761c057,0x596260584a605862,0x6260594a605949a0,0x5c61c85b61c05b,0x5f31405f32005d02,0x4a005f32005f3150,0xb0614a08604a085f,0x6149686149606101,0x7a606361c06149b8,0xa0657a20644a1064,0x6519a86519586518,0x4968654960653150,0x406619b066195066,0x6649606631506631,0x31506731406761c0,0x586b18e86b18a06b,0x6b31506b19a86b19,0x49686b49606b31a0,0xb06c19506c00e06c,0x6c31b06c31506c19,0x61c06c49606c3200,0x6d19506d18f06d,0x6d31a86d31586d31,0x31406e49686d4960,0x606f32006e31506e,0x7049607019b07049,0x61c07049b8704968,0x407301b07300f073,0x7331007319b07319,0x62087361c07349b0,0xa07401407400e074,0x7419407418e07401,0xf0754a607449a0,0x487531007519b075,0x754a007549b07531,0x19b07662087561c0,0x87661c07631b076,0x7719407718e07762,0x61c07849b0784a60,0xb079315079620878,0x794a087949607931,0x4a607a62087961c0,0x607b49a07b62607a,0x7d32107d62607b4a,0x3140807a207d61c0,0x8814a0880315080,0x8461c0847a60834a,0x3150867a208561c8],#[0x5087496886496086,0x8731408719b08719,0x61c0874960873150,0xa08c315088314088,0x8c18e88c18a88c18,0x49608c31508c1958,0x508d00e08d49688c,0x8d31508d19b08d19,0x61c08d49608d31b0,0x8e19508e18f08e,0x8e31a88e31588e31,0x31408f49688e4960,0xb09349609031508f,0x9319b09319409301,0x62009361c09349b0,0x409400e094620893,0x9418e09401a09401,0xf09549a0941940,0x489531009519b095,0x9561c09549b09531,0x19b0966208956200,0x9661c09631b096,0x9718e09762089662,0x3148983100981940,0xc09849b098320898,0x9931509962089861,0x4a089949609931b0,0x609a62089961c099,0x9e7a609d49a09b62,0x61c0a07a209e3210,0xc0a16208a06200a0,0xa24a10a20210a261,0x7a20a47a20a261c0,0x8a618e8a618a0a6,0xa861c0a761c0a61a,0x1a60a961c0a81a00,0xe8ac18a0ac61c0aa,0xac1a08ac1948ac18,0x61c0ac4a00ac49b0,0x48ad3100ad18f0ad,0xae61c0ad49b0ad31,0x4a00ae1a00ae0140,0x60af0140af61c0ae,0xb01950b04a60af1a,0x4960b03150b01a00,0xb0b161c0b04a08b0,0xb31a10b361c0b149,0x7a20b361c0b34a10,0xb519a0b50140b5,0xb600e0b64a60b51a,0x6260b61a00b619a0,0x40b700e0b77a60b6,0xb87a60b71a00b701,0x1940b818e0b801a0,0xb94a60b83260b8,0xb91940b918e0b902,0x62c0b94ac0b919a0,0x60ba4a60ba1a00ba,0xbc7a60bb1a00bb62,0x210bd7a60bc1a00,0xa0bd1940bd18e0bd,0xbd4a60bd3260bd19,0x1940be18e0be6260,0xc0be4ac0be19a0be],#[0xc03260c07a60bf62,0x3260c16260c049a8,0xb0c73270c54a60c1,0xc71940c718a0c701,0x61c0c719b0c71948,0x48c818e8c818a0c8,0xc831b0c83150c819,0x3140ca61c0c84960,0xb0d061c0cb31b0cb,0xd73140d63100d131,0x1b0de0140de31a0,0xf8df18a0df19b0de,0xdf3100df1958df18,0x4968df4960df3158,0x50e01948e018a0e0,0xe04960e031b0e031,0x1b0e631a0e161c0,0xa0e749b0e619b0e6,0xe71948e718e8e718,0x4960e731b0e73150,0xb0ee31b0e961c0e7,0xf53100f031b0ef19,0x4960fd31a0f63140,0xc0ff31b0ff3140fe,0x531b10561c10461,0x31410b49610761c1,0x11301a11331a10c,0x1418a11419411302,0x49611431511418e9,0xe91518a11561c114,0x1a01a11a61c11518,0x18e91a18a11a01b1,0xc11b61c11a19491a,0x1f19411e02011e61,0x19491f18e91f18a1,0xa12531a12261c11f,0x3232013031412a31,0x31413b31513a31b1,0xe14331014218e13c,0x4419a94419514418,0x19514a18a14a4961,0x14c18a14b49614a,0x5919415218e15131,0x32015900e1590081,0x695a49615a496159,0x5b31015b18f15b49,0x49695b49615b31a9,0xa15e49695c49615c,0x6132015f49a15e19,0x32016100e1610081,0x6164496163496162,0x674a016619416649,0x3201684a01673201,0xe16e01a16c49616b,0x734a01714a016f18,0x49617649617501a1,0x17e19a178496177,0x9032018e31a18a4a,0x18e1a218e1a131b1,0x51aa19a1a918f1a9,0xae3101ad3201ab19,0x3101ae1959ae0151,0x61ae3159ae3109ae,0xb100f1b10091b149],#[0x18e9b118a1b10151,0x61b13101b119a9b1,0xb31a01b218e1b249,0x1b1b61a01b31941,0x61b631b1b63101b6,0xba1951b961c1b649,0x3201bc19a9ba18a1,0xe1ca0141c93149c4,0xcb3101cb18a1cb00,0x49a9cb4961cb31a9,0x41d131a1cd4a01cc,0xd30081d33201d131,0x3141d43201d300e1,0x1d93201d94a01d8,0xdd19b1dd3201da4a,0x4a01e061c1dd4961,0x1f94a01eb4a01e1,0x33141fe3149fd32,0x18f20b18e20418e2,0x520d18e20c31020b,0xf49620d31020d19,0xf2120092123102,0xea1218a212015212,0x1231021219aa1218,0x19421418e2134962,0x621919a219195219,0x1d32021c31021b49,0x31022400e2234962,0xaa2449622431aa24,0x2819b2284a022549,0x822c31422a61c2,0x23031422d00e22c,0x334a02324a023162,0x61c23619b2366202,0xc23b19b23b4a0238,0x4562024332024061,0x61c2516202493202,0x426332026249625e,0x6701b2674a026319,0x61c26749626731b2,0xa26e00f26e194269,0x6e31026e18f26e01,0x49626f49626e31aa,0x627031b27001b270,0x7502027261c27049,0x18f2764a027518e2,0x277496276310276,0x8201a28131a27d32,0x4a028501a2853202,0x28b01a28b01a28a,0x93314a901a029062,0x1429300e2930082,0x62954a6293326293,0xa00082a03262964a,0x3262a00142a000e2,0x4aa21a02a24a62a0,0xa31a02a34a02a231,0x1a12a64992a33202,0x42b23262a94a62a8,0xb50142b300e2b362,0x152c71942ba4962,0xa2ca0142c83102c7,0xdc0142d819a2d118,0xe2f300e2f21942],#[0xeafd008afd0042fd,0x41943004962fd00,0x31031e19430700e3,0x432131032031031f,0x2831432331432101,0x19434119432a3143,0xeb4e49634a01534a,0x6019a35800e35418,0x1a38f00e38f1943,0x43bd31039a19a393,0xc331a3c20083c219,0x3103c318a3c30093,0xa3ce1943c919a3c4,0xe61a03e03203df19,0x3123e71a03e73203,0x43ef18e3ef3133ee,0x800e4021a03ef19,0xe40a18e40918e4,0x842818c42701441c,0x2901a42800e42800,0x843219a42918e4,0x14432]],#[#[0x428034703210019,0x721070106080527,0x86607a607620741,0xc860bc60a0e0927,0x10a60fe60e4d0d48,0x14a613e6124d1167,0x18c918c016921569,0x1c041b841aa719e6,0x1e281d281cc31c82,0x21a5212420281f28,0x2407232722a42243,0x26a2262425a424e6,0x28a82824274726e3,0x2b632ae42a2629a4,0x2c602c602c602bc5,0x2d032c652c602c60,0x2e262de22dc12d63,0x30032fa32f242ee2,0x3187308830613060,0x342233a433243266,0x3669358734c63463,0x3a0a392738853788,0x3cc83c633bc53b44,0x40053f463e863dc6,0x41e241c1410640a3,0x446343a642e64226,0x45c84582456144c5,0x496548c547c846c8,0x4c084b654b034a08,0x4fa54f054de94d07,0x52a5520550e95045,0x55a754e653e85345,0x5741574056e35683,0x5886582357a45762,0x5a625a4159a55943,0x5d645c685b875aa7,0x5f475ec45e825de5,0x62c4620660e96026,0x65e3656464496348,0x684667a566e66645,0x6a03698469616903,0x6b416ac46aa16a62,0x6c236bc36ba16b62,0x6e836e046d656c87,0x70e770836fe56ee8,0x738472e5726471c5,0x7604756574a67405,0x788577c676e77683,0x7ba47ae67a077927,0x7e867de57d077c27,0x80a6806280417f48,0x822181e281c18163,0x82a1828182618241,0x82e182c182c082c0,0x83a1838183428302,0x844883e383c183c0,0x86e1868386238547,0x87c8876387228701,0x8982892388e288c1,0x8a0189e189c189c0,0x8ae18aa28a628a22,0x8b638b418b218b01,0x8ca08c628c228bc3,0x8d038ce18cc18ca1],#[0x8dc08d828d808d61,0x8e218e208de28dc1,0x8ec18ec08e638e41,0x8f408f218f018ee1,0x8f638f418f408f40,0x9102910090848fc6,0x928291c691a19143,0x9366930392e192c1,0x9503948494429421,0x95a195a095819561,0x95e295c195c095c0,0x96c0966396419621,0x970196e196e096c1,0x9740974097409721,0x9781976197609741,0x97e097e097c197a1,0x9821980197e197e0,0x990098e198c19844,0x99a1994399409902,0x9a429a219a0199c2,0x9ac19aa19a819a80,0x9b009b009b009ae1,0x9c069ba39b249b01,0x9e419d869d239cc3,0x9f029ec29e639e60,0xa042a0029fa39f43,0xa0c5a0c0a0a1a081,0xa1e1a1c1a1a1a162,0xa241a240a221a201,0xa322a2e2a2a2a262,0xa3e2a3e0a3e0a364,0xa461a441a421a420,0xa4e1a4a2a4a0a481,0xa560a560a522a501,0xa622a5c3a5a1a562,0xa6c0a6a1a6a0a662,0xa720a701a6e1a6c1,0xa720a720a720a720,0xa740a740a721a720,0xa740a740a740a740,0xa781a761a741a740,0xa7c0a7c0a7c0a7a1,0xa842a821a7e2a7c1,0xa9c1a8c8a882a880,0xab83ab23aa28a9e2,0xad02ac27ac01abe1,0xae22adc3ad82ad42,0xaf21af20aec3ae63,0xaf81af61af41af40,0xb063b022b001afa3,0xb147b121b101b0c2,0xb281b280b242b221,0xb323b320b2e2b2a2,0xb422b3e2b3c1b382,0xb4e0b4c1b482b461,0xb601b5e1b507b4e1,0xb662b660b641b621,0xb721b701b6c2b6a1,0xb741b740b740b740,0xb7c2b7a1b781b761,0xb880b880b823b801,0xb901b8e1b8c1b882,0xb961b941b921b920,0xb9c0b9a1b981b980],#[0xb9c1b9c0b9c0b9c0,0xba40ba21ba01b9e1,0xba62ba41ba40ba40,0xbb62bb41bac4baa1,0xbd02bc08bbe1bba2,0xbdc1bda1bd81bd42,0xbea2be81be04bde1,0xc021bfc3bf44bee3,0xc081c061c041c040,0xc161c160c141c0a5,0xc220c201c1c2c182,0xc2c2c2a1c262c222,0xc361c341c321c301,0xc441c3a5c3a0c381,0xc482c480c480c461,0xc540c502c4e1c4c1,0xc5a1c581c561c541,0xc5e1c5e0c5c1c5c0,0xc6a3c681c642c602,0xc7a3c743c702c700,0xc820c820c801c800,0xc820c820c820c820,0xc840c840c840c821,0xc861c841c840c840,0xc8a2c881c880c880,0xc906c900c900c8e1,0xca01ca00c9e1c9c1,0xcae2ca26ca20ca20,0xcc21cc01cba3cb24,0xcd64cca6cc43cc40,0xcea0ce81ce23cde2,0xcf81cf23cec3cea1,0xd021d001cfe1cfa2,0xd0a1d0a0d062d041,0xd102d0e1d0e0d0c1,0xd1a0d1a0d181d142,0xd205d200d1e1d1a2,0xd342d302d2c2d2a1,0xd401d400d3c2d382,0xd480d480d461d422,0xd5c4d544d521d485,0xd721d6c3d682d642,0xd802d7c2d782d742,0xd8c3d882d842d840,0xda02d9c2d944d921,0xda81da80da42da40,0xdb02dac2dac0daa1,0xdb40db40db40db40,0xdb80db61db41db40,0xdb82db80db80db80,0xdc40dc21dbe2dbc1,0xdca0dca0dc62dc41,0xdce0dcc1dca1dca0,0xdce1dce0dce0dce0,0xdd40dd40dd21dd01,0xdda0dda0dd62dd41,0xddc0dda1dda0dda0,0xddc0ddc0ddc0ddc0,0xddc0ddc0ddc0ddc0,0xddc0ddc0ddc0ddc0,0xdde1ddc1ddc0ddc0,0xde60de41de40de02,0xde61de60de60de60,0xdf01df00de84de80],#[0xdfa1dfa0df62df22,0xe063e041e002dfc2,0xe160e122e101e0c2,0xe160e160e160e160,0xe160e160e160e160,0xe160e160e160e160,0xe160e160e160e160,0xe181e161e160e160,0xe262e260e1c5e1a1,0xe2a0e2a0e2a0e2a0,0xe323e2e2e2e0e2a2,0xe3e0e3e0e3e0e383,0xe3e0e3e0e3e0e3e0,0xe3e0e3e0e3e0e3e0,0xe3e0e3e0e3e0e3e0,0xe3e0e3e0e3e0e3e0,0xe420e401e3e1e3e0,0xe440e440e440e421,0xe480e442e440e440,0xe4c0e482e480e480,0xe4e1e4c1e4c0e4c0,0xe520e520e520e501,0xe580e580e561e522,0xe580e580e580e580,0xe5c0e5a1e5a0e581,0xe5e0e5e0e5c1e5c0,0xe640e640e602e5e1,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe640e640e640e640,0xe642e640e640e640,0xe682e680e680e680,0xe700e700e700e6c2,0xe761e722e701e700,0xe7c0e7a1e781e780,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe7c0e7c0e7c0e7c0,0xe800e7e1e7c1e7c0,0xe844e802e800e800,0xe981e942e921e8c3,0xea00e9e1e9c1e9a1,0xea42ea02ea00ea00,0xeae2eae0eac1ea82,0xeb60eb60eb60eb22,0xeb60eb60eb60eb60,0xeb61eb60eb60eb60,0xebe1ebc1eba1eb81,0xec42ec21ec20ec01,0xecc0ecc0eca1ec81,0xed25ece2ece0ecc1,0xee00ede1edc1edc0,0xee00ee00ee00ee00,0xee00ee00ee00ee00,0xee00ee00ee00ee00],#[0xee21ee01ee00ee00,0xee81ee61ee41ee40,0xef02eee1eec1eea1,0xefc1efa1ef81ef42,0xefe0efe0efe0efe0,0xefe0efe0efe0efe0,0xefe0efe0efe0efe0,0xf040f021f001efe1,0xf061f060f041f040,0xf081f080f080f080,0xf1c2f182f123f0a4,0xf240f240f240f202,0xf281f242f240f240,0xf301f2e1f2c1f2a1,0xf320f320]],#[#[0x406f00205f00003f,0xbb00807f00607700,0xe0be00c0bd00a0,0x40dd0120db0100bf,0xeb0180df0160de01,0x1e0ee01c0ed01a0,0x40f50220f30200ef,0xfb0280f70260f602,0x2e0fe02c0fd02a0,0x43280320400300ff,0x4203864203663403,0x3ef4403cc4203a9,0x4328042028040f45,0x4204864204663404,0x4ef4404cc4204a9,0x4634052628050f45,0x4205894205664205,0x5ef4505cf4405ac,0x4328062040060028,0x4c06864006663406,0x6f25006c64e06a6,0x4640072640070034,0x3607894c07604007,0x7e94007c93607a6,0x4c41082c39080c38,0x3608803608603408,0x8ec3808c93608a6,0x402809201c090c39,0x3609863609603609,0x9ec3909cc3809a9,0x43280a20420a0040,0x280a83420a63340a,0xae6420ac6340aa6,0x4c4c0b2c420b0942,0x4d0b8f450b6f440b,0xbe9360bc6360baf,0x4c390c2c380c0940,0x360c801c0c6c410c,0xce9360cc6360ca0,0x401c0d2c390d0c38,0x360d83280d60360d,0xde9400dc9360da6,0x40280e2c390e0c38,0x340e83280e60420e,0xee6280ec3420ea3,0x49420f26420f0634,0x440f8c4c0f6c420f,0xfe6360fcf4d0faf,0x4c39102c38100936,0x1c108c41106c4010,0x10e63610c03610a0,0x4c39112c38110936,0x2811803611601c11,0x11e93611c63611a3,0x4028122c39120c38,0x3412832812604212,0x12e62812c34212a3,0x4942132642130634,0x4c138f44136c4213,0x13e03413cf4d13af,0x4f44142c4c14094c,0x1c148f4d146f4c14,0x14e04014c02814a0,0x4f4415264c150042],#[0x4015802815601c15,0x15e33415c04215a0,0x4c4c162c4216064c,0x34168028166f4416,0x16e04c16c04016a0,0x433417232817004e,0x4e17834c17634017,0x17e63417c62817a3,0x495818264c180640,0x58188f58186c5818,0x18e33618c01e18b2,0x4629192621190620,0x3819893619663719,0x19e62a19cc3919ac,0x49371a292c1a0636,0x1c1a8c391a6c381a,0x1ac6421aa63618e3,0x2c381b09421ae936,0x361a06281b4f441b,0x1b89361b69341aa6,0x69341ae636198328,0x3419a3281b89361b,0x1a863419c3281a66,0xc3281ba01e1b264c,0x371c06201be3361b,0x1c6c381c49361c26,0xc3361ca01e1c8c39,0x371d06291ce6201c,0x1d6c381d49361d26,0xa02a1bc01c1d8c39,0x2c1de6361dc62a1d,0x1e4c381e29371e09,0xc31c1be01c1e6c39,0x361ea6421e86361c,0x1f0c381ee9421ec9,0x86361de6281f2f44,0x281f69361f49341e,0x1ec6361d43281c40,0x60281f69361f4934,0x281e46341d63281c,0x1e66341d83281c80,0xa6211f86201f064c,0x361fe6371fc6291f,0x204c39202c382009,0xa63620862a20602a,0x3820e93720c92c20,0x214636212c39210c,0xa942218936216642,0x2821ef4421cc3821,0x22093421463620a6,0x8636200628222936,0x2822293622093421,0x2046282106342026,0x401e21c64c212634,0x4222834022633422,0x22e62922c62022a3,0x434023201c230f44,0x1e238f4423634223,0x23c34023203423a0,0x262924062023e342,0x2a246f4424463524,0x24c93524a92c2486,0x3622601c24ef44,0x3825493625263625],#[0x22801c258f44256c,0xaf4423c31c234034,0x1c23603422a01c25,0x23804023002823e3,0x864024e634246328,0x4025e62a25c62825,0x2649412629402606,0x694125e62a25c628,0x2d26892c26062a26,0x26a94c26894026a9,0x463626263426cf4c,0x3826e94226693626,0x27292c270f4426cc,0x862a27632a27492d,0x2a27cc3827a92c27,0x28062a27e6282760,0x62a27e62827802a,0x1528231427a04028,0x28832b28631d2843,0xe92c28c62a28a335,0x2a29231e29092d28,0x2986212966202943,0xe92d29c92c29a62b,0x2a2a23362a032a29,0x2a892c2a66362a46,0x2a29401c2aac38,0x1c2ae62a2ac6282a,0x2ac6282a402a28c0,0xc02828e01c2ae62a,0x4029e02829001c29,0x2b231c2b00362a80,0x8c382b69402b4328,0x282bc01c2bac392b,0x2c231c2c00342be0,0x8c382c694c2c4328,0x362bc0362ca01e2c,0x2d06292ce6202cc3,0x6c382d49402d2936,0x362da02a2d8c412d,0x2de62a2dc3362be0,0x4c382e292c2e0636,0x1c2c00342e6c412e,0x2ec94c2ea3282e83,0x20362b20342eec38,0x382f09362e83362c,0x2f6c412f4c392f2c,0xa3362c40362b4034,0x2c2fa6362f862a2e,0x300c382fe9412fc9,0xc31c304c41302c39,0x4c30694c2dc3282c,0x2fa6282e0328308c,0xec4c30c94c30a934,0x342f06282d232830,0x2c60362b603430a9,0x66362ec3362d4328,0x39310c3830c93630,0x2d6328314040312c,0x6342f26282e4334,0x4c2c804c310c4c30,0x3026342f46282ee3,0x8328312c58316640,0x342f66282e63342d,0x30e9403086403046],#[0xc64031a62a318628,0x2832094131e94031,0x32294131a62a3186,0x692c31c62a324036,0x3832a93732892d32,0x32894c32694032cc,0x63631e63432ef4c,0x3833094232293632,0x334314332f4432ec,0xa62a33833533632b,0x2a33e92d33c92c33,0x3446283423363403,0xac3834892c34662a,0x2a34c62834002a34,0x34402833a01c34e6,0xe62a34c62834602a,0x4033e01c33c01c34,0x35231d3503143480,0x862a35633535432b,0x2d35c92c35a63435,0x36232a36001c35e9,0x863636662a364336,0x3836c92c36a64036,0x37031e36002a36ec,0x662b37462037232a,0x2d37a92c37863537,0x37231c36202a37c9,0x264038062a37e628,0x2836602a35801c38,0x38492c38062a37e6,0x633636a02a35a01c,0x2d38892c38262a38,0x38ec3838c93738a9,0x894037a32835c01c,0x2836c04035e01c38,0x38a94c38494037c3,0x432839203639001e,0x3639862039633639,0x39ec4139cc3839a9,0x40343a20283a001c,0x343a83283a631c3a,0x3ae01e3ac94c3aa9,0x26203b03363a0036,0x403b69363b46293b,0x3bcc413bac383b89,0x6363be3363a2036,0x1c3c4c413c2c383c,0x3c631c3a40343920,0x60363ca94c3c8328,0x383cc9363c63363a,0x39401c3d0c413cec,0x262a3c83363a8036,0x413d692c3d46363d,0x3dcc413dac383d89,0xe3283b031c39601c,0x283e0c4c3de94c3b,0x3e29343d46283c03,0xa0283e6c4c3e494c,0x283b63283aa03439,0x3ac0363e29343cc6,0xe6363ca3363b8328,0x383e49363e86423d,0x39c0283ecf443eac,0xe6283c23343ba328],#[0x283eac4c3da6343c,0x3c43343bc32839e0,0x6403dc6343d0628,0x2a3ee6283e69403e,0x3ee6283f29413f06,0x6f4c3f49413f062a,0x363fac393f8c383f,0x3f6c383f49363f26,0x92c3fe62a3fcf44,0x3640432a40292d40,0x40a62a4086284063,0x402a40ec3840c92c,0x1c41262a41062840,0x40a02a4080283fe0,0x1c41262a410628,0x1440c04040201c40,0x41831d4163154143,0xe92c41c62a41a32b,0x2a42201c42092d41,0x42862a4263364243,0xec3842c92c42a636,0x2a43031e42202a42,0x43662b4346204323,0xc92d43a92c438635,0x2843231c42402a43,0x41c01c44062a43e6,0x62a43e62842802a,0x2841e01c44292c44,0x42c04042001c43a3,0x403644294043c328,0x3644833644632844,0x44ec4044cc3844a9,0x402845201c450c41,0x2845831c45603445,0x45e01e45c93445a3,0x2620460336452036,0x3846693646462946,0x46cc4146ac40468c,0x63646e336454036,0x41474c40472c3847,0x45603444401c476c,0x803647a32847831c,0x2947c62047833645,0x48293648064147e6,0x601c486c41484c38,0x2a47a33645a03644,0x48c92c48a6364886,0x2c41490c3848e941,0x2846031c44801c49,0x470328494c4c46e3,0xa02849693448a628,0x2846632845c03444,0x44c0284969344826,0x4628472334468328,0x28498f4c49063448,0x47433446a32844e0,0x2849cf4449a642,0x2847633446c32845,0x4946404926344866,0x2c414a0c4049ec38,0x424a60424a4c384a,0x4acf444aac384a89,0xac4c4a494c49e034,0x344aef444a00344a],#[0x4b231d4b03144a20,0x8c384b6c384b4341,0x4c4bcc384ba3404b,0x4be0364ba0344be3,0x80284b601c4c0c38,0x1d4c23144c064c4b,0x4c83414c63294c43,0xec384cc9404ca936,0x294d26204d031e4c,0x4d8c384d69364d46,0xe9404dc3404da028,0x4c4e20284e0c384d,0x4da0344e694c4e43,0xa3404e832a4e2036,0x414ee92c4ec62a4e,0x4dc0344f2c384f09,0x49364ea3284e4036,0x284ca01c4f6c384f,0x4cc01c4f464c4d60,0x83424e60364de034,0x444fcc384fa9424f,0x4d80284ce01c4fef,0xcc4c4f664c4f2334,0x405023345000284f,0x50801c50694c5043,0xec4c50c34050a334,0x2851201c510f4c50,0x518f4c5163405140,0xe32851c31c51a034,0x4052294c52064c51,0x52832852631c5240,0xec5852c95852a334,0x4051203450802852,0x534c4c53294c5303,0x634051403450001c,0x4051a040538f4c53,0x53e04253cf4c53a3,0x433454232854031c,0x4c54894c54664c54,0x54c31c52404054ac,0x295855033454e328,0x4251c040554c5855,0x54c3425403405260,0x804251e040556f4c,0x4c54e34254234052,0x55cc4c55a9355586,0xa04250a02850201c,0x4c55034254434052,0x50401c56094c55e6,0x31c51603450c028,0x4053a33453632853,0x5586285463405200,0x204050602855e634,0x4053232852c04252,0x5606345523425483,0x432852e04250e034,0x3455434254a34053,0x51003456264e55c6,0xc340538334518040,0x1456403655662853,0x56a3295683285663,0x401256ec3856c336,0x2957231d57031456,0x57863657662a5743],#[0x32a57cc3857a92c,0x1c57e62856601c57,0x57233656a01e5680,0x2c3858063657e620,0x2857433456c01c58,0x56e01e57632a5806,0x463657a340582629,0x2858662a58662058,0x58a6345886285846,0x831c58862857631c,0x1c57a31c58a63457,0x58c02858862857c3,0xc01259033658e036,0x2b59431f59231458,0x59a62b5986205963,0xe01259e92d59c92c,0x2a5a23295a031458,0x5a892c5a66365a46,0x32a59231c5aac38,0x2859001c5ac6345a,0x5a432a5a23345963,0x834059e32859c328,0x365b03365ae0365a,0x5b43145ae0125b29,0xa62a5b83295b631d,0x385be92c5bc6365b,0x5b63365b432a5c0c,0x83345b001c5c2636,0x2a5b201e5c26285b,0x5c43365be3405ba3,0x86205c401e5c6636,0x1c5c862a59801c5c,0x59c01c5c662859a0,0xc6345ca62859e01c,0x285ba31c5a401c5c,0x5bc31c5a601c5ca6,0xe31c5a801c5cc634,0x285c031c5aa01c5b,0x5d06285ce92c5ca6,0x4c385d26365d0620,0x295ce6205d26285d,0x5d86365d6c385d46,0x86285dc92c5dac38,0x2c5da62a5d602a5d,0x5e06345de6285dc9,0xe6285e06345de628,0x285e40405e20345d,0x5e83145e20125e63,0xe92c5ec62a5ea31d,0x145e40125f0c385e,0x5f6c385f431d5f23,0x601c5f23345e8328,0x345f43405ea3345e,0x5fa0365f80345f03,0x3295fe31d5fc314,0x385f8010602c3860,0x60201c5fa010604c,0x634608328606040,0x145f802860601260,0x60e32960c31d60a3,0xc0285fa028610c38,0x3460801c60a3345f,0x61263460c3405fe0,0x262860e340600034],#[0x2861463460203461,0x5ec01c6166286146,0x1c5ee01c616628,0x1c6040345f601c5f,0x61a6366186406103,0xa628618628618628,0x1c61e62861c62a61,0x62001c62031c6203,0x431462431c622620,0x2c62833562632a62,0x62831d62631c62a9,0xc31462a31d622314,0x1463092c62e32a62,0x63462063231e6323,0x31e62e31c62c31c,0x2863631c63462063,0x63832863631c6383,0xc01c63a01063601c,0x2a64092c63e64063,0x64492d64292c63a0,0x862064631e63c02a,0x2d64c92c64a63564,0x65092c63e02a64e9,0xc32864231c65292d,0x1c64004065094064,0x65433464e3286443,0x864065294c656934,0x4065c01c65a01065,0x66092c65a02865e6,0x801c66292c65c028,0x1c66492c65e02865,0x66494c6623286603,0xa640668940666328,0x1c66e64066c94066,0x65802a66801e6660,0x92c66e62066a32a,0x3467094067203467,0x67694067431c66c3,0xa03467894067401c,0x2867863467633467,0x65c02867c92c65a0,0x92c65e02867e92c,0x3467e32867c31c68,0x66004068094c6823,0x494064603467c340,0x4064a03464802868,0x68463467e3406620,0x632866c31c66a31c,0x2868462867832867,0x6803406640406703,0xa02867201c686634,0x4068694c68234067,0x68862868a6366886,0xc31c68a628688628,0x1c68e31e68e31c68,0x69031e68c01c68c3,0x431c69432a692334,0x2069031469664069,0x69231469a02a6986,0xe62069c32b69631f,0x2c6a262b6a062169,0x69863469e6346a49,0x801e6a60126a0640,0x1d6ac3146aa02a6a],#[0x6b26206b03356ae3,0x631c6a80106b492c,0x286aa0106b83406b,0x6b631c6bc3406ba3,0x831e6be0366ba328,0x366c06206bc32a6b,0x6c6c386c492c6c26,0x401c6c06406b201c,0x2a6a602a6c46406b,0x6ca3146a801e6c83,0xa31e6ac01e6cc335,0x406c831c6ae0286c,0x6cc32a6b002a6ce6,0x601c6b20346ce62a,0x1069801c6b801e6b,0x6d06296be01e69a0,0x346a001c69e01c,0x346c20286a201c6c,0x6c60366a40286d03,0x20126d401c6d2028,0x206d63146d402a6d,0x6dc92c6da6356d86,0x631c6e09406de935,0x286dc3286e26346d,0x6e46286e03346de3,0xa01c6e80106e6640,0x286e80286ec6406e,0x6e401c6ea0286ee6,0xc0286e601c6ee31c,0x406f26406f09406e,0x6e40286f66406f49,0x232a6e602a6f001e,0x2c6f66206f83366f,0x6fa9406fcc386fa9,0x9406fe9406f4334,0x287006346fe33470,0x6ea0286d40106e80,0x29406ee0286ec028,0x1c6da01c6d801c70,0x7026346de01c6dc0,0x431c6e001c6f231c,0x287003286fe3286f,0x6fa3286f831c7026,0x46287046406fc334,0x2870662970462870,0x70c31c70a31c7086,0xa01c70a31c70c31e,0x1c71062070e31e70,0x71432a7123147123,0x431c71892c716620,0x1471a62070e31471,0x71a63471831d7103,0x2a71e01e71c012,0x3572431d72231472,0x72a92c7286207263,0x1072c31c71e010,0x2872c31c72e32872,0x72a01c72801c72e3,0x233473032a71c02a,0x1e71e01e73492c73,0x7240287366207220,0x602a73864073031c,0x2c73862a73231c72,0x73662073431e73a9],#[0xc01c72803473a635,0x2a73c01c71a01c72,0x74063573e62073c0,0x694074493574292c,0x3874833674232874,0x74633474432874ac,0x1c74e01074c628,0x2875262874e02875,0x75231c74c01c7500,0x8940756940754c40,0x1e74c02875ac4075,0x75862075c3367540,0x633475ec3875a629,0x3876233676094075,0x74e028760334764c,0x664075002873c010,0x4075202876662876,0x73e01c76a640768c,0x201c76a62874001c,0x1c74401c76cc4074,0x76032875631c7460,0x801c76c634768628,0x3476232875c31c74,0x76434075e33474a0,0x92c76e04076ec38,0x2877264077034077,0x77431c7769407743,0x631d772314778036,0x3877c92c77a63677,0x78032877c94077ec,0x403478201e78031c,0x3578862078631e78,0x78401c78c92c78a6,0x263679003678e92c,0x28796c3879492c79,0x79494078e34078c0,0x203479801c798040,0x2879c94079a31c78,0x79e31e79802a7840,0x292c79c6357a0620,0x4079a31c7860347a,0x7880287a464079e3,0xc34078a0347a0340,0x287a23407a462879,0x7900287780107a23,0x202877a01c7a6634,0x2877c01c7a633479,0x7a803479604077e0,0xa3287a801c7aa640,0x107ae9407ac0347a,0x7b00347ae01c7ac0,0x107b4c407b2034,0x407b40287b201c7b,0x7b631c7b86297b63,0xe0287bc01c7ba010,0x347c294c7c064c7b,0x7c494c7bc0347ba0,0x347c664c7be034,0x287c20347c63287c,0x7b00287ac01c7c43,0x20287a80107ae028,0x1c7c80107b40347b,0x7ce64c7cc0287ca0,0xa0367c80367d094c],#[0x407d46297d23407c,0x7d83407cc0367d69,0x231c7dc9327da640,0x287ce0367d83287d,0x7d63287d00367da3,0xc0347ba0347de342,0x4c7be0347e094c7b,0x7e23287c00347e26,0x60347e03287c2034,0x407b80407d23347b,0x7d63347c40367d43,0xa01c7d83347e0336,0x367da3347c60367a,0x7e4c487de3347e23,0x602a7e80287e601c,0x287e80287ea92c7e,0x7ec3287e60107ea3,0xc3287ec31c7e8010,0x207ee02a7ea01c7e,0x7ee01c7f20287f06,0xe0107f43147f2028,0x347f43147f00127e,0x7f631e7f20107f63,0xa3287f80287f8028,0x287fa31c7f80107f,0x7fe01c7fc01c7fa3,0xc0107fe0347fc028,0x118000087fe0107f,0x80692c80401d8020,0x8328802034800028,0x1080831c80403480,0x80432880a01c8060,0x1c80832880a034,0x2880202880a01080,0x80c31c80402880c3,0xc334808028806028,0x2081062080e62080,0x81001c80e0108126,0x2640816628814028,0x3481862880e03481,0x81203481a6288100,0xa62881403481c328,0x1c81603481c64081,0x81e32881a3288183,0x2a81e33481e640,0x1d82000882292c82,0x8226208240288243,0x833482601082601c,0x2882a32882831c82,0x82801c82601c82a0,0xc01c82a01c824010,0x3482c01082e03482,0x83031c82e0108303,0x262082e01e82c01c,0x1c83001c83233483,0x8340288343288323,0xa012838634836010,0x2083832983c31483,0x83a03483601083e6,0x803483c034840334,0x1c83e03484031c83,0x84202884232883e0,0x8028844334836028,0x3483a02884431c83],#[0x84002883c01c8443,0x201c834010844334,0x1c84834084664084,0x84602884601c8480,0xc34084a640848028,0x1c84c01c84e62484,0x84c02a84a02a84a0,0x231c84e034850626,0x4085634085432885,0x8480288460288509,0x802885801085801c,0x1c85801c85801c85,0x85e01c85c31c85a3,0xa01085e33485c31c,0x2885a02885c01c85,0x86002885e02885c0,0x28860028860010,0x1086231886001c86,0x86803486601c8640,0xa31c862028862634,0x3486402886c33486,0x86c63486602886a6,0xe01086c634868028,0x2886e32887002886,0x86e01c8703288703,0x87001c]],52,((((((((((((((((((((((((((((0xa830200c0 <<< 64) ||| 0x7830060c0b02c220) <<< 64) ||| 0xb0782c060b0102c2) <<< 64) ||| 0xc0a0a828220a0802) <<< 64) ||| 0x8060a010282c0108) <<< 64) ||| 0x8041e01068042c00) <<< 64) ||| 0xa8002200080001a) <<< 64) ||| 0xb05c2a170685c) <<< 64) ||| 0x6170b0502a14078) <<< 64) ||| 0x502212080481e120) <<< 64) ||| 0x684806120b030220) <<< 64) ||| 0xc06830040c0a82c2) <<< 64) ||| 0xb0682c1e0a0682) <<< 64) ||| 0x82a0108004060101) <<< 64) ||| 0x41e00018000400),((((((((((((0xfe <<< 64) ||| 0xf1f00) <<< 64) ||| 0xf00000000f0000) <<< 64) ||| 0xf81e00000e78007e) <<< 64) ||| 0x1f0e001870000000) <<< 64) ||| 0x1f0000fffe00000f) <<< 64) ||| 0xf800001ff000007f),((((((((((((0x886118cc <<< 64) ||| 0x884011042130322) <<< 64) ||| 0x920cd394890d009c) <<< 64) ||| 0x280a4480c602200) <<< 64) ||| 0x4002401046618c60) <<< 64) ||| 0x3c45240000212022) <<< 64) ||| 0x280118600101101b),0,[]⟩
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
theorem n66At992 : treeBlock 992 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At1024 : treeBlock 1024 32 (checkNode d66 c66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At1056 : treeBlock 1056 25 (checkNode d66 c66) = true := by decide +kernel
theorem n66 : treeBlock 0 1081 (checkNode d66 c66) = true := (@treeBlock_merge 0 512 569 (checkNode d66 c66) (@treeBlock_merge 0 256 256 (checkNode d66 c66) (@treeBlock_merge 0 128 128 (checkNode d66 c66) (@treeBlock_merge 0 64 64 (checkNode d66 c66) (@treeBlock_merge 0 32 32 (checkNode d66 c66) n66At0 n66At32) (@treeBlock_merge 64 32 32 (checkNode d66 c66) n66At64 n66At96)) (@treeBlock_merge 128 64 64 (checkNode d66 c66) (@treeBlock_merge 128 32 32 (checkNode d66 c66) n66At128 n66At160) (@treeBlock_merge 192 32 32 (checkNode d66 c66) n66At192 n66At224))) (@treeBlock_merge 256 128 128 (checkNode d66 c66) (@treeBlock_merge 256 64 64 (checkNode d66 c66) (@treeBlock_merge 256 32 32 (checkNode d66 c66) n66At256 n66At288) (@treeBlock_merge 320 32 32 (checkNode d66 c66) n66At320 n66At352)) (@treeBlock_merge 384 64 64 (checkNode d66 c66) (@treeBlock_merge 384 32 32 (checkNode d66 c66) n66At384 n66At416) (@treeBlock_merge 448 32 32 (checkNode d66 c66) n66At448 n66At480)))) (@treeBlock_merge 512 256 313 (checkNode d66 c66) (@treeBlock_merge 512 128 128 (checkNode d66 c66) (@treeBlock_merge 512 64 64 (checkNode d66 c66) (@treeBlock_merge 512 32 32 (checkNode d66 c66) n66At512 n66At544) (@treeBlock_merge 576 32 32 (checkNode d66 c66) n66At576 n66At608)) (@treeBlock_merge 640 64 64 (checkNode d66 c66) (@treeBlock_merge 640 32 32 (checkNode d66 c66) n66At640 n66At672) (@treeBlock_merge 704 32 32 (checkNode d66 c66) n66At704 n66At736))) (@treeBlock_merge 768 128 185 (checkNode d66 c66) (@treeBlock_merge 768 64 64 (checkNode d66 c66) (@treeBlock_merge 768 32 32 (checkNode d66 c66) n66At768 n66At800) (@treeBlock_merge 832 32 32 (checkNode d66 c66) n66At832 n66At864)) (@treeBlock_merge 896 64 121 (checkNode d66 c66) (@treeBlock_merge 896 32 32 (checkNode d66 c66) n66At896 n66At928) (@treeBlock_merge 960 32 89 (checkNode d66 c66) n66At960 (@treeBlock_merge 992 32 57 (checkNode d66 c66) n66At992 (@treeBlock_merge 1024 32 25 (checkNode d66 c66) n66At1024 n66At1056)))))))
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
def d102 : SearchCertificate := ⟨33554431,[31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856],10,2877,12,13,19,6,#[#[0xc0005ee0000ff000,0x22ff00017e8000be,0x600080d800405400,0x4c6c00262a00102,0x4000149a800a4b00,0xa5680052820029,0x882002c380014ad8,0x162d000b164005,0x5570005eb4002c5b,0xa00492c002020001,0x24a7001253400926,0x6000989c00494f00,0x725900292800131,0x2600180a800c03c0,0xcc4000604e0030,0x65900331a80198a4,0x801a4d400d258006,0xd2b200694e0034a6,0xe004928001b13800,0x2013001005400801,0x5400831e00402700,0x41a60020d080106,0x8a4010c4000834e0,0x863500431a0021,0x32c802190c010c82,0x401126a00892c004,0x89430044a1002250,0xc802253801129a00,0x1189c008c420044a,0x4d0047a200231600,0x23d3c011e9c008f,0x6c00a02a0059280,0x502c0028130014,0x98d8014c5400a05a,0x800a65a00532c002,0x549a802a4d001525,0x401528000a93600,0xa9650054ad002a5,0x2c802b1040158700,0x158ca00ac5a0056,0x55c0057b2002bd68,0x3007001aaca00b,0x8c9800c31c006020,0x8007aae003253001,0x38ca001c08000e02,0xb400e64c00732000,0x74ad003a50001cc,0xd0022ab800ec4c0,0x1032a00818f0040,0x31a80418a4020c40,0x20c9e01064e008,0x94d00849a80424b,0x7004253c02129c01,0x2405401325000862,0x4000a01b00555700,0x52500028cb40146,0x8b2014c3800a4ad0,0xb4a7005d570029,0x2568031280019250,0x801a33600daae006,0xd49b806a4d803525,0x3803529a01a94100,0x1ac3800d4a7806a5,0x27806b1040358720],#[0x3a4a001af4e00d6,0x95a00e4a60070d08,0x7316803988401c,0xeab801cf4d00e7a2,0xd00f49a807a4b003,0x7b16803d2b401e94,0x84025250011aae00,0x1262c00931300486,0x570049e9a024c5a0,0x30f4c01662600a5,0x31480c1880060050,0xc060c84030641018,0xf440184a100c190,0x200ca560065e9a03,0x69280034f590197a,0x4101a4a700d25300,0xd4940069eb0034c,0x280038c5801b92c8,0x1d7ac00e2560071,0x310007a4c803ac64,0xe03e34e01f62c00f,0xf7a200fb13807d29,0x680864a003ef4f01,0x44010022aae010b1,0xac0110d000880980,0x8c09804601c0231,0x4202432c01198d0,0x8120c74090628048,0x686048335024194,0x90243100120d3409,0x2190c090c6a04862,0x88048c4202432681,0x25020012bd14091e,0x13809588004a04e0,0x50634027928012b,0x32c01419000a006c,0x80ad870050936028,0x894c02b4a001580d,0x17a5000b52b005,0xc408406201003162,0x420311a001881300,0x18a5080c46b00623,0x38064f4403162c0,0x3202601901080c8,0x19080c8c68064334,0x8064c5803232c019,0x300f01980480cde8,0x500cc08406603603,0x6632803318e8198c,0x9b8198cd40cc6520,0xcc69a0663430331,0x6350333148199880,0x81998dc0ccc6c066,0xd26c06664d033321,0x203361c019a5300c,0x9bd100cd886066c4,0x800680360347a281,0x3419401a01380d00,0xe00d12b00686360,0x68c4103462001a3,0xf01ac9400d189c,0x80d4c8406a358035,0xcf4403562c01aa50,0xa01b0cd00d805406],#[0xd8c8406c64003631,0x4203649601b19600,0x1b25640d929a06c9,0x62806ef4403662c0,0x3719401b8c740dc,0x8d640dc66a06e329,0x806e62903731001b,0x732c81b98d40dcc6,0x600dd29c06e93403,0x7125003762701ba5,0x8e81c0c500e00840,0xe06520703280381,0x34303819b81c0cd4,0x81c18800e069a070,0xc6c070635038314,0xd03832181c18dc0e,0xc25300e126c07064,0x88070c4303861c01,0x3902701cbd140e1e,0x5600e4c6c0723280,0x72c4103961c01ca,0x4a601d18d80ea4a0,0xecc68076c3803a,0x694203b32101d990,0x1e3d100ed8b007,0xf0c5607862a03c31,0x3703c31b01e18d40,0x1e19080f0c820786,0x25a07892c03c3268,0x3c49b81e24d40f1,0x30e00f129a078943,0x6078c4203c62081e,0xd32001ebd100f188,0xd80f4cb007a64203,0x7ac3803d4a101ea4,0xa201eb1640f58b00,0xf8cb007c34203e7,0xf4403e62c01f2508,0x1fa5000fccc807e,0x5e88080942040632,0x4261c020a56010,0x1253010928408494,0x88084c5904262c02,0x434a60218d0810de,0x4d0110684088c580,0x8894e0444a10222,0x62702231301112b0,0x1152c808b250044,0xec580464ac023319,0x23a56011d28008,0x29898092f4404862,0x4104a62002530e01,0x25993c12cc9c096c,0x882096c3804b4a78,0x4b621825b10812d,0xbd1012d89e096c4e,0x809925004b7a7825,0x10200288070145e8,0x601446380a205805,0xa26640513260288d,0x32028bd901452980,0x1480800a40280529,0x3580521940290160,0x291930148c800a4],#[0x98980a49640524a0,0x40539320293d9014,0x98c7814c09c0a603,0x400a634e05319502,0x5331502998a414cc,0x96414cc9c0a66350,0xa69350534960299,0x4ac829a53814d29a,0x14de9c0a6c4e053,0x804e05492c829c94,0x702a0ca815063c0a,0x50c500a86200541a,0x3405431502a18a41,0x2a1904150c6a0a86,0x2580a86590543278,0x544a082a24d4151,0x31601512b20a894f,0x20a92500547a702a,0x51a602a81301564a,0x154c680aa62805,0xaaf4c05563202a99,0xb202b1990159ec80,0x15d2800ae6400577,0x4e0587b202ba590,0x82c18a0160c400b0,0xc680b062a058314,0x905832782c18d416,0xc24d41612580b065,0xb00b09590584a782,0x5992882c49401618,0x8d0164c500b205a0,0xb6c5805a63202c9,0x62702da4d416d258,0x1724b20b725005b,0xa94005d7b202e250,0xb02f3d901758800b,0x7926c0bc92c05e19,0x4d05e4a082f24dc1,0x2f256417929c0bc9,0x8820bcc3905e61c0,0x5e62c82f313c179,0x4940179eb00bcf4e,0x80be94c05f92c82f,0x93202fbd9017d2c,0x9018a4c80c0c6406,0xc6c4c0634a1031b1,0x32031bd9018d8b00,0x195ec80c8c640649,0x264065632032b130,0x343d9019de980cf,0x12b60d095a0681ad,0x687ad034316c1a,0x5d5701a24b60d125,0x800d801006c92803,0x6d92803619001b06,0x5081ba4a00da01e0,0xdcf4406e6210372,0x19a038c9401be4a0,0x1c4c800e234e071,0x434e07200e039494,0x803925001c8c9c0e,0xcc6680e602a07392,0x400731a70398d001,0x39a5341cd2580e66],#[0xc9c0e80360749280,0x7462083a30e01d0,0x99081d4c680eb250,0x40ea94207532703a,0x692803abd101d588,0x1d8c980ec63407,0xee94007701b03ba5,0xa003c49401dd8820,0x1ec0240f72500794,0x31d07b18a03d8078,0x3d8d0c1ec6840f6,0xcc840f664107b310,0xe07c7a203d990c1e,0xe80a81f64a00f801,0x9c0fa63407d1a703,0x7d4a683ea4b01f4c,0xd101f8c840fd2500,0xfe64e07f31a03fb,0x32704000d82024a0,0x20129c100936080,0x262008192804030e,0x70409904204c5210,0xe4a010294e08132,0x4c08401b0423d102,0x43494021129c1089,0x5011801c08a4a00,0x8c1a60460d00230,0xa560230c98118640,0xc11a64008d19b046,0xd4a6846a4b0234c9,0x4023588211ac3808,0x1e64c08e31a04749,0xa6847a4b023c66c1,0x2524a011ec4108f4,0xc3809619b04b4950,0x4cc94025988212c,0x4c8213262a099310,0x994a084ca4b026,0xd24d426925813525,0x5813633609b7a204,0x9b4a084da50026d2,0x10426d87013694e0,0x13894c09c92804db,0x4a604e8108275898,0x27587013a94e09d,0xec4109e61c04f494,0x4fa4d427d25813,0x89e8814294a0a162,0x4e0a34a1051b1002,0x54193029e4a0146c,0x87015094e0a849b0,0xb062605549402a1,0xa5302c9298160940,0x16c94c0b6626059,0xe62085c49402dd2b,0xd82f866a17c3140b,0x7cc380be19b85f0c,0x2685fb0e02fd8821,0x300c841806400c06,0x6340c27a68603d10,0x633d6030d898184,0xc69c18f2500c64a7,0xc761c063a53831,0x5bd34329e8819525],#[0xb0198c4c0cb49a86,0xce0270673d603318,0x53034a4a019cf440,0x1b26410d94a706a2,0x61c06db130369870,0x37e4a01b8c410db,0x404c0e201a071313,0xb07180d838de881c,0x986501ccc380e331,0x80e97a20730d303,0x7480743a40221d20,0x9a1d20350e90148,0xe918e8748c503a4,0x8d343a466a1d2329,0x1d4c380e949b074,0xb19a0758ca03ad87,0xd03b1e881d63420e,0xd834c0ec1a10760c,0xa207624b03b0c541,0x3b46981da0360ed7,0xf440ed61c07698d8,0x783d103bc6b01dc,0x4c841e26340f161c,0x40f201b0793d103c,0xc3d103d0cb01e6f4,0x681f2c380f832107,0xfe49607e80a83f52,0x8a03f86b01fc3400,0x20092c0ff31507f9,0x320081a4b0400c54,0x842466c21264c103,0x4c381094a608498d,0xa085016042806821,0x2c06821695810a31,0x3610b02608580d84,0x85b0e042d2982166,0xc6c21803610c7a20,0x10d61c0862530430,0x18d84392b021a634,0x22095810f61c087,0x2014089494044187,0x4448c6c22462011,0x2494c11232688919,0x9408980a044d8702,0x4512b02263581131,0x33611419408a00a0,0x8a2530450698228,0x466c22af4411461c,0xd11549608a8d3045,0xb253045987022a94,0xb022ec381164a688,0x191a708cb0e04612,0x94046587023264e1,0x23633611b02608dc,0x61c08da53046cc6c,0x470050238f4411b,0x833611c19a08e0ca,0xb08e188047069823,0x7129823864d11c31,0x811d7a208e30e04,0x8e807047402223a0,0x9a23a02911d00e8,0x11d18e88e8c50474,0x8d3447465223a328],#[0x423a64c11d31408e,0xe00408f3d1047528,0x7447803823c01111,0x3c03511e01488f00,0x8e88f0c5047809a2,0x47865423c32911e1,0x62a11e1a688f0cd4,0x8f24b0478c9823c,0xc65423ec3811e49b,0x811f49608f990047,0xcd0480650240c3,0x6c24034212019b09,0x2061c0902530480c,0xc78484628242f441,0x24232912118f8908,0x19b8908cac484654,0x4484c40242341121,0x262b121314890988,0x60909904484c6e24,0x8526e24293612149,0x3412261c890b0e04,0x910d0848866c2443,0xc6c24462a1221a60,0x1224a609124b0488,0xbd1048987024494d,0xc24634c12301b091,0x361c091a53048cc6,0xd04906b0248f4412,0x4a3581254ac09218,0x1c09318d84992b02,0x49cc9824ef441266,0x63412861c093a4b0,0x9419084a0c6c250,0x187025094d1284a6,0xc12901b094bd104a,0x500d84a9e8825294,0x9825463612a31409,0x2b32c095bd104a8c,0x5604b0cb02589581,0x25ef4412d61c096a,0x3218978d0c4bc684,0xc4bd26c25e92c12f,0xe94312f4a1097a4d,0x1897b0e44bd87025,0xd5870260f4412f62,0x5813519409a80704,0x9b00704d928026a6,0x25826c64c1361950,0x13661c09b24d84d9,0x99604dc03826ef44,0x427031e13849a09b,0x831a89c18804e065,0xd04e125827064d13,0x7094213849a89c24,0xa009c99604e5e882,0x4e925827434e13a4,0x94213a49a89d24d0,0x9d3d104e989c274,0x58b0280058140928,0x814131b0a08cd850,0x1a560508c68284c3,0xa0288c381444ac0a,0x4619a0a300d051a4,0x9305186b028c3401],#[0x28ec5814632c0a31,0x1a60a38cd851c668,0x451cc6c28e620147,0xe92c1473268a3990,0xa430e051d29a28,0x20c8229063614831,0x4d1484a60a419345,0xa498805258702909,0x29829264d1493208,0x14b3100a5a560529,0x30e052cc82296636,0x29c95814d4ac0a6,0x3270a80d385418b,0xa054a4a02a0c3815,0xa63281533260a90c,0xac0a998d054c6682,0x55063c2a83141544,0x34d1541948aa0ca0,0xaa1934550c402a8,0x46682aaf441544a1,0x815531a0aa8d6055,0xba5605586b02ac95,0x682b265815831a0a,0x5a31b0ad2560564c,0xd10568c982b46421,0x2be94015e4ac0adb,0x7a20afa50857c69c,0x45880102c525015f,0x401d16200e0b1004,0x68b100d45880522c,0x8863a2c431416202,0x351621950b10ca45,0xb1193058869a2c43,0x6542c6c381624960,0x1634960b1990058c,0xcd05906502c8c38,0xc2c834216419b0b2,0x461c0b22530590c6,0x785946282caf4416,0xca32916518f8b28c,0x9b8b28cac5946542,0x594c402ca3411651,0x62b1653148b29884,0x8b298dc594c662ca,0x526e2ca92c165320,0x416661c8b2b0e059,0x30d0859866c2cc33,0x6c2cc62a1661a60b,0x664a60b324b0598c,0xd105998702cc94d1,0x2ce34c1671a10b3b,0x61c0b3a53059cc6c,0x5a06b02d0f44167,0x23581694ac0b418d,0xc0b518d85a92b02d,0xacc982d6f4416a61,0x3416c61c0b5a4b05,0xb619085b0c6c2d86,0x8702d894d16c4a60,0x16d3210b6bd105b1,0x18a05b9e882da94c,0x42dc64c16e31b0b7,0xf32c0b7bd105b928,0x605c0cb02e095816],#[0xe6f4417161c0b8a5,0x218b98d0c5cc6842,0x5cd26e2e692c1733,0xc381734a18b9a508,0xb9b10c5cd8722e6,0x382f0c381747a2,0xa17918f0bc99605e,0xc98d45e4c402f232,0x6a2f292c1793268b,0x7a32c0bd3d105e52,0x4b05ec69c2f69401,0x2f6c4e17b49a8bda,0x3260bfc9405ede88,0x860a4a030092c180,0x494d1824960c118d,0x60c18cd860d87030,0x152b0308c381834a,0x5018661c0c325606,0xc41934620c403112,0xc683126201894960,0x18931b0c498d4624,0xa4b0624c9a312642,0x31294d18949a8c4,0xa3200c53d1062587,0xd862d8b031465818,0x1692c18b3200c58c,0x100c60cd863129a3,0x630c9a31862918c3,0xf4418c4a10c62500,0x8c71930638cb031a,0x126831e64d18f4a6,0xe19161c0c824b064,0x8a4f864525832263,0x9832695819261c0c,0x954ac0ca253464d2,0x13865987032c9581,0x32ef4a1967a20cb3,0x3150ce0cd8671870,0x67125833863619c,0xac3819c4a68ce253,0x50cf2560674c6833,0x7925833c63619e31,0x381a24ac0d030e06,0xd298d06946b034ac,0x87034c6361a64ac0,0x1a83270d4256069d,0x98d06aa4a0350c38,0x835e64e1af4ac0d5,0x119b0d8c9406bd25,0x306cd2b036494d1b,0x6ec381b44a68d9a5,0xa60dc25606dcc983,0x6ea4a037264e1b94,0x6581ba31a0dd18a0,0xdea5306f1298374,0x928037c64e1be4a0,0x1be7a20df25086f,0x724b073926838f25,0x9c39c9411ce4a00e,0xce6208e730e07392,0x9407458703a2c4a1,0x3b604c1db9280ebc,0x1a00ee00407718b0,0x774c803b83581dc],#[0xa3581dd1a00ee804,0xc0ef3160779eb03b,0x7c6b03be3401df7a,0x581e07ac0efb1607,0xf29900785eb03c0c,0xc803ca3341e50260,0x1e600e0f33160794,0x807079d2803cc658,0x3ce6341e71a00f3,0x819a0f43d6079ccb,0x607a0c803d03401e,0xd23341e97ac0f431,0x2c0f498d07a46803,0x7a9eb03d2c581e93,0x6341eb7ac0f51960,0xf631607accb03d6,0x5eb03d8c581ec4a0,0x21f100f0f880487c,0x88c747c46283e204,0x9a3e23421f118f0f,0xf13208f898807c46,0x5087c4c9a3e26421,0x3e4f4d1f17a20f8a,0x1ac0f9a5007c8080,0x7dccb03e86341f4,0x46581f931a0fc18d,0x60fe98d87f5eb03f,0xfd2803fe9581fe4a,0x1c205020102bd607,0x3256081465040a3,0x66840ec582061ac1,0x20732010398d081c,0xc708218b040e658,0x8410958208194104,0xa3101052530825e8,0xc828c6a41462920,0x14f4420a62110519,0x2010598d082de8a4,0x8318b041664e20b3,0x64e20c32010618d0,0x106b160831268418,0x4c5441a62020d015,0x320d31a90698ac83,0x6a4b0834c9a41a64,0x8641a93520d49690,0xd621106a5348352,0x900839e8a41af442,0x41c65820e3271071,0x62c107996083d8b0,0x884d2b0424c64210,0x694e2134a010998d,0x210ab1608518b042,0x5cc9c42e04e21763,0x422174a790b993c8,0xbbd1085d89c42ec,0x4a042ef4f2177a29,0x21b1a610c8130866,0x256086c65043631c,0x43831c21c02710e,0xc4ac10e0cd087065,0x487988043ac5821,0x3ec5821e62010f25,0x2011019688812b04,0x894cb4444f5a2206],#[0xf5822532c1129900,0x114bd608998b044c,0x4638452042229020,0x822918f1148c748a,0x48cd08a465245232,0x5245234122919a91,0x2932091498d48a4c,0x5308a98b04529582,0x45662922b310115a,0x7a2915bd108acc86,0x8b0c9c45863422c,0xa64e22d31a116b16,0x511731608b526845,0xb8c5445c62022e19,0x4322e31a91718ac8,0x1724b08b8c9a45c6,0x27e45c93522e4969,0x22e4a6917250c8b9,0xbd148b9e8845cc4c,0x45e64e22f320117,0x7ac117b1608bccb,0xd88cd2b0464c6423,0x6694e2334a011998,0x3211a3d608cd8b04,0x8d8c9c46c34e2366,0xc4e2364a791b193c,0x91b3d148d9e8846c,0x409846f2502367a7,0x823918e11c81308e,0xca5908e466847232,0xb047694123b63211,0x3f7ad11e19688f18,0xd6090d8804809402,0x48cf582454a0122b,0x4ac124316891deb0,0x9298b0492f58248,0x6f5824a4a012524b,0x6126499092d29849,0x352b049af5824c4a,0x5824e6201273d609,0x28b160941eb049cc,0xec84a2c6425102c1,0x2537ac1293160949,0x253c95809c4acf64,0x84acc4f25662712b,0x992812b3d3c959e8,0x309812b44b8c5825,0xc4c5826293213025,0x2c133a568991eb04,0x9b58984da64c26c6,0xf442757ab136bd34,0x13b30e09d8c6c4ec,0x12684f6f442777a2,0x428049a94024b0a0,0x118a0a08668502f4,0x685080422847a214,0x843209421880a106,0x8d0a1468050af442,0x512f4428731a1431,0x1a01448100a24068,0xa2805451464c289,0x492c28a320945188,0x145bd10a2926a51,0x2d26c51664128b31],#[0x3428c7a2145b0e0a,0x469904a34c4051a3,0xc6c52c02a2967a21,0x2977a214b30e0a58,0x18d0a78c6853a934,0x854cf442a1320150,0x71a11538108a9de8,0x10a9cc8254e6202a,0x52c382a819b1543d,0x8a1553d10aa46845,0xaa86845543352aa1,0x3342b361c1563d10,0x15a0ca0ad0c98566,0x4c4056a02a2b51a0,0x82ba7a215a9904ad,0xe24b0af0054578f4,0x805906402c67a215,0xd201a1691930b30c,0x930b4c6805a63342,0x5aa64c2d419a16a1,0x1a016c1930b58c98,0x4b64c405b20362d9,0xaf442d949616c990,0x17a9900bd4c805d,0xfde885ee92c2f74a,0x2c31d4961801930b,0x902500c7d28263a9,0x89864cf443226261,0x3444a019e1908ca9,0xb0e0d1125868832a,0x69432834761c1a2,0xe00e1a730e0d2d87,0xa0d3c06869c02834,0xa004c34f01a1a780,0x941aa0130d440986,0xd6c6986ac3343541,0x2a35c61c1ad9880,0x1afb0e0d712586b8,0xc6546be31e35f015,0x835f4961af9880d7,0x9880d8463c6c2c3,0x506ca04c36561c1b,0x664961b30ca8d986,0xe0db40546dac383,0x70431c37a18e1bcb,0x3261c19930e08650,0xe19e8870892c384,0x464c3881941c3993,0x61c51900e2865471,0x2c650716c3838a49,0x2c38c1951c61930e,0xc71930e358707189,0xe8871cc3838e4961,0x3923261c88ca0e45,0xbd10e4d25872664c,0x473831439c3261ca,0xc1a09ce0cd4e7065,0xb0e70c8273862039,0x3e64c39e3261cea4,0x961d08108e852987,0xe90098746f443a14,0x403a70151d39930,0x1d39904e9cc4074e,0xc80750c383a7496],#[0x83a84961d41904ea,0x524b0ea8c98752c3,0x847560423ab61c1d,0xab61c1d5a4b0eac6,0x4b0ebcc4075ef443,0x77802a3bc4961d9a,0x61c1de24b0ef0654,0xef8c9877a3283bd,0xec383bf4961df993,0x51e100a0f09e8877,0x86287840403c201,0x203c21a09e10ca8f,0xe124b0f08c827846,0x6547863143c361c1,0x3c33201e18d04f0c,0x30e0f0d258786641,0x7883413c418a1e2,0x63261e2b0e0f10c8,0xb0f1865478c3143c,0x9064c3c761c1e324,0xa11e50108f28c987,0xf2987079492c3ca1,0x3403cd00e1e6bd10,0x1e700a0f3803879c,0xc01079e64c3ce194,0xd3cf00e1e78048f3,0x78c50f3c08279e01,0x7079e6363cf1a09e,0xd00261e800a0f418,0x130f44c987a03283,0x7a63283d23261e88,0x3261ea0ca0f50698,0xf546807aa32a3d5,0x20423d93261eb30e,0x21ecb0e0f64c6c7b,0x740387ba3403dc7a,0x4c3dd01a1ee80a0f,0xef0048f780107bc6,0x527bc01e3de00e9,0x3de18a1ef0104f78,0xd04f786527bc31d,0x87bc62a3de3101ef,0xf01a1ef80a0f7d25,0x30f80c987be04c3d,0xc204c3e13261f001,0x941f20d30f8cc987,0xf94c987c83343e41,0x34c3e618e1f31930,0x1f51930f9c6987ce,0x8c547d46203ea021,0x23ea4961f51908fa,0x78d00fb9e887d494,0x887de92c3ef3101f,0xf23101f90ca8fc9e,0xe0fc92587e46413,0x7e66403f30151f9b,0x3261fa30e0fcd258,0xfdcc987ec64c3f5,0x4f443f761c1fba4b,0x1fd0d04fe86287f,0xec6287f692c3fa31,0x2a3fb1949fd8ca0f,0xfd8d04fec66c7f63,0xc827f66293fb3101],#[0x3fc61c1fda4b0fec,0xa530ff06987f8334,0x27fa6203fd0151fe,0xe0151ff30e0ff4c8,0x4ff863a7fc3143f,0x34c3ff61c1ff0d,0x9620098810046988,0x8664804c384014,0x92c4023192011881,0xa021901010c98806,0xcc9880c64c405320,0x84074a1203a4b101,0x680a9035258810c3,0x4081a32a40d18f20,0xd320a069901034c,0xca103987081a92c4,0x82064c40f3262070,0x3102080ca904063c,0x104987082092c410,0xc3841449620a193,0x620c0ca106009883,0x6525883232a41932,0x4241b32620d30e10,0xdb0e106d2588363,0xc9883e32841e7a22,0x4263102130d09098,0x80a90a5e8884c92c,0x8854c38429320a14,0xc49621619310acc9,0x90c4c98860c3842,0x66f4443161c2188d,0xa62198ca10cc6388,0xd987086c3424361,0x63443e31021f3d11,0x21f19090f8c6a87c,0x525888293543e496,0xc44b7a22233d1110,0x68d31130c6889601,0x3c89e01244f31a22,0x4f1a0a278c5113c0,0x4b113cc5489e6204,0x8a234c45061c227a,0x3152289881144084,0x11458708a292c451,0x262845731422b3d1,0x622e18d11686688b,0xbd2808ca63446332,0x344773262390ca11,0x3b8d011dc0988ee0,0x6988f03404781a62,0x4791a023ca5311e0,0x8d011e92988f234c,0xa8fc31447e4a623d,0xe31023f0d051f866,0xa920062890064147,0x62048019aa400c,0x2624499312212589,0x23d25891894c48a3,0x3424924a62481931,0x2508d0127de88924,0xcc9894664c4a2194,0x84a71a0a538c5129,0x80ca12bcc9895cc3,0x709743424ba32625],#[0xc31a02613d112e98,0xd130c05098601c4,0x9880084c43262618,0xf2620075310024,0x13100829880294c4,0x83414c4194a620c5,0x4262a4b1310c4098,0x1409898a0344c501,0x4c4c601a26319313,0x63813131cc9898c0,0x65099434c4c93262,0x4cb3262650cd1328,0x8d31330c98996334,0x499e64c4cd1a6266,0xf496267988133c08,0x1349e8899e9424c,0xa692c4d33102698d,0x1026b0ca9359e889,0x3592589ac6414d63,0x92c4d732026bb0e1,0x26c99313618709ae,0xd2589b664c4da326,0x44de7a226db0e136,0xf18813786829bc31,0x509be3144df49626,0xdf19526f8ca537c6,0x88137c6829be3364,0x9be6414df314a6f9,0x19a27030e137d258,0x93852989c034c4e0,0x26414e13102708cd,0xea710c513898709c,0x88c6c9c43414e218,0x4c4e41a6271b0e13,0x72a4b1394c409ca3,0xc409cc3324e661c2,0x4e749627318c9398,0x99053a0c809d064c,0x89d40104ea326274,0xb1a62750cd13a863,0x93b12589d864c4e,0xdac3e4ec61c27625,0x952788c793c52589,0x3c4c809e26204f11,0xc384f14962789905,0x27999313c86509e4,0x6549e831e4f4326,0x84f449627a18813d,0xc24b13e0c989ecc3,0x989f8c3e4f861c27,0xfd49627e8ca93f4c,0xd093fcc989fcc384,0x9fec384ff49627f8,0x3262818ca1409e88,0x1428c40a1434250a,0xa64150d7a228524b,0x62879931439870a1,0x51870a2092c51032,0x385151a128a99314,0x8c8d09465e88a2ac,0xe88a32c3851931b2,0x52231a2911881489,0x24b1488c84a44635,0xa4693e52249aa91],#[0x97a2292a4b149589,0xd14c4668a60f4452,0x7463453832629998,0x962a4193151d280a,0x54cc82aa4f445484,0x6415601a02af9931,0x2be9931594c80ac6,0xc650afe34057d020,0xc5833262c099315f,0x78ca1638c98b0c92,0x80b5064c5a23262c,0xb901a2dc99016a4c,0xcd1705298b7a3345,0xb92c4c5c46262e18,0x142e83131725298,0x1749898ba294c5d0,0xe0345d719a2ea18a,0x62ec0ca1761898ba,0x75898bb8c4c5d91a,0x4c5e11a62f0a5317,0xf10d31788650bc4c,0x898bc694c5e34a62,0x5f00262f7a5317a5,0x99317e1898bea34c,0x8c1801060c6262fc,0x219a309193183003,0x31851298c2634c61,0x32c3861861c30ba5,0x2130e98d1875870c,0x8a0c50c5094c6243,0x958629314314a531,0x31719318b129cc56,0xc80c5e63462e310,0x86374a631aa5618d,0x25318ec080c72f4,0x9cc8e64064332732,0x4a4a03250d01924c,0x531958080c9ec416,0xcb00106581a732ba,0x32c32c00a1960038,0x196d298cb4958658,0xe34e65d1a732e193,0x6331b1399898b0cb,0xb0020cd8c4c66762,0x1c66c00933600459,0x360c759b003acd80,0x38cda01066d3263,0x66e18eb3719619b4,0x8ca19bc66acdc329,0xce034066f19a337,0x1a03380cd19c065,0x619c0c68ce062867,0xe232967162c33825,0xa633898d59c466ac,0x9c8680ce43346724,0x33567318eb39b161,0x33a24c59ccc98ce6,0x52b0cea9586741a0,0x67631a33b31619d,0xb99019dd8b0cec64,0xb0cf09586784ac33,0x7a62733c8d399e58,0x9099f4c68cfa34e6,0xd086346846263409],#[0x4ac34298a1a15898,0x1a2129cd0ec4c686,0x494c689626344193,0x634518d1a28c40d1,0x31eb0d1664068b62,0x5868d6263461909a,0x480131a41298d1ec,0x298d22c586904ac3,0x69200e3493131a45,0x1901a48c50d2431c,0xd26f5869232c349,0x5321b4a8109a558b,0xe1a55286d2a94269,0x2ac4369561cb4ab0,0xa634c0d01a59e88d,0xa7cc9cd38c586994,0xc586a17ac34f9901,0x3530d01a94c9cd46,0xc680d54c416a64a0,0x86af00e3578041ab,0xa9961ac92b0d6265,0x98d6ec4e6b662c35,0xc862c3618131b0d8,0x101ba18b0da0c4c6,0xde631c6f23203740,0x18a37b00a1bd5870,0x1be9870dec3356f6,0x3406ff1a037f0ca,0xe39000d1c6c680e0,0xe8068e7034072961,0x1c76c1a039e0d01c,0xc30d01df8038eea0,0x258f0e6207871a03,0x7931a03c530e1e1d,0x9881ea4628f52340,0x8f5c6207ae4963d4,0x71a03e08071ef525,0x51f1c06af8e0087c,0x9292c7c719abe38c,0x8a3e48079f24010f,0xf45258f926207c91,0x6207d41a03e90d01,0x3ed0d01f61258fa8,0x1870fb492c7da01b,0x7eb00e3f500d1fa,0x80021fc0680fd834,0x80fee92c7f001abf,0x21a03fc8071fe06,0xe20092590040368,0x1e34080c1a0405b,0x2040900a203c039,0x206c68102c340815,0x83408251a040e0d0,0x41e18d20b066905,0xf525907a62083d1a,0x4084c19ac25b0e20,0x3980721cc6810bc3,0xc410ee3408751a04,0x8861a043da4b21dc,0x80d233468110e01c,0x11a20348ce020466,0xb1a047d1902350c8,0xa23fc0511fc3408f,0x1034090402048080],#[0xa04860d024246812,0x46868122a3409131,0x92c92831049418d2,0x49b8cd64d9871250,0x692c23409481a0,0xc9663104b30d0259,0xa8d025a92652cc92,0x6933402899901a4b,0xce4a04e00d026b80,0xd327fcc993fc6409,0x41801ca0b008d050,0x3265060c72830039,0x2838c8141a01da0d,0xe328a0f4a650700a,0x6509010a84129941,0x50669428328a1432,0x28a1a19a50a98f28,0xd8c7286d2994343,0x65143831ca1c3265,0xa1d4a650e1932870,0xcd2884c9943c94c,0x944c94ca234a6511,0xa3265148cd28a129,0x428ad285454625a2,0x56328a2b18e51580,0xa651899328b06994,0x8fd28146e64ca334,0x94ca460205232532,0x52ab13295129949e,0x18994aec4ca56626,0x4acf4a653b99329c,0xe0072bf00515e403,0x815fc01cafe19257,0x123205889902bfcc,0xc72c7402163a340b,0x640b281a058e8]],#[#[0xac01f3800cc80006,0x87180c72010e0016,0xc1543825d3046940,0x4883106060080b13,0x3d050739a0db3019,0x90858c0ff301f230,0x4221241023450444,0x14820284304e4909,0x102ba3855870a80c,0xf6505d070b418164,0x863510c488185102,0x490d2881a30833c2,0xdd0c1b808364306a,0x61c5143861070030,0x62439a4873400e50,0x408407e4b0efb41d,0x408c1810d2c20c38,0x7db12b1225018490,0x14896287284f4689,0x102ad2c54e30a70b,0xdf145aa50b01515c,0x85e428ba0a172082,0x220c79317ec22f71,0xd04519d0e3351466,0x81ae303503068c50,0xf9a3962471850dd1,0x3d01c78a58eb191c,0x687da58f9091eb9a,0x44610745209163f8,0x9118921b9e42e248,0x60232904583489e4,0x4d824941c91a391b,0x44a3149401927042,0x51895e312a852540,0x99649310725d924b,0x39384526d0e4d418,0xc427a1e4ed1c9cc,0x28a085110ca0e514,0x652b0ca42514609,0x3b10a72114c48297,0xca8c61514129f8c5,0x26156482aa885520,0x5fc52ba1656d1cac,0x32cb1058c28b0841,0x4045a314b4211678,0x5b710b5c496a842d,0xcb904971042dd92,0xb64975c42ea065d1,0x97d422f39c5e40cb,0x8300865f824bee0,0x88460d10c180981,0x461a14c2e1984c43,0xe10c4e39884630f8,0xc6e218d423190662,0x2191c43208c63b18,0x6023290c64f0cc96,0x3300665a18cb4019,0x66690ccce1198c4,0x731cce0199bc1336,0x8d04119f8433d086,0x809a243343066840,0xa5433490668d14d1,0x434d8269908d3009,0x2806a110d4009a70],#[0x6aa08d4c21a94135,0xcd6a09ac0535608,0x7c01af0235c866b6,0x1b141360886be0cd,0x81364826c60cd8c0,0x6d0a6d808d9669b2,0xc6f010dd041b7c93,0x14df821be8237a0,0xe1809c2043828670,0x9c64438c0270d2c,0x80138f8271e04e3a,0x3959072518e4221c,0x673e18e7031ccc5,0x4c00e9609d1c43a2,0x4e9821d3003a6007,0x229d7053aa8e7501,0xdc083b50c76610ec,0x73c18a77c1cef021,0xe0879714f1e41e20,0x7ae18f4a49e8053c,0x48f8a89ee8b3da0c,0xf0b1fb8a3f40c7d6,0xa094840e1280e38f,0xca41e8c8322d05a2,0x310e8543909a3a10,0x88770d0dc4a1a454,0x60d1461a258d43d3,0x178222e43454a08a,0x2a328d463868c01d,0xac3474068dc311ae,0x47a868f20d1dc223,0xa8ff151f42a3e02,0x141d220224247482,0xd2623a4a0948d9a9,0x43250c749d909380,0x574d4ab8c9501d29,0xd4b98a9700d2d432,0x90e98b1d30a325e0,0x9a1353382a66434c,0x936e0a6c854d708,0xa01a73044dd249b8,0xa7a094f18a9d3413,0x4750994a06353e2a,0x1a0aa2a294483287,0xaa4835484328e495,0x8054c042968652a8,0x5201aa0cd534b4a6,0x52a94255106a933d,0xf8355a92ab11154e,0x56388ac40d5821aa,0x8aad41d5a21ab2c6,0xe9215c82ab80456d,0x55f682bd4657888a,0x83ac60c58810b0b1,0xcc0b59704b2b0d64,0x55a70cb4a116767a,0xa18b5d5d6b222d50,0xb831170212e0015b,0x1d72c32e3495c38c,0x5c2ae9c75d188b9c,0xaef855dd08bb31d7,0xca5e80ebca197863,0xf70ebe8197c23af5,0xcc06197fc42fd495],#[0xa1582c2304846060,0x85233084860f84c1,0x3b0e4361a0ac2f15,0x30562486c4319878,0x63208c53458a2131,0x8ec70158da1b1a05,0x80018fc131f0263a,0x190633204264002c,0x213224064480c890,0x27c464e06c8b4591,0x465a04cb30594683,0xacbd0d9741b2d8,0xcd9099908b314366,0x119c423378466d86,0xe82b3bc56750ace6,0xb3fc567d88cf9099,0x76878ad0b11a083,0x938ed2215a363b45,0xad3b11a6a334b876,0xe0da94a3510669f8,0xad21359056b086d5,0x235b826b604d6b05,0xec16bb0ad7409ae0,0x6c286d820daf8335,0x2d8f05b181b6204,0x980db282364436c8,0x5b4c0b68456cd8cd,0x2a36d056d808da72,0x75c36e988dcd19b7,0x66f08eddf09bb42b,0xb34df211bdc237a0,0xe1811c262b84036f,0x15c501b884770e0a,0x72238cc671806e2b,0x3914372088e3d11c,0x4672a90e4e1dc903,0x3a10e7209cc67b97,0x2e8c55d064b9f077,0x711d6233aa877509,0xd9e33b18975d96eb,0x3bbd857778eed569,0x3077830cf0211df6,0x78c08f150de2613c,0xaf1e01e3c03c702,0x2c11e4c33c8c378f,0x5e721bcd447980af,0xa1bd1487a088f3c1,0xd6837a98ef500de9,0x67b406f6315eba33,0x682f7369ee213dac,0xf9419f1e2be3817c,0x9f4803e7867cd08,0x5c4bea457d306fa4,0x3f0497dd8cfb711f,0x827e986fd00df943,0xee84fdc05fb023f5,0x8fef0dfc663f7c47,0xb11ff40bfd847f90,0x40c00807ff86ff,0x401c3803030030e,0x3418058500a06014,0x8080300f0601c0c0,0x890160e028140443,0x260a04424074580c],#[0xe060240b438140b0,0x634104281d8d0341,0x14848268b0491208,0x282b85057020ac0c,0x8305d120b614164,0x630e0c40c188083,0xa0d8141a4383307,0xee241d428380b06e,0x41f8283d8707b020,0x28428f084061002,0x4b830901e11c1423,0x909a061340426028,0x80a1500427c984d8,0x1643c2b45855070a,0x242fc585d890b90a,0x2c3865030c80a188,0x868830cf0a19c0c3,0x850d3021a40c3480,0xd9121b00c3543869,0x61c80c388286e8b0,0x40c39c3873030e50,0x3c00876870eb0a1d,0x487a090f0121e004,0x20d100121f8243e0,0x1140221844428288,0xa2381c45c588a07,0x4c1449028908711f,0x44b45895071280a2,0xc189a851320e2640,0x9c83139022700c4d,0x113b0a2740c4e808,0xe0227c044f4189e8,0x27c144f8089f0113,0x450c18a00714002,0x1818a28314406288,0x8a4871480628e0c5,0x8514e0e29c045302,0x54022a80454c18a8,0x22a80455008aa011,0x80455008aa011540,0x55408aa81154062a,0x18aa81155022aa04,0xd031580a2ac14554,0x15c0a2b60c56c08a,0x22c01458008af05,0xc80c58c18b103162,0x45a818b483165122,0x18b60116b062d60,0xb78516d0a2da045b,0x1173022e40c5c418,0x3022e6045cc08b98,0x2e6045cc08b98117,0x45d008b98317302,0xd028ba01174022e8,0x8bb01176022ec045,0x3176022ec045d80,0x7b0a2f40c5dc38bb,0x63000c5f828be831,0xa0460c28c1031810,0x63038c4091850e30,0x28ca811920e31e1c,0xd031980a32e0c654,0x19b023360466c08c,0xa3440c67848cd87],#[0x5a246b018d28f1a3,0x46e048da091b10e3,0x38e2871c0163782,0xe7871ce063961c72,0x31d5063a41c74808,0xa063b01475c18eb0,0x3b80477008ed831d,0x1477428ee031dc02,0x9c38f1891e10a3be,0x8f7851ec0e3d4147,0x51f20a3e4047c41,0xfb063f40c7d848fa,0x24001c7f438fe031,0x81c8243903852031,0x85c390a8520f1a41,0x290f8b21c0e43414,0x6852291244c1c890,0x2340a460248bc191,0xa480148e4791b07,0x8e34918192205242,0x494419278524d0a4,0x492b0d2540a4a41,0x330f262124c01497,0x92750a4e2249b449,0xe4fc149ec393b8,0x50e14a1819418728,0xca382945872890a,0x58494a052910e520,0x9500b29d0e5341ca,0x8f2a92a54e14a942,0xc11a57e14ae85959,0xa5a01cb3049638b2,0xc14b84596e892d32,0xbd85976152e8125c,0x398285300165f62c,0xb073130e6144cc1c,0x3270a63274c64098,0x3665a24cb0199487,0x8e24d0c499f0b331,0xcd4439a78534b126,0x839ad093570e6a81,0xb985362466c20cd7,0xd3790a6ee14dd429,0x31e7040ce0419bd8,0x72214e3c29c50b38,0x1ce7c29cb133930e,0xdc39d51b3a41a742,0x9e4093c11e7743ce,0x853d82e79c54f302,0xed0e7d41cf9459f1,0x68100d00089f8213,0xa4d0501a05154090,0x907a110541e1282,0x8a190742d1685615,0x10943f0e87a150d4,0x45112896351185a2,0x128c4251784a2a93,0xe8151b86a3509466,0x51f83a3c8b4760e8,0x42a45854851a9022,0x4b054930e91e2523,0x74a10a93e152607a,0xf12952352983a518,0x972152dc2a59894a],#[0x253243a63074bb2e,0x543a69854d00e998,0xa73834db329b01d3,0x834f4069d25d3a01,0xf93a9f00d3d82a7a,0xaa14654202a83834,0x8154682a8c055160,0x4a02a901151e0aa3,0x2a99855310aa543d,0xd0353906a6e154d4,0x53f0ea7a154ec2a9,0x6a8a1550c2aa103,0x960d5242aa403547,0x55402aa68754c06a,0x82aaa8355406aa41,0xad0355906ab00d55,0x555c02ab80556c1a,0x112ac00d5782aae0,0xad6155a03ab28756,0x255cc3ab78956d0a,0x83abe8b57a0eaec,0xac7835881eb0a1d6,0x959b0eb2e256407,0xaa0eb4c256884acf,0xab64156c02ad6875,0xc0d6e06adb055b40,0x7103ae0875bf0ab7,0x3ae8035ca1ab8e1d,0xd075d70eba81d744,0x5e412bc21d7744ae,0xebd81d7ac1af407,0xec157d02af9055ef,0xd7f43afd075f80ab,0xc1b010b60106c000,0x68560b0ac101d81,0x56110ec200d83c1b,0xd0ac341d8584b0a0,0xc520d8905b0f8b61,0x58b81b158762a06,0xec1b1c8562f2ac5e,0xb1f0363c0ac78058,0x8964206c80158fc1,0x5716ca42d91cbb21,0xecca159844b2e0b6,0x2d9b82b35096670,0xa1c2b3c1f6750ece,0x1b460b68b06d1215,0xc896931ad240da44,0x6a00ad3c15a741b4,0x16d581daa82b5111,0x8635b003b5a196af,0xdb443b67856c91ad,0x44b73856dd2ada84,0x7a076f012dda1dba,0x370f06e0e45bdd0b,0x20ee3445c641b881,0xe5a15c9c6b928572,0x15cd88b998772f12,0x1c2ba1897400ee7c,0xba91574e12e922dd,0x97660aec22dd705,0x7312ee215db05bb4,0x6efc25dec3bbb897,0x61de242bc3857821],#[0xe446bc78578e06f1,0x3bcd877990af2e15,0x4817a60ef422de78,0x7b30af5255ea40bd,0xef7215edc2bda85,0x881df043bdf077bb,0xdf541be9857c732f,0xc1bf1037e106fac5,0xf9057f106fc86df8,0x180102ffe15fd0bb,0x507006160042c008,0x140e0202c030580,0x160342c060380b07,0x501c09838110b01e,0xc0b838160702a0e0,0x8781d0b036160603,0x260b048160882c0f,0xf05e1e0a85c14058,0x41e0e02c1a878320,0x1042c1f8583d0b07,0x2c24078450f08616,0x90584f0f09a1612c,0x8590b0ac1e1502c2,0xb0ba1616c2c2d81,0xca1e18c2c308585f,0xe1b83c3605868130,0x42c3c03874130e21,0x3f8187c0f0f60e1e,0x988003100061fc1c,0xa0b110162104c400,0x11c162380c460588,0x162543c49078900b,0x780c4e0589a0b130,0xc50078a00313c162,0x8b8a90b14a2628c2,0xb50f1641e2c02c55,0xb17c1e2f02c5c098,0x2163144c61858c10,0x34c5c670b8cb0f19,0x2c6f8b8dc0f1b026,0x7898eb131cc2e390,0x8fa0b1f0163cc5c7,0xf1fe163f81c7e05,0x8264100c8201901,0xe4301c85059080b2,0x2c89839100f21a1,0x8d839180f22c1645,0x591f072381e4700c,0x6032461e4881c900,0x254164a02c930592,0x164b82c970192c0b,0xd00c990593203260,0xc9b8193607268164,0x839380726e0e4dc0,0x3c0b2760e4e81c9c,0x727e164f81c9f019,0xc0e5102ca1059410,0x5284ca4839470b28,0x1ca8859500729c16,0xb059540b2a80654c,0x95d072b6165603ca,0x72c2165801caf05,0xce1e5942cb203963,0xe5c43cb70796a132],#[0xc3cbd039770f2e81,0xc2099810f2fc1e5e,0x398b0b312166201c,0x103322066383cc68,0x3220e6440cc88199,0xe6541cca819920f,0x640ccc819970b32c,0xccd8199b03332166,0x199d073380e66c1,0x9f0733c0e6780ccf,0x33400e6800cd0019,0xa0e6883cd0839a10,0x6a00cd3839a60734,0x2cd6039a90f3500e,0xa059b10f35e166b4,0x9ba0f370166d82cd,0x737a166f40cde81,0x82067040ce0039bf,0x67081ce1019c1073,0x2ce2019c3073860,0xe5079c80b38c1671,0x39ce0b39c067341c,0x60b3aa0e7444ce80,0x3b4167602cec019d,0xe7800cee099dc03,0x8c0cf1039e1073c0,0xcf2839e30b3c6067,0x839e9033d2067983,0xed073d80e7a82cf4,0x73e60e7c81cf7099,0x6067e81cfc839f41,0x7f41cfe039fb073f,0xcff859ff033fc0e,0x105a010740206804,0xa0a0b4120e8105d0,0x34221e8383d0605,0x2a1e8540d0a03a14,0x68780d0d87a180f4,0x2d1105a200b43c1,0x1583a290b44c1e89,0x9a3c1746e2e8b0bd,0x41749a3e9148d208,0x4ca2e9805d2c8fa5,0x569e07d388fa6a1f,0x480d4901a89274fe,0xd4d01a961352426a,0x83a9d0b5341ea680,0xaa1754836a804d4f,0xf56e0ead42d578da,0x82eaf47d5d85ab80,0xb344d6603ac90f58,0x4d6d85ad41f5a21e,0xd83af90b5c2c6b74,0xb03076001ebf04d7,0x761a1ec187d8205,0x322ec4c6d8885b10,0x6ca05d9011b1e0b6,0x2d9b83b2f2365a1,0x9f03b3c0b67416ce,0xbb430b6840ecfc3d,0xf0f6981ed282da28,0x6b00ed543da907b4,0x1ed882daf87b591b,0xa42db385b67036c8],#[0xdb705b6d076d616d,0x9b73076e40edc02,0x7c0b6f416de02dba,0x770026dfc1dbf03b,0xc06e180dc283b840,0xe1c3dc303b860370,0x1dc785b8c0f71416,0xa83b940772416e44,0xb980372e0ee581dc,0xb73616e681dcc05,0x440ee841dcf85b9d,0x6e940dd185ba3037,0xc2dd485ba70b74a1,0xd681bad0375a06ea,0x1bad0375a06eb40d,0xd0775a06eb40dd68,0x7620eec01dd705ba,0xeedc1ddb03bb213,0xf41ddd07bb907770,0xde083bc00777c16e,0x1bc6037861ef081,0xc70378e06f181de3,0x378e0ef1c0de381b,0xef200de401bc80,0xf301de505bc90779,0xde681bcd0379a06,0x703bcd0779a06f34,0xbd00379e0ef3c0de,0xb7a816f4c1de807,0xb606f681dec05bd6,0xef6c0ded81bdb037,0x80def01bde037b61,0xf083bdf0b7bc0ef7,0x5be3077c606f881d,0x8037ce0ef981df20,0x7d00efa00df401be,0xefa41df481be903,0xbc2df685beb0b7d4,0xdfa85bf30b7e216f,0x85bf7037ee06fdc0,0xf9037f206fe40dfb,0x37f206fe40dfc81b,0x206fe40dfc81bf90,0xfe40dfc81bf9037f,0xdfc81bf9037f206,0xc81bf9037f206fe4,0xbf9037f206fe40df,0x37f206fe40dfc81,0xf206fe40dfc81bf9,0x6fe40dfc81bf9037,0x40dfc81bf9037f20,0xfc81bf9037f206fe,0x1bfa077f406fe41d,0xb037f606fec0dfd8,0x7f60efec0dfd81bf,0x6ffc0dff03bfc0b,0xfc1dff81bff037fe,0xe0103c01078000ef,0x1c04038080700c1,0x5078080f0100e02,0x78160f0281e0309c,0xc070380e0683c0c0,0x3c0e0703c0e0381,0x1e0883c100781e0f],#[0xb03c150782617048,0xc19038320705c2e0,0x3832070640e0c81,0x32070640e0c81c19,0x70640e0c81c19038,0x40e0c81c19038320,0xe81c1c078321f06,0x1c1f0b83c0f0741e,0x3038440f0841e108,0x84e070942e1185c2,0x70a01e1383c2703,0xac1e1503c2907852,0xe1701c2d078580f0,0x83c300785c170b80,0x3203864070c80e18,0xb86e2f0dc0e190bc,0x170fc1e1f03c3c0,0x1102e2183c420788,0x4e2401c470788c0f,0x683c4c0789807120,0xc51138a00f1382e2,0xb8ae1715c0e2a85,0xbe171742e2d85c59,0xf18c0e3103c61078,0xc1e3303c640b8c60,0x3503c69078d00f19,0x1c6f038da171ac2e,0x2078e4071bc3e378,0x8ea071d01e3983c7,0x1f1e01e3b05c7507,0xfc3e3f03c7c0b8f2,0xe4281c85039041f1,0x85c861f90c072141,0x900391e0f23c0e46,0x3924072441e4803c,0x81724c1e4903c920,0x2600e4b05c960392,0xe4c83c980793007,0xf05c9c0b93417268,0xca003940072800e4,0xb944072841e5003,0x4e0f2942e5203ca2,0xf2a80e5501ca80b9,0xe5601cab079540,0x5703cac0b958072b,0x3cb103962072bc2e,0x3039640f2c80e588,0x968072d00e5983cb,0x72d40e5a03cb403,0xd41e5a81cb50396a,0xe5e03cbb0796c2f2,0x1cbf0797c0f2f41,0xc2039820f3001e60,0x3984073080e6101c,0xa073101e6105cc20,0x31c0e6303cc50798,0xe6401cc70798e07,0x401cc80399007320,0xcc9079900f3200e6,0x79960f32c0e6503,0xa00f33c1e6685ccc,0xf34c1e6903cd1079,0x40e6a81cd5039a80,0x6a83cd5039aa0735],#[0x1cd8079ae0f3581e,0x9039b2073640e6c8,0x9b61736c0e6c85cd,0xf3880e6e8bcdd03,0x942e7203ce3079c4,0xe7403ce8039ce0f3,0x85ce9039d2073a40,0xec0b9d60f3ac0e74,0x79e8173c43e7707c,0x4073e02e7b83cf60,0x3f81e7e05cfa0b9f,0xe8181d010b9fe17,0x181d0303a060740c,0xd0307a060740c0e8,0x3a0c0f4141e8203,0x120f4201e8383d07,0xf4280e8501d0a03a,0x40e8603d0b07a140,0x8701d0e03a1a0f43,0x1d0f03a1c0f4380e,0xf03a1e0743c0e878,0xa1e0743c0e8781d0,0x743c0e8781d0f03,0x3c0e8781d0f03a1e,0xe8781d0f03a1e074,0x81d0f03a1e0743c0,0xf03a1e0743c0e87,0x3a1e0743c0e8781d,0x4174402e8783d0f0,0x45c1e8a85d1407a2,0x2e8c83d1903a300f,0xf05d1d07a380f468,0xd2307a440f4802e8,0x7a4e0f4981e9205,0x560f4a81e9483d28,0xf4b81e9683d2c07a,0x81e9883d3007a5e0,0x9a83d3407a660f4c,0x3d3807a6e0f4d81e,0xb07a76074e81e9c8,0xa7c0f4f41e9e03d3,0x75000e9f83d3f03,0x82ea083d4007a80,0xea283d4407a88075,0x81d4807a8c175180,0x4c03a960f5242ea4,0x3a9a0f5301ea601d,0x20f5401ea705d4e0,0x5583eaa83d520faa,0x1eac83d5903ab207,0xf01d5d07ab617568,0xd6207ac0175782ea,0x3ac60f58c0eb181,0xc8075900eb201d64,0x75900eb201d6403a,0x4eb201d6403ac80,0xb501d6907ad00f59,0x3d6b03ad6075a81e,0xd03ada075b01eb58,0xada075b40eb681d6,0xf5bc0eb703d6d07,0xc40eb881d7007ade,0xeb901d7203ae20f5,0x3d7203ae4075c80],#[0x7303ae6075cc0eb9,0x3ae80f5cc1eb981d,0xa0f5d40eba81d750,0x5e01ebb83d7607ae,0xebc81d7903af207,0xc83d7903af2075e4,0xd7b03af6075e81eb,0x3af60f5ec0ebd81,0xf80f5f00ebe01d7c,0x75f41ebe81d7d03a,0xc1ec181d7e17afc0,0xc303d8507b080f60,0x1d8803b100761c1e,0x807b10076200ec40,0xb14176241ec481d8,0xf6381ec683d8c07,0x483ec901d900bb1e,0xecd03d980bb2a1f6,0x81d9d03b3a0766c2,0x9d03b3a076740ece,0x7b3c0f6741ece81d,0x2076840ed003d9f0,0x6840ed081da103b4,0xed081da103b4207,0x81da103b4207684,0xda307b440f6841ed,0x3b48076900ed201,0x48076900ed201da4,0x76942ed203da403b,0x40ed585da90bb4e1,0xd685dad03b5a076b,0x5daf0bb5e076bc0e,0x80bb6c176cc3ed88,0xb7e076f03edd05db,0x76fc0edf81dbf03,0xfc0edf81dbf03b7e,0xedf81dbf03b7e076,0x1dc107b800f6fc1,0xc203b84077080ee1,0x3b84077080ee101d,0x40f7080ee101dc20,0x7142ee203dc307b8,0xee403dc803b8e0f,0x481dc903b9207724,0xdc903b92077240ee,0x3b92077240ee481,0x92077240ee481dc9,0x77240ee481dc903b,0x40ee481dc903b920,0xe481dc903b920772,0x1dc903b92077240e,0x903b92077240ee48,0xb92077240ee481dc,0x77240ee481dc903,0x240ee481dc903b92,0xee503dc907b92077,0x3dcd07b980f72c1,0xcf03b9e0773c0ee7,0xbb9e0773c0ee781d,0x21f74c6ee885dcf0,0x7905eef8bddc0fbb,0x4ef503de907bd207,0xa03df20bbde1f7ac,0xdf60fbec077d41ef],#[0x13c00277f04efc87,0x201f8304f0409e04,0xf85c5f0b03e130fc,0x3f0f05e1d07c380,0x160be261bc461f88,0x3e3407c64178c41f,0xc13c721f8d83f1a8,0xc8e1f90c4f2007e3,0xf93c2f2685e4a0f,0x580f2a05e520bca2,0xf2d07e580bcac179,0x81e6303cc01f9743,0x630bcc60798c0f31,0x3ccc079941f3281e,0x21f9a01f3305e660,0x9b80f3605e6c03cd,0x2f3801e7003cdc17,0xa85e730bce40f9c0,0xe7e07cf22f9dc2f3,0x3cfe079fc0f3f81,0xfe0f9fc0f3f81e7f,0x7a000f4001e8003c,0x80f4101e8203d001,0x4281e8503d041fa0,0x1e8603d0a0fa140f,0x80bd0e0fa181f430,0xd1807a300f4505e8,0x7a382f4605e8c03,0x480f4901e900bd20,0xf4901e9203d2407a,0x1e9203d2407a480,0x9203d2407a480f49,0x3d2407a480f4901e,0x407a480f4901e920,0xa480f4901e9203d2,0xf4901e9203d2407,0x901e9203d2407a48,0xe9203d2407a480f4,0x3d2407a480f4901,0x2407a480f4901e92,0x7a480f4901e9203d,0x80f4901e9203d240,0x4901e9203d2407a4,0x1e9203d2407a480f,0x203d2407a480f490,0xd2407a480f4901e9,0x7a480f4901e9203,0x480f4901e9203d24,0xf4901e9203d2407a,0x1e9203d2407a480,0x9203d2407a480f49,0x3d2407a480f4901e,0x407a480f4901e920,0xa4c1f4903e9203d2,0xf4a81e9503d280f,0xb81e9607d2a0fa54,0xe9703d2e07a5c0f4,0x3d2e07a5c0f4b81,0x2e07a5c0f4b81e97,0x7a5c0f4b81e9703d,0xc0f4b81e9703d2e0,0x4b81e9703d2e07a5,0x1e9703d2e07a5c0f,0x707d2e07a5c0f4b8],#[0xd3207a601f4c01e9,0x7a680f4c83e9903,0x682f4d01e9a03d34,0xf4f05e9c0bd3807a,0x1ea307d440fa802,0xa60bd4817a900f52,0x3d500faa00f5401e,0x40faa80f5483ea90,0xab41f5603eab07d5,0x1f5803eaf07d5c0f,0xb01eb40bd6417ac4,0xeb703d6e07ad81f5,0x3d701fadc1f5b81,0x7a0faf01f5d83ebb,0xfafc1f5f81ebe07d,0xc1f6085ec103d800,0x6303ec507d880fb0,0x1ec807d8e0fb1c0f,0xa03d9407b241f648,0xd9407b280f6501ec,0x7b280f6501eca03,0x280f6501eca03d94,0x3d9407b]],#[#[0x2fb0008bdc0000ff,0x62fe0018bf4004,0xd800a02a0020bfe,0x28ca800e04c0030,0x2a8038d0200c3368,0x1492c00498d80106,0x4018940005a4d40,0x6a53601894c006a5,0x8007a56c01c95a80,0x2c4d008b104020c3,0xc026c5a009316602,0xc96802af5a00a316,0xb810002d55c80a,0x93500c24b202e334,0x3494d80ca504032,0x13803894f00da538,0xebd3803cc5800eb,0x5900fc94203cf588,0x4402a01080780412,0x7804804e01181300,0x18d3204432a8108c,0x9012988204834e81,0xe64101398d404c62,0x405292c014196604,0xa53605494101524d,0x16a56405894e015,0x2508173d3805cc4e,0x6202a018007805f,0xc7806604e0190130,0x1b0d0806a32a01a0,0x2001c0d3806e34c0,0x7663401d18a40726,0xc07a64101e18d40,0x24b007e65901f19,0x2021250408293502,0xa94d022250c08694,0x808e959023253808,0x3160092c4e024310,0x263d34096f44025,0x2500273d3c09af4e,0xa203602800a809f,0x1680a60580290130,0x288cda0a032a02a0,0x5a8298d620a43408,0xac63602a98aa0a83,0xb00b065a02b99600,0xda4d40b493402ca4,0x102ea5000b893602,0xc94d82ea5300bc94,0xc096502fa56a0b,0x31340c4c41030b0e,0x3231680c6c59831,0xf640333d680cac65,0xcf26483349680ce,0x700d35650345572,0x360c700d60400350,0x5c03725300da64c0,0xe204003800a00df5,0x300e66400390ca00,0xb25000ea65a03a19,0xc03c31300ee95a03,0x202a83580780f355,0x80f631e03d00d20e,0x18a40fa62003e0ca],#[0x3719040fe63503f,0x92c040993c10064e,0xf0941041a4d4104,0x53c10a94e0422534,0x44494010ec4e0432,0x4c04480a80d801c0,0x1232a8360c700f60,0xa011555c83d8d021,0xe013011603603900,0x8458cda0e432803,0x864c04619020f834,0x11c940046996a11,0x30e011e95a847253,0x495570122c59048,0x94e83e8cd00fa040,0xfc04c04a4940126,0x53012a94083f0d00,0x4bd57012c95a84aa,0x3683a0ca80e602a0,0x3292c04618a81303,0x413693704d24d81,0xf253813a94d04e25,0x905030e013e94f04,0x6c4f0513104142c3,0x14b2500523d3814,0xd020da32803f813,0x4aa4d014c342837,0xc42054256814e94c,0x156f440553168152,0xa815b55c0563d34,0x3a8ca810004003a8,0x2c04698aa1003348,0x5e941057a4d415c9,0x6816295a05825361,0x9d572164f5a05931,0x48408d0010204c05,0x94c054250012c93,0x2104334041010215,0x253a13294004ca4d,0x3b00d0169250057,0x34283c0d0010604c,0x13894c04718d016a,0x16016cc4c057a56a,0x5cbd34170c5a05bb,0x40042013017555c0,0x3a94c04ea5021083,0x216ec4c05bb1021,0x9a4b210a33404281,0x5524d413c93404,0x6c4c855250613c94,0xee03485dbd3017,0xd020ee334043013,0x4fa50011e634843,0xc40058256213e94c,0x10e04085c3130170,0xd30176c4c8522500,0x3c80d80de02a05e3,0x368378ca811004c0,0x1462a8440d020f23,0xd412892c04918d81,0x6a50414a94004ba4,0x8856a53614a94c05,0x4c4d05d3104168c3,0x417c62005e80a217],#[0x990818064105f98a,0x61a508184643060,0x34062bd34188f44,0x18c95885f0ca017c,0xd6418ef448633160,0x64a50017e0400643,0x41065a53819494c0,0x9d250066bd60198c,0xd0180040067c9641,0x525001949348600c,0x48683d601a0c5886,0x29408608ca018203,0x21a2c4006925601a,0x1001a6f58869316,0x65a4d2184334061,0xf6406a3192196940,0x18603406ac9921a8,0x1601acc40068a500,0x6324b01b034e06bb,0x42068250619a9350,0xb294f06a250c1a49,0x101b4c4e86bb1081,0xec9401b8f4f06dbd,0xc8620cd018804006,0xc94106724d418e92,0x21b6f5806db16219,0x24b218a334062810,0x867a50419e935064,0xc5a06aa5341a694c,0x1bf55c86f3d681bc,0xd001c204c0700040,0x7200701c63580710,0x5807318d01ca04c0,0xca01e87080481ce6,0x741d2314074010a1,0x60cd41d63290750c,0x770d341da34307,0x263507818a41de62,0x81e664d079190c1e,0x3d141eaf4407a310,0x7c01381ee04007b,0x25007d31381f2c40,0x1d234007481001f7,0x8d21d434c0750132,0x7e80da1f864007e1,0x4c8710c701d604c0,0xfc64007e18a21d83,0xe020093607f99601,0x701301c601c080b0,0x48770d321c631c07,0xe04087f99001fe63,0x81cc0288778d001d,0x8d301e004c08100d,0x822530206940878,0x9588822500208934,0x20cc40083250020a,0xca01e604c07380a2,0x82a5321e634c8738,0x4008325021f23400,0x12042084004020ec,0x821634008501302,0x7250821a3580860d,0xc0883d1021ec5808,0x604c089010822201],#[0x822a63408a0cd022,0x316022e65808b190,0x8d0048232f4408c,0x4208e00d823601e,0x23e31d08f0c5023a,0xcd42423290900ca0,0x920d0c2463370910,0x29093188024a34d0,0x5263609418d424e6,0x3425664309518dc2,0x7253025a93609619,0x3098310825ec3809,0x6f450993d10262c4,0x826a04009a00d826,0x18d826e32809b013,0x9d30e027295809c,0xc4e09e3104276c40,0x21001009f494027a,0xd6023404c09f8078,0xa125082826420a00,0x1c0a23d10286c580,0x3604c0a280a82220,0x28e6340a30cd02,0x519602926420a419,0xd0a6250829692c0a,0xec580a7256429a94,0x82120120a83d1029,0x13823804c089007,0xa90c742a231409a,0x3350aa0ca42a6328,0x2ac3590a08d042aa,0x8d02b06290ab9880,0xa619042b46350ac9,0x4e0ae24d02b66590,0xbec4e0af25602ba9,0x782140120b049402,0x10c502c204208980,0x90b20ca02c631d0b,0xe3370b30cd42ca32,0x2d234d0b40d0c2c,0x18d42d66290b5188,0xb718dc2da6360b6,0x9360b819342de643,0x2e6c380b925302e2,0xd142eaf440ba310c,0xbb813826a0400bb3,0x580bc98d82f03280,0xf8c410bdb0e02f49,0xd823c0400bec9402,0xf18d82c43400a88c,0xc0c030e02fe94c0b,0x634c0a90d0823e04,0x83046400c098d02c,0xb1603089420c1990,0x8a007830cf440c2,0x31e09b8108240040,0x2c83400a98cd828c,0x8a830e6200bc0d08,0xc518d431262b0c41,0x410c618dc3166360,0x1e64d0c7190831a6,0xd432292d0c824b03,0xa250c3269370c924,0x10cb30e032a94d0c],#[0x2c430cc310832ec4,0x824204c0cd3d1033,0x98a02ca34c0aa0d0,0xce19083366400c0,0x9420cf24d833a658,0x342c580d030e033e,0x70346f440d13164,0xd20d0824404c0858,0x340c118a02cc34c0,0x4c9420d299603366,0x70350f440d3b1603,0xa8d0024605808600,0x80b38d6028234c0a,0x26640ce18d030662,0x30894c0d5250035,0x813021a01c0d5b19,0xab0d0828031c092,0x6400ce98d02d234c,0x3589420d4990834a,0x10035af440d0b160,0xb50d002ae3360930,0x380d7256030e6280,0x4e04c08a80a035ec,0x302b03420a38ca02,0x8a5083609400b58d,0x90d9b16036494c0d,0x4c0dabd10368c5,0x36c3420a40ca025,0x24d03146340b60d3,0xdc316036e94c0d8,0x4e094813021c01e,0x2b23340a10c78270,0xd382da34c0dc8d08,0xc598a02fc6200bc8,0x410d518d433e6290,0x749340d619643086,0x6037894e0dda5083,0xfb13837cc4c0dea5,0x808b00a03812500d,0x43400a48ca025405,0x2dc3580a60d302b,0xa5903629340c618d,0xc698d0384c640e0,0x9580dba500364934,0x31c6280e23160386,0x10038c9580e2a500,0x96013022e0280e3b,0x4c0ad8d082943280,0x829420c798d02e03,0x10366c580e1a5303,0xe0cd025a04c0e43d,0xc0dd24d02e234c0a,0x89360ae8cd8392c4,0x394c380e2a50037,0x8078398c410e5b10,0x97010023002a087,0x32a0a18c78272042,0x2e43400af0cd829e,0x8a42fe6200bd0d08,0xd598dc34e6350c29,0x4f0e6993834264d0,0x709350d724b039c6,0x43849370dea4d83,0x9a53438c9420e225],#[0x10e830e039e94f0d,0x6c430e931083a2c4,0x3aac4f0ea31383a,0x49403aef4f0eb3d1,0x8c80a822001e0ec,0x31e09d010825e040,0x2e63400a80ca8288,0x8a43006200bd8d08,0xd198d432c6340c31,0x350d7a4b035a6590,0x94c420e4256436a9,0xd03b2f440e831603,0x4b10037c9400cb98,0x409d81003a2c580e,0x6c400e3a50033063,0x27804c0e9316039,0x98d02f834c0af8d0,0xe6313037e9400cc,0x6340b00d083a6c64,0x3acc580e02508334,0x1003b401c0ecbd10,0xee8c703b80580ed8,0x640ef99303bc3580,0xc4f640f0a5303c06,0x3c80280f1c9903,0x38ca03cc0580f281,0xc0f499003d03580f,0x89640f5a5003d464,0x3dcf640f6b1303d,0x80aa3b601e0f7c99,0xf881383e00348f2,0x34e0f98ca83e431e,0x3ec6290fa98803e8,0x9043f06350fb98a8,0xfd19643f264e0f09,0x410fe24d43f692c0,0xfc94e0fea5343da9,0x38400c4e0ffa5643,0x1c964405250100bd,0xe8f300aa3b801e10,0xc32a1028c7840804,0x4106201038d3840,0x98a841462910498a,0x10698d4418634105,0x659107993c41c641,0x424935108a4b0420,0x56442894f109a504,0xbbd3842cc5810aa,0x3410cc9444312501,0x3634c10d01323e20,0x43a63410e18a04,0x3d3043ec6410f19,0xc110bd90402f5811,0xa0580f901303ba01,0x23e43408ee8c7040,0xbd904446649028d6,0xf380a2447264111,0x32810301603e604c,0x40c3588f98d023ce,0x50244864c1121902,0x13259244a94c112a,0x1e913c99044ef641,0x5004e0f400a83bc0,0x3a3d032a8ef0c784],#[0x518a04526209140d,0x411618a845662911,0xa64011718d445a63,0x445e64f917190645,0x24d446292c118196,0x119a53e464941119,0xf5811ab160468959,0x46f25111b494246a,0x16843604c0fa0100,0xd8d323e833411c0,0x3411c98a247035a9,0x76c6491d19004746,0x303ea04091dbd904,0x40d323ea33410401,0x811e316045264c90,0x804e1048132478f5,0x243834e9048d3043,0xa4b047264e115193,0x91f250447c93511e,0x25091fbd3847ec4e,0x3ec04c120c964481,0xd623ec3401050160,0x2125004566589050,0x64121bd9248494c1,0x160580fb81324872,0x624163588fb8d004,0x2253048894011619,0x4922b13048ac4092,0x202a923499048cf6,0x843a04e10601303d,0xd3848e3368f50ca,0x116993044862a90f,0x93512424b047464e,0x494937124a4d848a,0x53849894d125a504,0x27b0e049c959126a,0x4f128b1044a0c391,0xa8f4e129b1644a4c,0x644ad25012abd604,0x681603f004c12bc9,0x88f08d023be32810,0x4934117196241c35,0x4b296412c253048,0x81004b726412d3d9,0x12e31923f23340fc,0x2812ec9924b8f64,0x4200580fd01303c0,0xd623f43408f00ca0,0x1819604446289080,0x6492ca5304b29401,0xf604092d49904b4f,0x323f633410881303,0x424d046264c9088d,0x412f319249094012,0x804c0f580d24bcf6,0x23da34010901603f,0x196044a6349098d6,0x122a500488934119,0xc4c925a5304be942,0x4c4f64130b1604c0,0xd003fa04c131c990,0x2625304989408fe8,0x64930b1304c2c409,0xcb264132bd904c8c],#[0xd23fc3340ff01024,0x3313249a940126a4,0x49333d304cec6413,0x803413449924cef6,0x42a0580ff81303d,0x8d623fe3408f60cd,0x11a196044c63490a,0xc58927253049c940,0x4c52641313d904c8,0xd6244034c1000102,0x2a250047e9349008,0x64134bd304ccc4c9,0xdc0360f100a84d4f,0xa843e04e10b01303,0x8d3a3de3368f18c,0x611198a84d635a91,0x664e11a993044e63,0x848693511e24b047,0xa5064aa94012324d,0x12d25644b894e92d,0xc38136a56c4d895a,0x4cac4d931b1044bc,0x16c4c4c59133b138,0x37bd6a4d4f4e1373,0x5c138c96c4e12501,0x434010101304e55,0x304ac94012024d24,0x849904e0f6492b25,0x49018d0040604c93,0xe94c12ba50048293,0x4d0c5812ea5624a,0x8d004e8010139c94,0x13bc9404ec64013a,0x25013a00d04f001e,0x4f494213a80d04f3,0x9404f8f4413db108,0x3f49404ec03413ec,0x1c13b81004e601c1,0xfc94c13e99304f23,0x3a4fe34013f8cd04,0xa4d05026401400d,0xe141807050525094,0xa64e94098d050834,0x850f250143250050,0x8cd050603414400a,0x1458d38514340144,0x94d146a4b0518640,0x4fe01c147c94051c,0x93851231c14800d8,0x49b104524c381489,0x1c93f80705292501,0x2c64214a98d05143,0x853094214b99385,0xdc940534f4414cb1,0xc14200d050001c14,0xa64c14e18d051631,0xa50203414f250053,0x193852a64014f80d,0x150b10454094014e,0x63414280d0545250,0x53a64c14b9900522,0xd0502028151a500,0x4f19385183281430,0x50151a5385409341],#[0xe04014100a05492,0x305286401478ca05,0x2313054494014d99,0x4153007854a01215,0xc3291540c7454e31,0xc55234213b0cd64e,0x18a45566201550d0,0x156190450c635943,0xf44157190c55a642,0x56001e93a004055e,0x7056325015280d0,0x5300d056402a9418,0x4015a18d056634e1,0x6c92c15a99385186,0xa057125015ba5345,0xd3d1057264215380,0xe15d98d055003415,0xa01c15ec94057864,0x57c03693b00d24e,0x24d857e64e15d98a,0x16130e058294e160,0x289420078587250,0x5886201598c78552,0x90453c63516298a4,0x64253858e64e1631,0x2815500d05932501,0x5602815f98d05786,0xd0594f4416219085,0xa0ca059603694300,0xc150250058a64e15,0xd250166a53859894,0x59893415600d059,0x98a457262015680a,0x94280a059e940160,0x64c15a8ca055c034,0x546940166a4d058c,0xaa4ee01e167a500,0x588c7855e0349438,0x2915d188057032a1,0xfc64116198d457a6,0x459c93516524b04,0x800724f001015225,0xc13c807256004016,0x234093c8c7056204,0x5a2028944007256,0x8d305a4340959010,0x16a99305a8640169,0x2a14480705ac958,0x5a632a9450c705a4,0x9385b064016b8cda,0x6da5345b492c16c9,0x5016eb1045b8c381,0x6604014580705bd2,0xd25663349458c705,0x19325be64016f98,0xa15a01005a802a17,0x23369460cd25aa32,0x5be64e96c19005c,0x31045c694d17124b,0x15a81005cb250172,0x64016c98d256a334,0x51a02817019325b2,0xcd251a32815b0100,0x6d19005b463495b0],#[0x2897125005c49349,0x6e04c16b00d051c0,0x25ac3349470ca05,0xd99305b664095b8d,0x8971a5305c694096,0xe32815c013051e02,0x5bc64095c0d0251,0xa5305ca94096f193,0x95c8ca0572034972,0x33415d01005cd254,0x5ce33615d8102574,0x9405d2c4117430e0,0x5e0cd05780401754,0x4095e8d0057a04c9,0x2001e97525305d49,0xa85d662016b8c785,0x6990653063517618,0x177a5045dc92c17,0x292c1758ca85e125,0x85e6f4417924d45e,0xa4b05e83361760ca,0x17ba5045ec94017a,0xc4117cb0e05f094e,0x52c32817dc9405f4,0x1305f894c94c0d02,0x4a8ca05fc04217eb,0x3616c18a05da3369,0x94e17fa5305f89,0x605250180b0e06,0x23104606c3817fa5,0x18324d460a92c18,0xe32814880a060ec4,0x860094016c98a252,0x18aa53432a14900a,0x180a4d45e292c16e,0x94a182a508606941,0x5dc334184bd10610,0xa8614c4017aa4d0,0x778cda53232a1498,0x3417924b05ba62a1,0xee93617ea4d45ec9,0x3860894d185a5085,0x63138614c3818325,0x17c24d061b25018,0x802a183a500618c4,0x85e033694d8ca852,0xa4d85e692c16f18a,0x184b0e060494117d,0x62815f013061ac41,0x61c04218719305ce,0x50861e9361870cda,0x88b0e062094e987a,0x401894942622f441,0xf4328160013057e0,0x626c4c187a5324,0x1010062094016081,0x17424d24f832816,0x293493d8ca062294,0x58604c189b1005d,0x24d24fc34093e8ca,0x16200d062494c175,0x4014e00a2588328,0x5be62894f0cd058a,0xa062a94c18a2500],#[0x4e8ca058c04014e8,0x3417018a258c3349,0x8e03498aa50062a9,0x3062c94c9638ca05,0xb253059003498b31,0x4164810062ec4c18,0x4334165010259233,0x25e6940179a4d259,0x8ca059604c14f80a,0x18c25325fc64c170,0x421500100632958,0x6303369500cd2630,0x10063525018a2538,0x7fa5006323361660,0x341668100636c419,0x2a94c98025025463,0x605c863415080d06,0x7013054403418db1,0xc17298d254834016,0xe03418d313260494,0x4638314983a4d059,0x8cdc63c33618e8cd,0x190b104640c3818f,0xc4d19130e063801c,0x64a6421921900646,0xa064ef4d1933d10,0x8f007064862818e8,0x28194b1306506341,0x54f5819298a063e0,0x8064002819418d06,0x80a064c62919118,0x19398a464662019,0x694e195190465264,0x865a34e196494065,0x494065ec38197253,0x9910ca0644034198,0x34997b16065e958,0x662f449918ca0646,0x4d46480341993d34,0x9280d0668c4c199a,0x4c19b3d6066ac581,0x6894019b81386669,0x40670f4419aa5086,0x8a50064c04019cc9,0x1938100670f5819,0x893419b253066494,0x67494c19400a266,0x8ca065203499d24d,0x99db13867694e994,0x334195010266a934,0x66c94019b24d2654,0x8a465a62019d24d2,0x9eb0e067864199b9,0x2c19f313067834c1,0x7ec3819f250465c9,0xb067a34e1a031046,0xfb13a670935197a4,0x81a0313068325019,0x325099cb104660c3,0x67694019580d068,0xd0065804c1a1313,0x1a20130686034996,0x401a300d868af44,0x690c381a398d8686],#[0xd306923281a20100,0xa48100696f441a50,0x111a600206940401,0x9e0291a7007469a0,0x506a204d1a800d46,0xa0ca46a631d1a90c,0x61ab0d346aa3351a,0x80361ac30e06ae93,0x69a0421acb0e069,0xd086b63341ad0ca,0x9a180406baf441ae,0x3341ad0c7069c042,0x6c034c1af8d086bc,0xd106c492c1b098a8,0xa781086c80361b1b,0x4c1af0ca06b631c1,0xcec381b318d86ca3,0x706a00401b43d106,0x48d606be3281ae0c,0x81a8810a6880101b,0x23421b28cd06c032,0x6a40361b53d106d,0x18d06a60421b5b0e,0x1b73d106da6421b6,0x421b780da69201c,0x6e0f441b618a06a8,0x9606da6281aa8100,0xab010a69401c1b89,0x361b93d106e26421,0x9601e9a280486ae0,0xa46ba31d1ac8c526,0x50d346d03351b18c,0x51b718a46d66201b,0x401b919346e063,0x26e69361b999086b,0xa4d26e8f441ba30e,0x9b980d06ea0361ba,0x401bb00a86e8040,0x6ee92c9ad8d006b4,0xc726c804c9a30040,0xbc8d606f03401bb0,0x401bc00a86f46281,0xbc3409bc0cd86bc0,0xb26f66361bd98aa6,0xc80aa6f8c381be24,0xa9b28d006c00401b,0x40281bf24b06fa62,0x268e31c1b081306f,0x99606f66409b30d3,0x9a40c706c40401be,0x6341bb98a26ce340,0x6de04c1bf19606f8,0xa870064c1bf9902,0xbf8cd86d80401bf8,0x361c000aa6d83409,0x694c1c118d87023,0x70a0341c230e07,0x398d070c0581c081,0x61c480d07109581c,0x86361c5813071403,0x71cc381c6a53071,0x81007200361c7bd1,0x1c925307226361c4,0x401c280d0726c38],#[0x7286341c50130702,0x10070c0361caa560,0xcbb0e072c6361c58,0x4c1c380d07040101,0x2c3581ca0cd07180,0xd87060101cc25607,0x90cd071a0401c400,0x81cc24d872a3361c,0x80101cd4940732c3,0x72e3581c7010070,0x18807360281ccb16,0x1cf190473a6361ce,0xc381d0253073e64d,0x7463281d100a0742,0x5607483581ce8d00,0xd38ca074c0281d2a,0x4c1d48d307503361,0x58f441d5b0e07549,0x7440361cd80407,0x70d3075a3361d301,0x81d8253475e92c1d,0xe0401d180d8762c3,0x76694d1d9253074,0x13073a0401da30e,0x1daa56075a3281d4,0x3281d48100748036,0x76cc381d9253075c,0x10074a0361d00070,0xda98d876e34e1d50,0x381dc193876464c1,0x4201c1dd4940772c,0xd07623341d581007,0xcb16076c6581da18,0x61de0cd877604c1d,0xec381df253077a63,0x7820281e03d1077,0xcd87863341e10ca,0x1e3188078a34c1e2,0x94c1e4193478e636,0x796f441e530e0792,0x7079a0111e60020,0xe800a479e01d1e70,0x141e881347780351,0xa83281e98c747a43,0x3478e3351ea8ca47,0xc19307ae6281eb0d,0x81ed3d107b29421e,0xa01c1ee00447b600,0x47be0291ef00747b,0xc507c204d1f000d,0x1f20ca47c631d1f1,0x34d1f30cd47ca32a,0x7d264c1f418a87ce,0xe07d69361f524b0,0xed80d879802a1f63,0x2c1f719007da32a1,0x9a0361f830e07de9,0xd07e23281ee01087,0xa0d087e63361f90c,0x81fb25307ea6361f,0x20121fc3d107eec3,0x7ba0361e700a878,0x8c7c7f431e1fc8c5,0x1fe8ca87f83291fd],#[0x3411ff8cdc7fc32b,0x8046212009880800,0x8dc80862b20198a4,0x3a4b080c6412029,0x38204a4dc8109362,0x9e036205b0e4814c,0xd07e231c1ef01087,0x70d0881a3362060c,0x620818a881e34c20,0x694c20924b082263,0x82ac3820a253482,0x810882e03620b3d1,0x2060ca07e431c1ef,0x94c20c98d883034c,0x838f4420db0e0834,0xc707780401e800d0,0xe8d6081a3281f98,0x581fa990083c6342,0xe831c1f0010083e9,0x608403582070ca07,0x880d8776010210a5,0x42078ca07c20421e,0x34220e8cd883033,0x82694c21118d884,0xa8848f44211b0e,0x1fc8c707c40361e9,0xc3821324b084a64c,0x7a60361e1007084e,0x8d88506341f18108,0x15a5308546422149,0x44216b0e085894d2,0x5e0361e1807085cf,0xa07f83281f201088,0x8bd1086094c21418,0x61ea00a077a01221,0xa3141f2810886403,0x482231d1fe8c707d,0xd347ea33520f0ca,0x21a18d8866628211,0x1c21b3d1086a64c,0x78e0401ea80d0788,0x9608526281ff0ca0,0xf3010087095821b9,0x5821518a07fe3281,0x8a01c21d25608726,0xa07ce0421eb00d87,0xc990886e6362000c,0x421db0e085694c21,0x421eb80a0878f4,0x877c01221998a07d,0x80d87b002a1e4807,0x1fb0c747dc3141f4,0x33720f8cac834329,0x87a3422098d04842,0x8a484a62021f0d0c,0x1c18ac86a62a2181,0x4321599048746372,0x8293622024b087e6,0xc88694222124dc8,0x330e488ac3822225,0x22243d1088ec4322,0x40361e5007877e01,0x7ee31d1f78c507d,0x8d3482a3292038ca],#[0x21698a484c620211,0xc38220253087664d,0x8103281f580d8892,0xca07b2034220a530,0xe000488849582048,0x141ed00d879601e1,0x143281fc0c747e03,0x3483833520b0ca48,0x718a484e6202120d,0xd21b18d886263521,0x2c38222a53087864,0x8163281f6010089,0x8ca089401c223256,0x226a500898658225,0x64c2278ca889c01c,0x8a4936228a4b08a0,0x708a8f44229b0e0,0x2ba4d08ac65822a8,0x4222700d089402a2,0xb232a22c0c788aa0,0x348b663522d18808,0xf24d08ba92c22e19,0x423025088be93522,0xe04022580a08c2f4,0x8c465822c8c7089,0xd089802a231a50,0x2320d388ac042228,0x934232a4b08c462a,0x8d0942233a4d48cc,0x9408d4f44234b138,0x2e8ca08a2034235c,0x2822b80d88ca9582,0x9a03423325308bc3,0x608c663422f8ca08,0xca08a4034233a5,0x822981008d095823,0x805823525608c232,0x8d8012236b1608d,0x98d88dc3361dd810,0x1c080408e0c38237,0x6342370d6077804c,0x70401023925608e2,0x8d08de3581de8130,0xc180408e69582389,0x361df01008da01e1,0xe8c38239a4d88e46,0x70801023ac9408,0xa31608e03581df81,0x23b8cd08ec03423,0x464c23c8d608f034,0x8f8c5823d99608f,0x81008ec01e1cd804,0x23f0cd88fa3341e0,0x63624018808fe34c,0x90664d2411904902,0xe090a94d24224b0,0xe101008ee01e2433,0x4124418d890e6201,0x1694c24519349126,0x7891ac3824625349,0xe8ca078604023c00,0xd247990491c62023,0x804c248a53092064,0x892495823f0ca078],#[0x8ca078a04023c807,0x24a18d892662023f,0xc38245a53092a641,0x78c0401ce007092c,0x8d090e6282400ca0,0x4ba5609266582471,0x281e3813073a01c2,0x2865824418a09023,0xa073c01c24c25609,0x498d090433423d00,0x824a996091e64024,0x60281cf8070932c5,0x9063341e401308f,0x7092064024518d,0x1e481008f802a1d0,0x63624898d093434e,0x93664e2459930924,0x50493093624ba4b0,0x4ec940938c3824ca,0x341e5010074201c2,0x2c65824698d090c3,0xa079804024e31609,0x6813093e64c24f0c,0x42508cd09403281e,0x4012251a56094463,0x8940421e7010074,0xca094a31e2520c5,0x2408cd494e329253,0x64d254988095034d,0x958f44255a508954,0xcd094031c1e78130,0x5798d095c3582568,0x4c1c280409609582,0x5a3282508c707a00,0x609446402588d609,0x8813070c01025925,0x2588cd095c3281e,0x95825998d08dc34,0x94831c1e9010096,0x813074601c25a196,0x244190096a6341e9,0x401c3804896c958,0x93c31422581087a8,0xca495e31d2530c70,0x598d349443352388,0x4c25c190896e6362,0xaa04c25d3d109726,0x6096a6282538ca07,0xb013074801c25da5,0x824a19009503281e,0x6281eb810096c95,0x871001225e250097,0x1087b00401d2807,0x2518c7493e314226,0x34d2390cd4964329,0x96862025e8d38960,0x8d497662925c98a0,0x5f250896c64d24c1,0x40260494097ef442,0x789402558ca089a0,0xd095832825f25609,0x802097e95825d18,0xd261807098401126,0xc03526280a498801],#[0x4990314263813498,0x8ca89943292648c7,0x2668d34998335265,0xc38267a4b099c64c,0x9a232a26080d89a0,0xe09a692c2691900,0x6a8ca098404226a3,0x4226b8cd89ac3342,0xb494c26c98d89b03,0x489b8f4426db0e09,0xe8c509860361d300,0x926f8c7c9bc31e26,0x432b2708ca89c032,0x9c83412718cdc9c,0x98a49cc621272988,0x27498cc9d062b273,0x92c27599049d4637,0x9dcc38276a4dc9d8,0xc70988042277b0e4,0x788cd89e033426a8,0x2a2798d309e43422,0xec92c27a98d89e86,0xe09f094d27ba5309,0x480409f4f4427cb0,0x826b0c7098a0421c,0x834c27d8d089e032,0x9fc94c27e98d89f,0x40a00f4427fb0e,0x2788ca09ae31c1c5,0x64028118d0a02358,0x98c040281a5609b2,0xcd09e432826c0c70,0x82a560a0835827d8,0x2826381087160102,0x233627e0cd09e63,0x30a0c6362820d08a,0x43d10a0ec3827ba5,0xc26e8c7099003628,0x6c3828524b0a1264,0x9920421d38070a1,0x1908a1a63628618d,0x2882534a1e94c287,0x422893d10a22c38,0xa186282700ca0994,0xd10a2894c2899908,0x65810871801228ab,0x1d2708c709a23142,0xb23352810ca49ea3,0xd8a2c6282830d349,0xca508a3064c28b98,0x81d40070a34f4428,0x665828698a09c432,0x99804028e2560a3,0x98d0a1c6282718ca,0x28f2560a3a658289,0x328266810875201c,0xa3a64228d98d89c8,0xd10a3ec38287a530,0xc68048a2c6282903,0x1426700d875401e1,0xfc32926d0c749a43,0x4a0a3372818cac9,0x10d0ca4234227b8d,0xa28a18a4a1262029],#[0xc63728e18aca3062,0xa466432879904a3,0x2508a4a93729224b,0x29430e0a4e943293,0xf44295310ca52c39,0x75601e1c70048a56,0xc749a631426780d8,0x7c8ca49d832826d8,0x292851880a0e34d2,0x4894c28f9934a226,0xd09da32829630e0a,0x78048a4a95828c98,0xd26a0c5075801e1c,0x43292770ca09b831,0xa1034d2800cd49f,0x98d4a24629285988,0x2901934a3463628a,0x4029630e0a5094c,0xa529582778ca09a0,0xd0a5c6582968070,0x978c78a5a0422270,0x352989880a6032a2,0x6892c2999934a646,0xa6cf4429aa4d4a,0xb9960a6031c22781,0x222800d0a7094029,0xe62a29c8d38a5c04,0x8a7693529d24b0a6,0x4940a7af4429e313,0x29a0ca08a203429f,0x63429a8ca0a74958,0x8a804029da560a70,0x100a7a95829b0ca0,0x688d0093c3281f68,0x2a1f700d0a7e64c2,0x7e62a2690cd093e3,0xd0a832502a024b0a,0x25309a63341f780,0x2500cd87e20402a,0x692c2a118d89aa34,0xa8ac382a22534a8,0xd00a8c3361f9010,0x2a430e0a8e94c26b,0x34c2508cd07e604c,0x7ea04c2a4a5609ae,0x8a09b234c2510cd0,0xfb0100a949582a11,0x3426d0d009463361,0x949362a498d8a8e6,0xa992502a5b0e0a,0x298d09b63401fb81,0xa1fc80d0a96c582a,0xa62026e8cd094832,0xa9e92c2a71934a9,0x8cd88b00421fd010,0x2978d089bc340252,0x6352a898d0aa0620,0xaa86422a998d8aa4,0x4d4aac92c2aa9934,0xacb0e0ab094d2aba,0x4c1fd8130ab4f442,0xb86582ad99009be3,0x707f80402aeb160a,0xd00abc33623e8c],#[0xc2af9900ab662a27,0xa0402b0a534ac092,0x894c32822c81087f,0xd089c23402b10cd,0x2b218a4ac6620298,0x9422b32500aca64d,0x75a01c2b43d10ace,0xcd08fc31c1ff0130,0x710d309023402538,0x4c2af98d0ad26582,0xd864d2b5a534ad46,0x75c01c2b6a4d0a,0x40cd88fe31c20001,0x62ae18a89c834025,0xc92c2b51900ad263,0x8adec382aea534ad,0xd88020341d7807,0x2548ca890831e22d,0x6202988cd89ca334,0xac662a2b018a4a9a,0x4b0adc64d2b818f8,0xb9b0e0ae493e2b8a,0x282730d008040402,0x60402ba2560aa06,0xa8aa26282738d008,0xb2534aea94c2a918,0x82740d3080804c2b,0xe9582b218d0aa662,0xa6434022d8100ae,0x78af09582aa18a,0x22e010880c0401d8,0x3402550cd890a31e,0xa9c6202998d089d6,0x8d8ac26352aa98a8,0xb61908ad66412b29,0x342ba24b0aba64d2,0xee9362bb24d4aea9,0x38af2c382bc2508a,0xe3d28af6f442bd31,0x620380d076201e2b,0x83342430c788ba03,0x8a9e62029a0cd89d,0xa4b0ade64d2ac98a,0x2beb0e0af294d2b8,0x63422f00d0acc634,0x95633422f8100ada,0xcd8ace63429a8d00,0xb418d8ab462a2560,0x382bda534ae692c2,0xfc3362060100afac,0xd8afe62a2780d00a,0x12530b0292c2c018,0xc2c230e0b0694d2c,0x234c2568cd081a04,0xa846402c298d09e,0xcd881e0402c3256,0x2c398a89e6340257,0xc382c4a4b0b10636,0x9e834c2080130b14,0x130b0e6582bf9900,0x7a8d3095e3342088,0x582a11900b0a6342,0x240402c5a560b106,0xd0a8662827b0d008],#[0x98100b126582c098,0x427b8d0096033620,0x69362c318d8b0463,0x82804c2c630e0b1,0x9900a8862827c0d3,0x27c8d0082a0402c1,0xc582c51960a8a628,0x82e04c1c80040b18,0xd60afc3282a30c70,0xc7a560b1c6342c68,0x402c68cd88300402,0x494c2c818d89f83,0x3072201c2c8b0e0b,0xe8d30b1c33420c81,0x82c81960b0062827,0x40401c90070b2495,0x9fc3402c78cd883,0x9938b0464c2a398a,0x2ca30e0b249362c9,0x401c98070b2b250,0xa9062827f8d00836,0x160b226582c218d0,0x588cd083a04c2ca3,0x342808d308dc3402,0x2801c2c32560b2c6,0x308e233420f01307,0xb1960b0a6282810d,0xc1ca8070b2e9582c,0x43402590cd083e04,0xa926282818d308e,0x2500b2e9342c3196,0x211013072c01c2a5,0x34c2598cd08de31c,0xb2c6342c418a0a0c,0x10072e01c2c5a560,0x838d008e031c2118,0x342c63160b146342,0x1233425a0ca884a0,0x40b3292c2cc1938a,0x50cd084c0342cd49,0x2cca560a9e62828,0x83402cd8cd885004,0x85204c2ce2534a1,0x8d3091034025a8cd,0x2cf2530b3a958286,0x401d900a0b3e94d,0x96c3362458ca0856,0x500b3a9362878d00,0xd980a0b40c382cf2,0x4c2460ca085804c1,0x3e94c2ce2500a203,0xa085a0401da00a0b,0x3160a223402468c,0x82af0ca085e04c2d,0x49582d09930b3662,0xabe6282d08cd8b4,0x8ca08600402d1a53,0x28a0d00b44336248,0x2502d1a500b4864e,0xac431c2190130b4b,0x960b4e6342d318a0,0x198100b5294c2d41,0x4c28b0d00b4c32a2,0x4e33425b8ca08680],#[0xa0b5494c28b8d30b,0xc0078b5694025c0c,0xe231010886a0401c,0x33625c8ca08e631,0xa6e34228c0d00b5,0x18d4b2e62929f988,0x2d61938b1664d2a5,0xf442d72508b5a940,0xb523362d84940b5e,0x530b549362b318a0,0x9c0d008c60402d6a,0x582d5a500ace6282,0xd062825d0cd0b5c9,0x86e04c2d7a560a,0x498a0a3634c24a0d,0xc1da80a0b3a9582b,0x63342490ca087004,0xa3834c24c0d0097,0x2530ad46282cea56,0x2cf2530b469342cf,0x94c2b698a0b62934,0x8760401db00a0b62,0x8d0a3e34024b0ca0,0x5e0cd0b40c582b79,0x341db8078b569342,0x3431e23200d887a0,0xd8a4233425e8ca89,0x218a4b3062029c8c,0x2d924b0b5862a2d,0xa94e2da2504b6694,0x8b6ec412db30e0b6,0xd0087c0402dc312,0x1dc00a0b26634291,0x34024d8ca087e040,0x77202a1cc8078a46,0xc788ca03622000d0,0x920cd093832a23a0,0x292a01880a743362,0x6464e2c61934a966,0xe0b4094d2cca4b0b,0x6a4d0b752502dcb0,0x2d8a4d08cc0342d,0x634025f0cd08ce04,0x8860342d724d0a7,0x100b666402930cd,0x2da1930a4e340222,0x9362db193897e336,0xb772502dcb0e0b5e,0x930a783402348100,0xdd00d873402a2db9,0x2a235813889004c1,0x8034224e8cd88ea3,0xb0a7c34e2958d309,0xaa504a989352a0a4,0x22d2b104b34c382c,0x72502dd3d10b60c4,0xb72c582be98d0b7,0xbd60b7ac582de013,0x2df8d00b7c010ade,0x102e09900b80358,0xb883582e18d00b84,0x130b7c0342e2bd60,0xe3bd60b8cc582e10,0x582e40d00b780102],#[0x96f582e53160b923,0x30b8604c2df80d0b,0x6bd60b98c582e40d,0xc2e20130b800342e,0xaf582e71900b9234,0xb9c6582e080d0b9,0xd30b8c31c2de807,0xade8070b986402e5,0x34c2e38c70b8a04c,0xb9e04c2e69960b96,0x902ba03402e80cd0,0xe93162ba29342e89,0x342e98072ba4f582,0xaa9402ea1962ba26,0xd0bae3402eb0070b,0xd3d60bb26582ec18,0x42eb0130ba60342e,0xa6402ee0d00bb633,0xbbef582ef3160bb,0x8d00bc03342e7807,0x2f19960bc46342f0,0x1c2f2bd60bc8c58,0xbc034c2ed8c70ba0,0x70bcef582f31960,0xee0c70bae04cae80,0x582f418d0bc234c2,0xa20342f53160bd26,0xbc434c2ec0132b,0x63160bd69402f419,0xc2ea00d0bdaf582f,0xc6342f18d30bb204,0xbd8c582f49900bc,0x8ca0baa0342e880a,0x2e900a0bd69342ee,0x6402f20d30bbc328,0xba40282f62560bd4,0xd30bbe3282ed0132,0xf6a500bce6402f28,0x422f78078bdc0122,0xe431d2f88c50be00,0xd6b823292f98c78b,0xa8d34be83422e08c,0x5aea98a4bec6202f,0x6422fb9904baa63,0x8bf49422fc9934bf,0x3d34bf6f44afd310,0x2ff2500bfa0402fe,0x34adf0040bf494c,0xba601c2ff8d60bdc,0x900c006342f780d2,0xf800a0c026582ee9,0x342f880a0bfa0402,0xe603430118d0be40,0xd2b7e01c30198d0b,0x21960c04628ae080,0xc302bd60be802830,0xe31c2fa80d2b8001,0xb9c64030218d0bf,0xca2baa0342fb00a,0x30318d8c06628300,0x34303a530bd6940,0xc10958303a4d0bee,0xd60c129402fc00a0,0xfc80d2ba80283053],#[0x403042530c023282,0x129402fd0130bfc0,0xd0bf6034afd00d0c,0x52530c0a64c2fe00,0x83060c70c1604030,0x40103072560c1a32,0xc20c583078d62b8,0x18d0c22334aeb007,0x30a1960c26640309,0x31c3058100c2ac58,0xc3095830b8ca0c2c,0x108c3494c30cbd10,0xd9880c2c3423060,0x4330e98d4c386293,0x40f4430fb108c3c6,0xc44634310bd14c,0x2b160c4864e31199,0xe3139900c4c63431,0x4c58314a4d0c5064,0x8c5602aaeb8078c5,0x8d08c2231e306810,0x31498a4c5862030b,0x63531718acc5a62a,0xc6264d318190cc5e,0x4d4c6692d31924b0,0x1b2534c6a94331a2,0x4531c3d10c6ec423,0x44628ae18070c72f,0x60c7664e31d1900c,0x198a0c7ac5831e19,0x831f1960c7463431,0x663431218a0c7ec5,0x2b8801c3203190c7,0x1900c786343078c7,0x31618a0c7ac5831f,0x6283090ca0c82958,0xc8463631498d0c4c,0x160c8894e321a500,0x98ca2bb0028322b,0x3431798d0c4e6283,0x506283233160c869,0x90c8893431818d0c,0xa0ca2bb2028323b1,0xe322b160c6263430,0xc042aed00aab8a01,0x8c2031e3240138c1,0x1880c3034230a8ca,0x31518a8c4a62930d,0x64d320190cc7e635,0xc9464f3249938c7a,0x50cc8c935320a4b0,0x25a53cc8a94d323a,0x44326b138c98c423,0xa0f4f327bd14c9cf,0xd0c3e628328c940c,0x90130c98c5831b98,0x431018a0ca634c32,0x234c3273160c7063,0xc7263431098a0c3,0x8ca0ca831c327b19,0x32b2562caa33432a,0x4eafe80a2cacc58,0xcb232832c0c70cae,0x160cb695832d0cd0],#[0x2c0d00ca804032e3,0x4032a8100cbac403,0xbec4032f2504cb23,0x2caa0403303160c,0xb0100cc295832d0d,0xa33098d0cb634032,0x8f5a331b100cc465,0xcba628aff00d0cc,0x100cc6c5832f98d,0x33018d0cb8340b2b,0x4c2ff8100cca65a,0xc1e34caff8cd0c1e,0xc70c2004c2e30072,0x88130bb601cae38,0x583331902bb831c3,0x403343d60cce6,0x32bba3343090130c,0x4b162ccc640b098d,0xc3008100cd4f5833,0x834cb008cd0c2804,0x2cce64033398d2c2,0xa2cd2f58334b16,0xaef8ca0c2a04c2ef,0x958b352502cd0640,0xcd80423358100cd2,0xc78cdc31d3368c70,0x388ca4ce03283378,0x413398cd4ce43343,0xec63533a98a4ce83,0x60cf095833b9904c,0xd3130cf494c33cb1,0xb368d08cda042b3,0x863533e18a4cf662,0x4cfcf4433e990ecf,0xd38cdc04e33fbd1,0xb401900d00634b37,0xf583413160d0264e,0xcde34e337813ad04,0x93ad0664034198d2,0x42a500d0a9343421,0x1eb433d60d0cc58b,0xc231e3380108bc00,0x82ce43423438caab,0x498a8d0a62934418,0x334598d4d1462b34,0xc92c3469934d1864,0xcd20935347a4b4d1,0xa534d24943348a4f,0x34abd10d28c4c349,0x31c3388138d2cf45,0xd00628b398d3ab90,0x960d3064e34b9900,0x4dbd60d34c5834c9,0x28b3a0d30ce804c3,0x3064034c18d0d026,0x72d38f6434e3192d,0xc98d2b9231c2e480,0x834d3162d3264034,0x63434418a2d34f5,0x2d3ac5834ea562d1,0xd38cea04e2f100a,0x34298d0d06628b3b,0x940b459900d3c636,0xd42c583502538d3e],#[0xd30cee04c3513d60,0x4618d0d08628b3b8,0x4035024d2d186403,0x46f64351b192d409,0xd2bc63282f180a2d,0xb162d1a64034698,0xa2e5007ad42f5835,0x631e33c0108bc802,0xacf2342af28caab9,0x18a4cf46203520d3,0xb4a18d0d0c62a341,0x64d34e190ed36635,0xd4c64f3529938d34,0x50ed4493534ea4b0,0x53a53cd4294d351a,0x45354bd10d50c4e3,0x59250355bd3cd54f,0xa2d5a34c3568130d,0xa9900d2a63433f18,0x8b54bd60d52c58b4,0xc64034b18d0cfe62,0x2d54f643553192d2,0x8c70d5c04cb2b810,0x3588cd0d60328357,0x40359b190d64964,0xcb03403578138cb0,0x138cb2040b578d3a,0x588d3acb43403580,0x4035ab160d68941b,0xb83403590138cb60,0x6ad6a634b598d3ac,0xd0100d6ef5a35b19,0x30d8100cf464030,0x804c33d9902c3634,0xcf864cb0e8d30c3,0xb102cba34035c250,0x3110130c0404035c,0xf583401932c4634c,0xd0464c3128130d74,0x130c06040b5d2500,0x419932c4e34c3130,0x4c35e3d60d769403,0x769403429930c520,0x30c5404c35ebd62d,0xeb102d7894034319,0xc3158130d7cc5ab5,0xf5835fa560d0e34,0xd106403160100d8,0x9930c5a04c360b16,0x361a500d8492c344,0x6583170160d88f58,0xd8d264362a530d14,0x8a2bd03283178130,0x5da4d0d1664c3331,0x58363a530d8a936b,0x92958363a500d90f,0x60d96c403653d60d,0x300a0d9af5836631,0x8af48ca0c6204c2f,0x294c3469930cce62,0xc640403643d60d9,0x8130d9cc58347190,0x3479930d9e058319,0xf643683190d84934],#[0xd2064c31a0130da2,0xd60da4c58361a4d0,0x5a1930cbc04c369b,0x3431b0130da8f643,0xa0c383499930d7e3,0xda6f583693100d,0x380a8d9694032f81,0xa36a8138cc00422f,0x23423600cdabd432,0x8d2864033418aacc,0xa4d4d8292c35a990,0x36324dcd8893635e,0x94d3662508d94941,0xd9cc3836b253cd90,0x134da8c43368b0e4,0x6c313cdaec4e369b,0x5036d3d3cdb2f443,0x9a94c36cbd60db72,0x32c7434c31d0130d,0xe3d60db8c5834b99,0x431e0130c08040b6,0x264cb1f0d32b9c33,0xc7a04cb6e3d60d3,0x2500d3464cae68ca,0xb1f8d32b9832836e,0x95835d24d0d3664c,0xc0a04036ea56adb8,0x900c82040b028cd0,0x30132d8293434e9,0x4c34f1960c840583,0xd604036fc990dbc9,0x32bd63343218130b,0xda4d0d3e64cb218d,0x235da500dbc936b5,0xe9403038102dbc94,0xdc2f583703162d8,0x98d0c8a04c2f600d,0xb642500d4264c334,0x34c2f680d0dc0c4c,0xd4464c33518d2c8c,0x508d7a94035e24d0,0x70b130dc495a36fa,0x34b040cd0c100403,0xc0c58b64a500d929,0x2d94940b703d60d,0x480d0dc0c58b70b1,0x4371b162d9693430,0x4040b71b102d9893,0xd9a934b050cd0c1,0x8d00d72934b66a50,0x3240100dc6c40b31,0x64cb6a98d0d48340,0xcc40423248100dc8,0x900dc834cb328d08,0x7124d4d6c6423529,0x58372b130d7c959b,0xcef563733d36daec,0xd4c64c3250130d,0x39930c9604cb6ea5,0x35f2592dac94035,0xa94c3541900c9a04,0x2db2940b6ba560dc,0x2500d6e64c332013,0x3288160dcc958b6d],#[0xf44b6db130d58658,0xdd4c3837498d8dd0,0x40dd8f44375bd10,0x761900dd63403740,0x3437480a0dd00343,0xd4034376a4d0dda9,0xb0dd803437580d0d,0x83d10dde93537724,0x2b7898a0de233437,0x6f4437918a0de234,0x2de03403780cd0de,0x10ade6934379990,0x37b1880dea33437a,0x1037c3d10dee641,0xdf2340b788ca0de8,0x8d0df234037d18d0,0x7d0d08dea01c37d9,0x4437d9908de46283,0xe663437c0070df8f,0xdfa03437e2502d,0x1930dfe34037f01,0x38080a8dfa01e38,0x892c3819904e0462,0x8e0cf44382a4d4e0,0x1904e0e62037f007,0x38530e0e12936384,0x33437a00a0e16f44,0xdea02837f8078e18,0x904e1a6203860d08,0x7b00a0e1ef443871,0x343838cd0e043283,0xee03438000a0e1a6,0xe103403818cd0d,0x30cd0df003438719,0x3879900e1634038,0x831c3770070e0201,0xe0a31c3778070e0,0xa8e0c31c378007,0x38930e0e22636388,0x62838a24d0e26f44,0xe1231cb778070e22,0xc72ddc01c38a18d0,0x780070e246343850,0x2838998d0e1631cb,0xf202838a98d2de20,0xa0de201c38b18d0d,0xa98a0e1831c37d00,0x3880d00e2c64038,0xe02a37900a0e2e64,0xe30f4438a9908e2,0x2500e26640b7980d,0x38b1900df602838c,0x32837e00d0de6028,0xe32f4438c24d0e1e,0xcd2dea32838d0108,0x8e1880e3634237a8,0x3638f3d10e3a6413,0x4234239030e0e3e3,0x50e340123913d10e,0xd0ca6df431d3918c,0x43928d08e4833537,0x63363908c70e4cf4,0xe3e314393b0e0e4,0x98a0e4834038d807],#[0x38c8048df6634b7d,0x31d3900c50e3c01e,0xdd8335b760ca4e44,0x8d6df86293939880,0x8c80d2dd001037e1,0x4c37f8d00e503343,0x34028b7a0040e526,0xe183343950ca0e,0xa80a0e5001e3958d,0x3950d08e5802ab7,0xef443971904e5a62,0xe5634038d80a0e5,0x98a0e38028b7b007,0xb7b8070e1a634396,0x63438e80d0e52028,0xdf001c3871900e5c,0x900e5e63438f00d2,0x983d20e3e01c3879,0x2c39880a8e400283,0x42028399bd10e649,0x70e6663439100d0e,0x50072dd201c3988c,0x4b758070e64628b7,0x601c39998a2dd803,0xe5431cb7d00a0e4,0x8070e6864038a98d,0x3958c70e48028b7c,0x1c38b18d0e68628,0xe6a64039a9900e4a,0x70e4e02839300a0,0x9b1930e2e6403960,0x40b7d80a0e6c02a3,0x5e328b7e00d0e686,0xe6e03438c2500e,0xc0d00e70334b9b81,0x39b8072dfc010b9,0xa01039d1930e7234,0xe76334b9b8072df,0x80d0e7001c39e193,0x39e9930e76340b7f,0x334b9400d2e7001c,0xe0001c39f1930e72,0xd00e74334b9480d2,0x9f1900e7a63439e0,0x1e39f8d00e020103,0x7631e3a000d8e720,0x4e8262039f8caae,0x23d10e8692c3a119,0x4b838c70e0401c3a,0x40283818070e8263,0x2e78328b840c70e7,0xc70e0801c3a1190,0x3828070e86634b85,0x31c3830072e1231c,0xe540343a21902e16,0xca0e56034b860ca0,0xa00d00e58040b958,0x34b868ca0e5a034b,0x5c04039e80a2e826,0x2e1c334b9f0ca0e,0x78cd0e5e040ba119,0x839800d2e88640b8,0x40343988102e6032,0xe8a6403998100e6],#[0x98a2e2263439f8c7,0x3a3a500e8c6403a2,0xf443a424b0e8c32a,0xe909343a28ca0e92,0xcd0e929403a38cd0,0x880072e28328b888,0x363a51930e8031cb,0x243283a5a4b0e940,0xa0e969403a198a2e,0x5a4d0e88628b898c,0x4b768ca0e929343a,0x8034b8a8ca0e2a03,0xe6a028b8b0ca0e6,0x1900e6c04038b810,0xb8c0cd0e30040ba5,0x9403a6a504e9892c,0xe983143a7b130e9c,0xcd4e9c3343a68c50,0xa60070ea0f443a78,0x403a8b130e9a01c3,0xa46423a70070ea26,0xd0ea26283a780a0e,0x880d0ea00343a918,0x43a9a500ea40283a,0xa92c3aa0ca8ea693,0xeaec383ab30e0ea,0xca0eae04c3ab00d,0x3aa0100eb00283ac,0xc383acb0e0eaa034,0xeb434c3ac8ca0eb4,0xd0eb80283ad8070,0xaf00a0eb60103ae8,0x103b00130ebe0343,0xc204c3af0070eb80,0x30ebe01c3ae8040e,0x80a0ec001c3b101,0x43b18ca0ec40343b,0x831c3b18c70ec833,0x8eca3343b28d30ec,0xb0e0ecc6203ad80d,0x3ae00d8ed002a3b3,0x343b530e0ed292c,0xed43343b38ca0eba,0xc78ebc0363b580a8,0xb71880eda32a3b60,0x343b830e0ede92c3,0xe231e3b000d8ebe0,0x40ee6c383b91880e,0x88d30ed8334baa00,0x83b30c72eaa0103b,0xc0103b90d30edc32,0xee03343b38c72ea,0x8070ed00103b98d3,0x3ba8ca0ee804c3b5,0x32a3b080d8ee802a,0xef0c383bba4b0eec,0xd30eda31c3ba80a0,0xb78ca0ed231c3bb0,0x283b50c70eee34c3,0xc40343bc0d30ee03,0xd0ee6328bab8040e,0x180d8ef202a3bc0c,0x43b200d0ef4c383b,0x201c3bc8c70ef463],#[0xeca0343bd18a2eb,0xd2ed0040bad007,0xbb58102ed23343b3,0x31cbba0100ef631c,0xeea040bac0040ef8,0x70ef834c3bd8cd2,0xb68d00ed80403bd8,0x1cbb78cd0edc034b,0xec3403b88100ef80,0x2eee3343b900d2e,0xf1930efa328bbc81,0xa3bf9930efa3283b,0x92c3bf98a8efc32,0xf0094c3c0bd10f0,0x80a0f063283c1193,0x3c21930f0604c3be,0x6283bf00d0f04028,0xf0c6403c28ca8f08,0xca0f10c383c3a4b0,0xc58ca8f1464c3c48,0x283c6b0e0f1892c3,0x1c64c3c58130f120,0xa8f1402a3c300a0f,0x830e0f1e92c3c718,0xc3c60130f22f443c,0xa04c3c400d0f1e94,0xf243283c82530f1,0x8100f240283c9993,0x3c980a8f2864c3c2,0x92c3ca18a8f0c034,0xf0e0343cb3d10f2a,0x100efa0283caa530,0xc100a0f2e64c3c48,0x283c50100efc0343,0x160403c180a0f2e6,0xa0efe0103c600d0f,0xb8ca0f1c0403c200,0xc3c780d0f000103c,0xc6403c88130f0201,0x4f3232a3cc0c50f2,0x1880f363413cd0cd,0x3cf24b0f3a6413ce,0x1c3cf9930f3001c,0xf340283d01930f32,0x108f360283d0a530,0xd018a8f3e6203d10,0x443d1a4b0f426353,0x4694c3cf00a0f48f,0x30f4a04c3cc80d0f,0x31930f4a01c3d319,0xa3d30d30f403343d,0x26203d40100f4e02,0xf5692c3d51904f5,0x1904f5a6403d630e,0x3d830e0f5e92c3d7,0x1c3d89930f4e01c,0xf6492c3d69900f50,0xca8f680423d9b0e0,0xda8d08f5a3403d88,0x443dbb0e0f6c92c3,0x5e3283d580a0f70f,0xa0f6c94c3d90d30f,0x98d30f603283d600,0x3cc80d0f6e94c3d],#[0x343d280a8f4e04,0xf7492c3dc9880f5,0x8d30f520343ce004,0x3d50100f3a0103dc,0x34c3d580d0f3c010,0xf5a0343d300a8f74,0xd0f5c0403dda4b0,0xd000d0f7694c3d78,0x283d900d0f620403,0x440103dda530f743,0x70f6a0343da00d0f,0xd9930f6c0343d180,0xa3dc0130f480283d,0xc92c3de8ca8f7802,0xf7804c3dfb0e0f7,0x8130f8264c3e00ca,0x3e11930f803283de,0x92c3e118a8f8232a,0xf8af443e230e0f86,0x130f8694c3df0130,0xe300a0f8894c3df8,0x143e40100f8e02a3,0x963413e50ca8f923,0xb0f9a6413e61880f,0x80c50f9ec383e724,0x3e90d04fa232a3e,0xa92c3ea1904fa664,0xf8c01c3eb30e0fa,0x9900fb03413eb8c5,0x3e38070fb4c383ec,0x3143e40070fb664c,0xfa66403ee8ca8fb8,0x70fbec383ef24b0,0xeb8ca0fa031c3e48,0x1c3f01930fb834c3,0xba34c3e88c70f940,0xa0f960283f09930f,0x10108fb03343e90c,0x3ed8ca8fb23283f,0x6203f18d08fa634,0xfc892c3f098a8fc,0xa0fccf443f2b0e,0x3ef0d30faa3283e7,0x3283e780a0fc894c,0xfbe34c3ed0cd0fac,0xd00fce01c3f2a530,0xf500a0fd201c3f40,0x83f61930fd63283,0xde01c3f70048fda0,0x4f940293f80074f,0x98d04fe43143f881,0x3fab0e0fe86363f,0xe04c3fb00a0fd201,0xff264c3fc0ca0fe,0x130fec01c3f5004,0x3fd9930fd63343fd,0x343fd00a0fee01c,0xff264c3fe0ca0f78,0xca0ffa34c3f68040,0xff9930fa23343ff0,0x113f78040fce0083,0xd60293e00074ff00,0x100032a3fe0104f,0x80071004c384008d],#[0xc4019930ffc31c3f,0xe64c3ee8cd0fe201,0x4fd80113f40020ff,0x8104f820293fd807,0x3fe8c510080423fc,0x3294018c7500231c,0xa6363ff8d04fc2,0x7100ef4440330e1,0xfa807100a64c3fa0,0x4040319310043283,0x1402840480710103,0x2101864c40580d10,0x7807501c01240680,0x140880a502001e40,0x831d4098c5102404,0x102c34140a8ca502,0xa4b103062a40b988,0x40d00a101201040c,0x64c40e0131036034,0x3401c405004103a,0x4103e64c40f0131,0x10013103601c4058,0x2840e007104264c4,0x3a64c41000d103c0,0xa104434c40680410,0x299310483344118c,0xc4118c7101e01c41,0xe31c408004104c64,0x102201c4140d3104,0x193105234c4120c7,0x4148cd102401c415,0x84138c7104a64c,0x3e01d4060045010,0x10903a04141080a5,0x130c750443144158,0x414150ca505031e4,0x5a62a416188104a3,0x905e92c41719090,0xb8071062f4441825,0xc40c007105864c40,0xe64c40c807105a64,0x90643403f3807105,0xc7901002a3f4007,0x41a24b1066620419,0x640419990106af44,0x120363f480a9068,0x90506e62041b0ca9,0x1d30e107292c41c1,0x4040500d907602a4,0x7cc3841ea4b10786,0xd107e64c3f500a10,0x580a108064c40580,0xa420993106c31c3f,0x832840600d8fd802,0x908033641f8ca907,0xb0e108492c42098a,0x41c8ca1088f44421,0x33441d0ca108494c,0xfda01e421a53107c,0xd0508a31440680a8,0x2424b108e6204230,0x1440700d8fdc02a4,0x963294250ca10923,0x509a3364260ca90],#[0x818a509e6204270d,0x842924b10a264142,0xa34c42a0cd10a6c3,0x8f8c01042b25310a,0xc7901e03642b80a,0x42c99050b062042a,0x2a3f780710b4c38,0xb831440800d90b6,0xe10bc34142e8c75,0xf800a0f8e01042fb,0x344300d30f940343,0x900104308d310220,0x790240363f880a8f,0x8cd90c032a42a8c,0xc42b19050c462043,0x801243230e10c692,0x102602a3f90078f9,0xc790b031d4228c5,0x4310d050ca33242e,0x92c43398c90cc620,0xd264c4248c710d0,0xc7909431c40a00d9,0x3599050d46404258,0x4c42e8ca109831c4,0x9a31c40a80d10d86,0xa8f9a01243699310,0x30c5102c0363f980,0xa42c8ca509c31e42,0x262042b0d050bc32,0x90d662943518a10d,0x24b10da63643618a,0x43830e10de942437,0x31440b80a8f9c012,0xc63414290c7908e,0x4b10dc6414331881,0xfa00a103002a438a,0x143fa80a8f9e0123,0xb43294298c790903,0x810c834142f8ca90,0x8a4b10e064143418,0x643900a903203443,0x832a4398c7903403,0x50ec64043a98810e,0xb0e10f092c43b990,0x43d0ca0fec02843c,0x3443d993106c334,0xfee02a43e1931036,0xca90fa31e40e00d8,0x4024b10fe62043f0,0x4c4398cd1102c384,0xf43283fc00a10fa3,0x310fc34c41b0cd10,0xa8ca106e31c44119,0x63fc80a90fe34c43,0x632a43b0ca103a03,0x110462a43e0cd90f,0xc71108c38441a4b,0x41c8c710ee33441c,0x31c441a53110034c,0x10234c43c8cd1074,0x710760104422531,0x430ca110a04c4390,0x3644280a910e64c4,0xec6404440ca903c0],#[0xa1114c38444a4b10,0x40d310e831c44300,0x644380a911664c44,0xc34041e0c7103e03,0x111662a4460d090e,0xbd1111cc38446a4b,0x43c0ca107a31c447,0x31c446a53111234c,0x11434c43c8ca107c,0xd0ff40284472531,0x3d99311203283de0,0x4c43d0c70f800284,0xf602844899311203,0x3107e31c3e080d0f,0x98d112262843d8d,0x443e193104003442,0x834c4200c7104203,0xff80283de80410f,0x193112032843f0c7,0x4400ca0f7c010441,0x3283df804110694c,0x10894c4450cd1102,0xd0904402a3fe8079,0x4a24b11266204490,0x4c4238c7112af444,0x2864c4240c711266,0x504603644b00a91,0xf00a1130c3844b99,0x444c9930fa20343f,0x601c44d193104803,0x904a0363ff80a8fa,0xa4b113463644c98a,0x3ea0071138c3844d,0x94c3ea807112e634,0x1306343eb0071136,0xc710ae01c44e2531,0xec807113a64c44b0,0x4241300d913a02a3,0x40f4444fb0e113c3,0xa10b43283ed00711,0xd804113e94c44c18,0xc4510ca114231c42,0xe036450807914634,0x9144028400007104,0x80a900201c3e1004,0x4190c51050036451,0x3414208ca512231d,0x14ac384520d09104,0xc710040284533d11,0xee80d114a64c42f8,0x1c44c99310c031c3,0xc203440180a0fb60,0x7105203444c9930f,0x500d113464c4308c,0x83ef007113464c41,0xe01c44da5310c632,0x913894c4320ca0fb,0x80a900801e3f1004,0x44f0c75124314415,0x634453988114831e,0x15464245498d5150,0xca1158935455a4b1,0xe18048fc601c4460,0x1441600a8fc801e3],#[0x63414210c750663,0x51266204538d091,0x73d1115a92c44d99,0xa40280a105a02a45,0x23404540cd105c02,0x8fca01e3e2004915,0x8c7506831440300a,0x4420d0511c329421,0x62944a1881156342,0x13864145298a913e,0xd115ef44456a4b1,0x560d010600344178,0x363f300a8f8a01e4,0x6a620418810900e0,0xb111e63542218a50,0x324d914093544aa4,0x8457bd1115cc3845,0x1c456a5310e232,0x116001045898d116,0x98d116431c4590d3,0x459993116201c459,0x31445a8079168012,0x17062045b8d0516c,0xe117492c45c98a9,0x5e0d3116a01045db,0x2045e0c7917a0424,0x8092c45f98a917c6,0x71184f44460b0e11,0xc807117c64c45c00,0xc45d007117e64c45,0x264c45d807118064,0x118862846198a118,0xd118864c461807,0x458007118a33445a,0x2846318d116a034,0x18e64c4628c7116c,0xa118e63445b80d1,0x5880a118602a45c0,0x3445c80a118c3284,0x7803445900711740,0x3118c31c46418d11,0x4a50117a02846419,0x846200a917c02846,0xe02846418a116602,0x11800344648d0117,0xca0f78040461010,0x4650ca0f7a040465,0x403be8040f7c034,0x19664c4650d30f80,0x8a0f820403bf0041,0xe10100efe0104659,0x343c000411966283,0x8a04c3c08070f860,0x119a04c46600d0f,0x80d0119e34c4670d,0x846925311a234c46,0x834c4698d0119802,0x119a02846aa5311a,0xa11a494c46b0d0,0x4698cd11a0328467,0x2846ba5311ac34c,0x1a83344688ca119e,0x9011a434c46a8cd1,0xe300d119801246b9],#[0x4146c8cd51b03143,0xb864146d98811b43,0xd119a0123e381011,0xf0ca91ba3143e400,0xc47018811be33546,0x20343cc00411c292,0x11ba34c46c0ca0f9,0xd30f940403cc804,0x4670070f3401046f,0x1046f8d311b2334,0xf960404678070f36,0xd0f3801046d0cd0,0x700d311b63283e60,0x343e68100f3a0104,0x9c0343cf00411b83,0x30fa00344708d30f,0x19930fa204047119,0xc47225311a001c47,0x401e3e901011a201,0x91c46203e980d11a,0xa4b11c863547198a,0x3ea80d0fa8040472,0x31c3eb80d11ca94c,0x1a601c47319311b0,0x711ce94c46c8ca1,0x6d0ca0fb004046a0,0x423ec80d11aa01e4,0xce63547318811d03,0xd0fb6040474bd111,0x119311ba31c3ee00,0xc46f0c70fba04047,0xe32846b00711c664,0xfbc03447225311b,0x80711ca94c4708ca,0x47318a0fc00343cf,0x403d000711c464c,0xf4201c4719930fc2,0x9311ce63446b80a0,0xf100d0f440104721,0x1c3f180d11d03283,0xca64c3f200d0f460,0xfcc04c3d200a11,0x50d00fce034474a5,0x4750c70fd003447,0x40404758ca0fd204,0xfd60404761930fd,0x1011da64c4758c7,0x47698a11d83283f6,0x343f70100fda034,0x1dc31445800d8fde,0x1011e0c384778d05,0xf88100f4a0103f80,0x1c3f900d11bc3343,0xde3283f981011dc3,0x11e032845880d11,0x899311d63343fb01,0x4790ca0fee04047,0x434c4758cd0ff004,0xff204047999311e,0x1011e66284788ca,0x3c100411e264c3fd,0x34c4760c70ff6040,0xf0601047698d11e2,0xca11e431c3fe0100],#[0xfe80d11e664c4650,0x403d30070ffc0403,0x4047198d0ffe0,0xd90020343c200490,0x58c751d431445900,0x24798d051da32946,0xcf4447ab0e11e834,0x11ea64c4780c711e,0xc71008034401810,0x47a98a116603447a,0x34047b24d100e04c,0x1f202847c00711ee,0x211f664c47d00d1,0x7f00751fa01247e0,0x4148000a51fe01e4,0x63294810c512020,0xb120a6204820d052,0x380a11f001048324,0xc484813121003448,0xe01c47c804121464,0x121804c48580d120,0x711f4010486993,0x4870131216028484,0x28484807121e64c,0x21464c48700d1218,0xca122034c47e0041,0x8999312243344888,0x344888c711fc01c4,0xfe01048a99312283,0x7120001c48b0d311,0xb8d312283284890c,0x4480807123064c48,0xe008489993122e33,0x521a01d47d80451e,0x810921404148780a,0x48a8c7522031448c,0x34148c0ca522c31e,0x23692c48d1881226,0x7123af4448e2509,0x83007123464c4828,0x2a48f0d0123664c4,0x3e62048f0c791ee0,0x1242f4449024b12,0xc00d924064048f99,0x1491988124432a47,0xcc38492a4b124864,0x124e64047c80d924,0x1931252c3849424b,0x49599311f4034495,0x36496193124431c,0x25432a4938ca11f6,0x4b125862a4958cd9,0x97bd1125cc38496a,0x28496a53124a3284,0x5c94c4948cd124c3,0x526031447e00a92,0x9a4b12646204988d,0x849a0c511fa03649,0xe32a49b0ca526a32,0x127234149c0cd926,0x190527662949d188,0x49f30e127a92c49e,0x94c4a00d3127e334,0x27e31e47f00d9282],#[0x9052866204a10cd9,0x7f80d928ac384a21,0x414a38c7528c3144,0x94c384a498d92903,0xd129634c3d380412,0x60d3128432848000,0xe48080d8f500104a,0x83364a58ca928031,0x12826414a6988129,0x804929ec384a724b,0x4980c5120402a3d4,0x3324a30c7928631d,0x2a26204a68d052a0,0xc712a692c4a918c9,0x9a8c712a864c49a0,0x414aa990126c31e4,0x8e32849b8c712ac6,0x712b00104ab99312,0xd8d312b43344ac8c,0xc49c0c712060344a,0x80363d500492b864,0x527231e4988c5120,0x8d0529032a4a20ca,0x4aa98a12a86204a0,0x6364ab98a92ac629,0x2bc9424aea4b12b8,0x492c0c3e4afb0e1,0x990c5120a02a3d58,0x204a70d0527a31e4,0xc292c4ae99052a26,0x50f580124a48ca12,0x28ca527c31e4998c,0x4a78d0529432a4a,0x292c4af99052a662,0x920e03648300d12c,0x18812c632a4b10c7,0x4b319052ca6404b2,0x3284b430e12ce92c,0x2d464c4910cd12d2,0xd92d664c48400d1,0xb68ca92d831e4848,0x384b7a4b12dc6204,0xd834c4b10cd12e0c,0x312443344b48ca12,0x18c712e264c4b68d,0x64b70d312c832849,0x432a4b28ca121403,0x12e262a4b58cd92d,0x30f92e6c384b924b,0x4b30cd124831c4ba,0x94c4b78d3124a31c,0x2d03344930c712e4,0xd12e694c4b80d31,0x8600d92ea64c4858,0x2c4b299012ec32a4,0xa0104bc30e12ee9,0x312ec34c4b18c70f,0x680d8f0c0104bc99,0x4ba8cd924e31c48,0x262a4bd0d092ca34,0x12f8c384bda4b12f,0xc70f0e0104bebd1,0x4bb8d312ce328494,0x31c3c400412f694c],#[0x2f034c4b40ca1252,0x9312fc3284be2531,0xb48c70f120104b51,0x104bf99312fc34c4,0xd434c4950c70f140,0xd12586344bf98a12,0x780d12d664c48700,0xc4ba8ca125631c48,0xa31c3c580412d634,0x12e264c4bf0ca12d,0x25312de3283c6004,0x4b80ca0f1a0104b9,0x2a4b9a5312f0334,0x3026204c00d09220,0xc71306f444c124b1,0x998c7130264c4990,0x4148880d930464c4,0xc64c4c2b0e13086,0x7130e64c48900d13,0x318a92260363d680,0x84c424b130e6364c,0x86343d70071312c3,0x131094c3d7807130,0xa53130a6343d8007,0x4a10c712280344c4,0x34248a80d931464c,0x318c384c518d9316,0x8a128a3284c6bd11,0xc7004931894c4c29,0x1d48f0c5122c0363,0xe23414960ca52fe3,0xe131e6364c70d092,0x48c71322f444c830,0xc4a50c7131e64c4a,0xc64c4a58c7132064,0x130c64c3d8807130,0x993129831c48b80d,0x4c518a12300344c3,0x3283d9007130e64c,0xf6601c4c4253129c,0x4931294c4a78ca0,0xc00c5123202a3da0,0x204c70c7931631d4,0x286354c998d13246,0xd532c92c4ca99093,0xd0ca133093e4cba4,0x23da8071332c484b,0x402a3db0078f1e01,0x525a31d48f8c5123,0x98813243424b90d0,0x4cd24b13106414c0,0x3344c798a1336f44,0xf200124ca0d01326,0xc752403143db8078,0xb98d052f83294970,0x294c1188132c3424,0x126414c818a93186,0xd1338f444cd24b13,0xb8d0123803448d80,0x23dc00a8f2201e4c,0xe629490988123a04,0x530692c4be98d525,0xb0e13229364c6a4d,0x4b08ca1338f444cd],#[0x33445a00d133494c,0x33c63445a80d133a,0x93133a31c45b00a1,0xcf98d116e0344cf9,0x344cf0ca11700284,0x4063445e00d11760,0xa134064c4cf0c713,0xf00a134294045e80,0x44d08d0134062845,0x4034461010118203,0x123c3344750c7106,0x810123e32841980a,0x41b010124234041a,0x344910d011d6328,0x700404918cd106e,0xcd10720344920d01,0xd119310760404928,0x344d10ca90780344,0x48f444d1a4b124e3,0x3125033441e80d13,0x60ca107e0404d1a5,0x8420810125434047,0x40344960d011da32,0x108804c4968cd108,0x80a13489404978d3,0x42300d1260328422,0x32842380a1262334,0x26833442480d1264,0x90526a33442500d1,0x9b0d010960404d29,0x40426010134c64c4,0x3a33446280d126e3,0xd127234042701013,0xd0cd109e0344d318,0x49d8d010a004049,0xa63449e0d010a204,0x127a33442900d134,0x810127e34042a010,0x42b010128034042a,0x34042b8101282340,0x3506414d38ca934e,0xcd11b631c42c00d1,0x6e0c710b20404a18,0x404d419012883404,0xb80344d499010b60,0x128c3344770c710,0x5193128e34042e81,0x4778ca10bc0404d,0x232a4d518a129034,0x133c33446300d135,0xcd10c00404780ca,0x4d418d129634046f,0x31c43100d0f7201c,0xf7401c4a68cd11c0,0xcd11c231c43180d0,0xa80cd10ca0344a70,0x344a88ca10cc0284,0xd20344a90cd10ce0,0xd10d40344aa0cd10,0xb0d010d60404aa8c,0x436010134c6284a,0xe0344d518a12ae34,0x10dc0344cf8cd118,0xcd10de0344ae8cd],#[0x4d60d013560404af,0x64c4d68ca10e4040,0x2c4340439810135c,0xd0135a32843a0101,0x3a80d135e64c4b18,0x2a43b00d12c83344,0x5e62a4b28cd135c3,0x10ee0404d824b13,0x38cd10f00344b30d,0x43d010136094c4b,0x60404d899312d234,0x12d43404788ca10f,0xd010fa0404d898a,0x4790ca10fc0404b6,0x33443f80d12da340,0x2de33444000d12dc,0xd011e63284410101,0x4180d13626284b88,0x2844281012e43344,0x240104d719313643,0x3135a31c4430100f,0x9804136664c4d90d,0xc4d10c7110e0403c,0x404d998a135c34,0x12ec3404d90ca111,0x8cd11120344d7993,0x3ca007136094c4bb,0x3404d98ca1116040,0x1180344d799312f2,0xd0f2a01c4bd0cd1,0xd198a12f63344468,0x4c3cb00a136064c4,0x489344be8d3111e0,0x119432844801013,0xb807136264c4bf0d,0x4658ca11220403c,0x40284d899312fe34,0x11260284c00ca112,0x8d0112a0404c08ca,0x44b810112c0404c1,0x33444c8101308340,0xf760284c30d011c6,0xcd11ca32844d80d0,0xda193134e31c4c40,0x2a4da190113a0404,0xd031c44f00d13683,0xd114004c4c58cd11,0x810131a34c4748c,0x4da990114404045,0x231c4db190114604,0x136c64c4da98a135,0xc711480344da8ca,0x4db0ca931c33447a,0x3284d00cd1190034,0x1ec33445301311ea,0xca114e0284c88d31,0xc98ca11500284c90,0x284ca0cd11520344,0x920344ca8ca11540,0xd136e0344d08cd11,0xd8d0115c0404dc0c,0xcdcb13137294c4c,0x434c4dd0cd137204,0x1378c4c4ddb13137],#[0xd313760104de313,0x4dea5313760404de,0x104df313137cc4c,0x3720104de8cd1372,0x10137a3404df0d33,0xdd00a137c3404de0,0x4ccdf80d137e0284,0x7e040ce031313809,0x13846284e0b1313,0x18cd33823344e001,0x44e118a138601c4e,0x80104e2b13138803,0x138e34c4e30ca138,0x8cd1390c4c4e30cd,0x4e418d138a01c4e3,0x94c4e20101392c4c,0x3943344e180a1394,0x413923344e28101,0xe6313139634c4df8,0x4c4e68ca337e0104,0x9a3344e7a53139c3,0xa13a2c4c4e825313,0x8253139c3344e58c,0xc4e78cd138001c4e,0x8334ce000713a064,0x13963404e898d139,0xd0139231c4e0807,0x4e68d0138c0404e6,0x3404e381013a494c,0x38201c4e9253139c,0x93139e3404e50c73,0xe80d013840284e91,0x404e401013a46344,0x863284e981313a23,0x313a834c4e18cd33,0xd0ca13a60104eab1,0xc4eb1931374334cd,0xc6404ea00713aec4,0x13ae6404ea8d013a,0xa33860284e980a,0x4ea80a33740284ea,0x104eb80a13ac028,0x3b464c4ec80713b0,0xd13b20344ec00d1,0xe200433760104ed0,0x4c4ee0d313b6334c,0xbc94c4ed8ca13ba9,0x713ba94c4ee0ca13,0xe99313bc634ce280,0x44efb0e13b00344e,0x40344f030e13b203,0x13be31c4f0b0e13b,0x18d13c29584f00ca,0x4f118a13c66424f1,0x94c4ef8d013c6628,0x3ca6284f218d13c8,0x5613ce6284f32531,0xf399093ca6344f42,0x4e4f419093cc6344,0xd66204f519313d29,0x713da6404f618d13,0x298a13b631cce300,0xc4f398a13da62a4f,0x66284ee0c7338e01],#[0x13d86284f725613d,0x24b13d40284f7a53,0x4f83d213de9344f7,0x94c4f00d013e2040,0x3e4634cde00713e4,0x9313c86284f92531,0xfa19013e664e4f91,0x284fa18a93ca6284,0x900284ee8ca13ce6,0x393cc6284ef0ca33,0xb0d013d06284fa99,0xd4fa98a53ec0404f,0xc414fba5013d264,0x13d26584f998d13f,0x8d013f20404fb990,0x4f88ca13f064c4f0,0x3284fd25313f294c,0x3f80104fd8d3b3f4,0x9613fc0284fe8071,0xfe01094009584ff9,0x42500a5313fa0424,0xfe04250119313fc0,0x940634e5010ca13,0x20d3940232850001,0x44fd00d140ac5850,0x4034502a4d540233,0x140cc4e5010cd33f,0xb1314063344fd80d,0x503993140c634503,0x405020cd33f6034,0x3b804050431313b6,0xc7139201c5043131,0xee810141064cce50,0x10cef0d034106344,0x1601250500454120,0xa141a01d50600714,0x70c7741a029d0600,0xc507993341c32950,0x201c508004341e94,0x1424658d0880a142,0xd9412034d09256,0x50a0ca542631d508,0x328505010142a335,0x43034050b8cd142c,0xcd14323285058101,0xe18a143634050d0,0x5850f256143a6345,0x2203650600d143ec,0xd544032950e0c754,0x1a5314446355108c,0x450b0c7141a04051,0xcc585128d0144833,0x7422036d0600d144,0xcd543a3295138c7,0x51524c545264c514,0x32850b8c7341a040,0x4589585158d01448,0xcd144a32850c0c71,0x17316145a9585158,0x2850c8c7141c0405,0x5e6345138cd14383,0x1462c5851819014,0xca143431cd0701,0x51798a143a33451],#[0x631c519a56146464,0x14503345108ca143,0x256146463451818a,0x50780d146ac5851a,0x32850f0c79424036,0x45a3355160ca5452,0x8d546662951b0d39,0x780d146ec4e51a1,0x2850f8c7b424036d,0x5c3355130ca54463,0xd546262951c0d394,0xa0d0942604251a98,0x51d1909472634d0,0x4628d0a8d0142a04,0x942c042d1d18d147,0x101476c4cd0b8d0,0xd1d98d343034050c,0x634d0d0d09432042,0x43604051eb131478,0x8d147c628d0d8d01,0x1fb16147e958d1f1,0x34d0e8d09438042d,0x80c4c51f190b4786,0xd343e34250f01094,0x24d147e642d1e98,0xc521193148294ed2,0xa6205222531486c4,0x148ec4c52318d148,0x109492f58524190,0xd138d0b39a31c510,0x64252418ab478628,0x442040525b131494,0x8d147c628d140d01,0xe58071498c585251,0x4c525b13339c31c4,0x8a628527013149a9,0xa14a0c58527a5614,0x931314a294c52318,0xc52a0c714a601c52,0xc64052a98a345434,0x14b0f5852b99614a,0xca14b2c58511010,0x528a4d149e92c521,0x364e600794a4c4c,0x39e31e52d0109446,0x8834523365218cab,0x2398a94806295221,0x4152618dd49262b5,0x9a92c52d990d4966,0xdd4b093352824b54,0xe25094a494152ca4,0x952f30e14ba94352,0x2f44530310d4bec3,0x14bcc4c5310d014c,0xd0944804252fb16,0xd31b1314c694cd12,0xc58d158d0144a040,0x37c31cd31b1314c8,0xc7144c04253198d3,0x1d98a3458342cde8,0x4ed3199314c86425,0x5c34051681014ca6,0x3488628d3218d34,0x781094cef5853319],#[0xad1e18a345e34251,0xc63651e18d14cc62,0x346434051801034c,0x316349463451f18a,0xd2598d13a0028534,0x34251881093a2028,0x48063451e98a3466,0x5094d264e53398d9,0x1a8d014680405342,0x34d2618d147e628d,0xd4340d2d0ca34d09,0x347033651b00d94,0x99374d26295350d,0x1d2e25314d694052,0x6634d3298d14d8c4,0x14d664052099634b,0x18d14da340d2e193,0x51b81034be634d2f,0x94053619334c0634,0x4dac4cd310cd34c2,0xa14de01c5370043,0x3825614e0658d378,0x3453701033f8034d,0xe295853781033fc0,0x634de040cfe80d14,0x8010340003453919,0xcff80d14e432853,0x6c585388ca34e004,0x14e204250080d14e,0xa4d74e4342d010cd,0x50180d14e8c4e539,0x63453ab133408334,0x3c404053a99334e8,0xd01472640cf10d01,0xf28d01476640cf20,0x40cf30d01478640c,0xd2040520190147a6,0x13d404052099013,0x218d14863405210d,0x53b01313d604052,0x804053bb16148a64,0x148e64052319013d,0x19313da04c53ba4b,0x53c313149264c524,0x64050418a33a4328,0x4f0c4c53c2501496,0xd0149a63453c2531,0x3cb1614ec6285270,0x4c52799013dc0405,0xee93452819014f20,0x14a26404f781014,0x9990140a04052919,0x452d99014b433453,0xc34052e99014b863,0x14c264c53a190340,0x8d014c66404f9010,0x4fa01314ca640cf9,0x93453399314cc64c,0x4d2640cfa8d034f0,0xd14d43344fb00d1,0x381014d66344fb8,0x4053d01014ea6405,0xf833653e0c714f66,0xa14fa62853eb0e14],#[0xf8c514fc03653f00,0x8540b0e150033553,0x23345400cd14fe32,0x14fc0105410ca150,0xcd150433453e0c7,0x53e98a150201c541,0x3405420d01506340,0x50803454180a150a,0x7150601c5428cd1,0x3f80714fc01c5420,0x2854000a150a01c5,0x401c53e00715020,0xa34fc01c53e80a15,0x300d150c03453f00,0x853f8ca34fe31c54,0x23285400cd350032,0x150ec3c5408cd350,0xca350431c543004,0x5440ca1510340541,0x1cd3f007150a334,0x51001cd3f807150c,0x73502028d4000a1,0x4480d350401c5438,0x4054480435120345,0x14334d4200415143,0x41516340d4480415,0x280a1516328d4180,0x8d4400a1516334d4,0x631c545007151432,0x151801c546007351,0x8101518010546807,0xd4600d151a01c546,0x31c5470d0351a034,0x51c01c5470c7151c,0x88151e31e5478d01,0x4930e152292c5481,0x4054899015206405,0x2601c5498c715263,0x152433454880a15,0xa007152831c54a0d,0x54800a151e03454,0x6034547007152404,0x152c62054a8c5152,0x10152a04054ba4b,0x54c188152e04054b,0x64054c190153292c,0x53064054b0071532,0xd0153264054b8071,0x4a80a153234054c0,0x1c54c00a152c0285,0x3404054d00715340,0x7153631c54d8d015,0xe80d553800854d8c,0xc54f8cd553c31454,0x401e550802154092,0x15486205518c5154,0x810153801c552a4b,0x54e80a1544040550,0x28551810153c01c,0x540028552010153e,0xd0154c3405528101,0x538c7954c3145538,0x40554a4b15506205,0x3801055499015506],#[0xd953a01c5550d015,0x624b155431455580,0x550007155ac3855,0xc340550804155864,0x154e340551004154,0x8071550640552007,0x5550c71552640552,0x1c5538d0154c340,0x5583285540d01556,0xd155a6345548d01,0x57807155c0105570,0x4055780415603405,0x6231c55800715623,0xb156603555900215,0x9004154402855a24,0x855a007156601c55,0xc01c55a8d0155e02,0x156c04055780a156,0x8c7156a01c55b8d0,0x558004156a34055b,0x105588ca156a040,0x56e34054d007156c,0x4555c0085538ca1,0x5b80d556201d54d8,0x3855ca4b15700365,0x7234055a0041574c,0xa157231c55c00415,0xe0d0157634055d18,0xc55e00a157601c55,0xe04055f00a157a01,0x157a01055f80a157,0x8d0157c0105600d0,0x5608ca158031c560,0x1c5618d01584340,0x58434056180a1584,0xd0158404055d8041,0x6181015780105618,0x105620ca15883405,0x883405620d0157e0,0xd158c6345628cd15,0x7004158c03456280,0xe5638d0155e01c55,0x62055d80a958e01,0x1594c38564a4b159,0x71592640564190,0x5588071578028558,0x2a56518d1592328,0x5983405658cd557a,0xca159832855f00a1,0x4f804153c0105658,0x4055900415400105,0x9a31c559807159a3,0xa154402855a00715,0x2004154601055f80,0xc56000a954a01055,0x20285668c7159831,0x159e340567007158,0x80795a0340567007,0x5680c7958402a567,0x64056924b15a2620,0x5a634056919015a2,0xa15a631c55a8071,0x5b807156c01c5618,0x1c5690ca15a631c5],#[0x9c0105678d015a80,0x415aa34056a01015,0xa8c7159e04056380,0x5680d015a801c56,0xa01c56919015a264,0x159031c5680d015a,0xd0159231c5688d0,0x54d0071594628569,0x34054d80715a6340,0x58802855380a15a6,0x4155201c5540071,0x5680a155801c5558,0x2855c80715700105,0x8c02856280795740,0xd151c01054d00d15,0xb81015ac03454d80,0x56b00a15b003456,0x264056b80a15b004,0x15ac01c56c8cd15b,0xcd15ae01c56d190,0x56c99015b001c56d,0x2856c8d015b4328,0x5ae01056b0041538,0xd153c02854e80d1,0x5100d154202854f8,0x2855180a15b00105,0x4e03455300a15480,0xa155002856c80715,0x580a15b401c55500,0x455700a155a04055,0x203455800d155e03,0x156603455900a156,0x80d156c03455a80d,0x55d010157002855b,0x1c56e0d015b6340,0x5ba02856e00a15b6,0x1015bc01c56f00a1,0x6e80415be02856f8,0x405700ca15c03405,0xc201c5710d015c23,0x15c634057100a15,0x180a15b60105708d,0x5710d015c204057,0x404057180715b801,0x15c83285720d015c,0x8ca15ca34056f004,0x5720d015be010572,0x6345720d015ca31c,0x5b602a57300d15cc,0xe15d092c5739881,0x7419015ce640574b,0x345740ca15b80285,0xd63405750cd55d26,0xa15d632856e80a15,0x60d015bc0285750c,0x56f80a15d831c57,0xe01054b004152a01,0x15d831c5758c7152,0xd015da03457000a,0x5770c795c202a577,0x93257824b15de620,0x5e064057799015e2,0xa15e431c5790d01,0x780ca15e431c5710],#[0x285788ca15e60345,0xde6405770d015c60,0x151e01057819015,0x38c715200105770d,0xc54880415de34057,0x401c5780d015d031,0x15e434057498a152,0xa15e4340549804,0x54c807153001c572,0x2857300a15ca028,0x58e03457a80d15e8,0x1015ce32856400a1,0x6580d15d23405650,0x3456600d15d43345,0xd833456680d15d63,0xd15ec34056700d15,0x800d15ec31c56780,0x85770cd15ec31c56,0x60345778ca15a202,0x15a80345790cd15a,0x80d152801057b0d0,0x57ba5015ec34056a,0x1057b80d35ee028,0x5f064057c19015ee,0xca15f0340d7b8041,0x7c99315f033457c0,0x1c57d00715f434c5,0xf403657c80d95f20,0x735f601d57d80455,0xe80735f802857e00,0x857f0c735fa02857,0xe94c57f99335fc32,0x160001d57f00475f,0xa15f8010580990,0x57e804160694c581,0x328d8000a15fc01c,0x5fe012582a531608,0x10b60601dd808071,0x83993360a31d5830,0x2857d80d360e01c5,0x1463c5848cd16103,0xd161031cd7d80d16,0x58ca161231c5858c,0x4d7e00d15f803458,0xa94c5860ca15fa03,0x161c31cd7e80d161,0x8ca162031c587993,0x589a53162464c588,0x3345870ca15fc034,0x5fc03458a2531620,0x9316223345860c73,0x878ca15fe03458a9,0x3458a98a16243345,0x263345868ca35fe0,0x7160003458a18a16,0x80c7162c3345870c,0xc58ba53162c32858,0xe02a58080a163094,0x562e32958a0c7560,0xa53160403458c18a,0x58c8cd160603458c,0x3345860ca3600034,0x62232858d0c71634,0xab60202858d9931],#[0x8d8ca562a31dd838,0x1058ea5096386255,0x4032858f8c7163c0,0x3163894c5908d316,0x10cd360603459119,0x458c8ca164432859,0x83285870c7160803,0x16343285880c7161,0x8c7160a034591a53,0x59198d1628328586,0x64c5888ca162c31c,0x61e31cd8280d1648,0xc7164863458a8ca1,0x9218a16363285890,0x2858b8ca162631c5,0x4a94058300a16466,0xa164a34058e8ca16,0x40cd9610036d8300,0x6d858cd1612034d8,0xa036d870cd961803,0x1620034d878cd961,0xd164c94cd888cd,0xd9318a3626334589,0x636d8a8cd9628036,0x65094c593810164c,0xcd162c0345941881,0x8b80d35f031cd8d0,0x1c59318a36363345,0x52040594a53164e3,0x3363c04059418a16,0xf8d01656c4c59531,0xcd900d01658c4cd8,0xac4cd908d0165ac4,0x165631c595007165,0x9931658628d8e0d0,0xd8e8cd1630034596,0x34d910cd1632034,0x64c628d920cd1646,0x7165c64c59280d1,0x9700d35f4028d970,0x34d9700d35f20285,0x5e040597a53164e3,0xa165233459418d16,0x8004166003459798,0x459800d166001059,0x201c59880a166003,0x166401c59800a166,0x990166801c5998c9,0x59b190366801c59a,0x10d9b0c7366a01c,0x66801059b0047668,0x7166a01059a0073,0x9980d166402859b0,0x2859a80a16680285,0x6e640d9a80a36680,0x7167031c59c0d016,0xb8ca166c02859b8c,0xc59c0ca366c02859,0x201059c0c7166e31,0x167634059d0c7167,0x990167464059c990,0x59b8c7167664059d,0x32859b80a167031c,0x67803459e1903670],#[0xcd367203459e0c71,0x9e0ca3676334d9d0,0x5]],52,((((((((((((((((((((((((((((0x40000c000 <<< 64) ||| 0xc05c2c170a85c1a1) <<< 64) ||| 0x70405c06170c0502) <<< 64) ||| 0xc140a8501e140984) <<< 64) ||| 0x82212080481e1206) <<< 64) ||| 0x8481012018482c0c) <<< 64) ||| 0x88301c0c0683004) <<< 64) ||| 0xc0a82c200b0702c) <<< 64) ||| 0x1a0b0302c1e0a070) <<< 64) ||| 0x281a0a0b01c22070) <<< 64) ||| 0x481c10070301c040) <<< 64) ||| 0x7078141205040140) <<< 64) ||| 0xc050a80420010300) <<< 64) ||| 0x4080101804040107) <<< 64) ||| 0x8000800018000400),((((((((((((((((0x3f <<< 64) ||| 0xf000000000000000) <<< 64) ||| 0x3f0fe000) <<< 64) ||| 0x1f00fc0) <<< 64) ||| 0xf8003f0c) <<< 64) ||| 0xf0000703c0f000f) <<< 64) ||| 0xe0000000000001ff) <<< 64) ||| 0xf0000000000000ff) <<< 64) ||| 0xc00c0000000003ff),((((((((((((((((0x38 <<< 64) ||| 0xe010808020020880) <<< 64) ||| 0x422210448700e211) <<< 64) ||| 0x1082210441900c40) <<< 64) ||| 0x11482200c8087800) <<< 64) ||| 0x11000402008001f) <<< 64) ||| 0x844421080400863) <<< 64) ||| 0x300000c200400839) <<< 64) ||| 0xc800100210004077),1,[permutationMove ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288308809418e5) ((0x18bd6d49ca117b9a <<< 64) ||| 0xb6288308809418e5) [(0x19ce400,0),(0x210800,1),(0x4,4),(0x19,5),(0x2,6)] [(0x80,6),(0x320,5),(0x40,4),(0x421000,1)]]⟩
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
theorem n102At2624 : treeBlock 2624 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2656 : treeBlock 2656 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2688 : treeBlock 2688 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2720 : treeBlock 2720 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2752 : treeBlock 2752 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2784 : treeBlock 2784 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2816 : treeBlock 2816 32 (checkNode d102 c102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At2848 : treeBlock 2848 29 (checkNode d102 c102) = true := by decide +kernel
theorem n102 : treeBlock 0 2877 (checkNode d102 c102) = true := (@treeBlock_merge 0 1408 1469 (checkNode d102 c102) (@treeBlock_merge 0 704 704 (checkNode d102 c102) (@treeBlock_merge 0 352 352 (checkNode d102 c102) (@treeBlock_merge 0 160 192 (checkNode d102 c102) (@treeBlock_merge 0 64 96 (checkNode d102 c102) (@treeBlock_merge 0 32 32 (checkNode d102 c102) n102At0 n102At32) (@treeBlock_merge 64 32 64 (checkNode d102 c102) n102At64 (@treeBlock_merge 96 32 32 (checkNode d102 c102) n102At96 n102At128))) (@treeBlock_merge 160 96 96 (checkNode d102 c102) (@treeBlock_merge 160 32 64 (checkNode d102 c102) n102At160 (@treeBlock_merge 192 32 32 (checkNode d102 c102) n102At192 n102At224)) (@treeBlock_merge 256 32 64 (checkNode d102 c102) n102At256 (@treeBlock_merge 288 32 32 (checkNode d102 c102) n102At288 n102At320)))) (@treeBlock_merge 352 160 192 (checkNode d102 c102) (@treeBlock_merge 352 64 96 (checkNode d102 c102) (@treeBlock_merge 352 32 32 (checkNode d102 c102) n102At352 n102At384) (@treeBlock_merge 416 32 64 (checkNode d102 c102) n102At416 (@treeBlock_merge 448 32 32 (checkNode d102 c102) n102At448 n102At480))) (@treeBlock_merge 512 96 96 (checkNode d102 c102) (@treeBlock_merge 512 32 64 (checkNode d102 c102) n102At512 (@treeBlock_merge 544 32 32 (checkNode d102 c102) n102At544 n102At576)) (@treeBlock_merge 608 32 64 (checkNode d102 c102) n102At608 (@treeBlock_merge 640 32 32 (checkNode d102 c102) n102At640 n102At672))))) (@treeBlock_merge 704 352 352 (checkNode d102 c102) (@treeBlock_merge 704 160 192 (checkNode d102 c102) (@treeBlock_merge 704 64 96 (checkNode d102 c102) (@treeBlock_merge 704 32 32 (checkNode d102 c102) n102At704 n102At736) (@treeBlock_merge 768 32 64 (checkNode d102 c102) n102At768 (@treeBlock_merge 800 32 32 (checkNode d102 c102) n102At800 n102At832))) (@treeBlock_merge 864 96 96 (checkNode d102 c102) (@treeBlock_merge 864 32 64 (checkNode d102 c102) n102At864 (@treeBlock_merge 896 32 32 (checkNode d102 c102) n102At896 n102At928)) (@treeBlock_merge 960 32 64 (checkNode d102 c102) n102At960 (@treeBlock_merge 992 32 32 (checkNode d102 c102) n102At992 n102At1024)))) (@treeBlock_merge 1056 160 192 (checkNode d102 c102) (@treeBlock_merge 1056 64 96 (checkNode d102 c102) (@treeBlock_merge 1056 32 32 (checkNode d102 c102) n102At1056 n102At1088) (@treeBlock_merge 1120 32 64 (checkNode d102 c102) n102At1120 (@treeBlock_merge 1152 32 32 (checkNode d102 c102) n102At1152 n102At1184))) (@treeBlock_merge 1216 96 96 (checkNode d102 c102) (@treeBlock_merge 1216 32 64 (checkNode d102 c102) n102At1216 (@treeBlock_merge 1248 32 32 (checkNode d102 c102) n102At1248 n102At1280)) (@treeBlock_merge 1312 32 64 (checkNode d102 c102) n102At1312 (@treeBlock_merge 1344 32 32 (checkNode d102 c102) n102At1344 n102At1376)))))) (@treeBlock_merge 1408 704 765 (checkNode d102 c102) (@treeBlock_merge 1408 352 352 (checkNode d102 c102) (@treeBlock_merge 1408 160 192 (checkNode d102 c102) (@treeBlock_merge 1408 64 96 (checkNode d102 c102) (@treeBlock_merge 1408 32 32 (checkNode d102 c102) n102At1408 n102At1440) (@treeBlock_merge 1472 32 64 (checkNode d102 c102) n102At1472 (@treeBlock_merge 1504 32 32 (checkNode d102 c102) n102At1504 n102At1536))) (@treeBlock_merge 1568 96 96 (checkNode d102 c102) (@treeBlock_merge 1568 32 64 (checkNode d102 c102) n102At1568 (@treeBlock_merge 1600 32 32 (checkNode d102 c102) n102At1600 n102At1632)) (@treeBlock_merge 1664 32 64 (checkNode d102 c102) n102At1664 (@treeBlock_merge 1696 32 32 (checkNode d102 c102) n102At1696 n102At1728)))) (@treeBlock_merge 1760 160 192 (checkNode d102 c102) (@treeBlock_merge 1760 64 96 (checkNode d102 c102) (@treeBlock_merge 1760 32 32 (checkNode d102 c102) n102At1760 n102At1792) (@treeBlock_merge 1824 32 64 (checkNode d102 c102) n102At1824 (@treeBlock_merge 1856 32 32 (checkNode d102 c102) n102At1856 n102At1888))) (@treeBlock_merge 1920 96 96 (checkNode d102 c102) (@treeBlock_merge 1920 32 64 (checkNode d102 c102) n102At1920 (@treeBlock_merge 1952 32 32 (checkNode d102 c102) n102At1952 n102At1984)) (@treeBlock_merge 2016 32 64 (checkNode d102 c102) n102At2016 (@treeBlock_merge 2048 32 32 (checkNode d102 c102) n102At2048 n102At2080))))) (@treeBlock_merge 2112 352 413 (checkNode d102 c102) (@treeBlock_merge 2112 160 192 (checkNode d102 c102) (@treeBlock_merge 2112 64 96 (checkNode d102 c102) (@treeBlock_merge 2112 32 32 (checkNode d102 c102) n102At2112 n102At2144) (@treeBlock_merge 2176 32 64 (checkNode d102 c102) n102At2176 (@treeBlock_merge 2208 32 32 (checkNode d102 c102) n102At2208 n102At2240))) (@treeBlock_merge 2272 96 96 (checkNode d102 c102) (@treeBlock_merge 2272 32 64 (checkNode d102 c102) n102At2272 (@treeBlock_merge 2304 32 32 (checkNode d102 c102) n102At2304 n102At2336)) (@treeBlock_merge 2368 32 64 (checkNode d102 c102) n102At2368 (@treeBlock_merge 2400 32 32 (checkNode d102 c102) n102At2400 n102At2432)))) (@treeBlock_merge 2464 192 221 (checkNode d102 c102) (@treeBlock_merge 2464 96 96 (checkNode d102 c102) (@treeBlock_merge 2464 32 64 (checkNode d102 c102) n102At2464 (@treeBlock_merge 2496 32 32 (checkNode d102 c102) n102At2496 n102At2528)) (@treeBlock_merge 2560 32 64 (checkNode d102 c102) n102At2560 (@treeBlock_merge 2592 32 32 (checkNode d102 c102) n102At2592 n102At2624))) (@treeBlock_merge 2656 96 125 (checkNode d102 c102) (@treeBlock_merge 2656 32 64 (checkNode d102 c102) n102At2656 (@treeBlock_merge 2688 32 32 (checkNode d102 c102) n102At2688 n102At2720)) (@treeBlock_merge 2752 32 93 (checkNode d102 c102) n102At2752 (@treeBlock_merge 2784 32 61 (checkNode d102 c102) n102At2784 (@treeBlock_merge 2816 32 29 (checkNode d102 c102) n102At2816 n102At2848))))))))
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
