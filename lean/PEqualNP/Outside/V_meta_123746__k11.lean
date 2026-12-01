import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123746__k11.Library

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

def full : ℕ := 22300745198530623141535718272648361505980415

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

def rowM : ℕ := 5445847423328601499764522166702896582657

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

end PEqualNP.Outside.V_meta_123746__k11.Library

namespace PEqualNP.Outside.V_meta_123746__k11.Certificate

open PEqualNP.Outside.V_meta_123746__k11.Library

structure SearchCertificate where
  mask : Nat
  roots : List Nat
  fuel : Nat
  count : Nat
  parentWidth : Nat
  tokenWidth : Nat
  indexWidth : Nat
  sizeWidth : Nat
  forest : Nat
  linkOffsets : Nat
  linkEntries : Nat
  sampleWidth : Nat
  samplePairs : Nat
  positiveTags : Nat
  negativeTags : Nat

def resultWord (d : SearchCertificate) := 11836580 &&& d.mask

def cutFact (d : SearchCertificate) : Nat × List Nat × Nat × Nat :=
  (d.mask,d.roots,d.fuel+1,resultWord d)

def trail (d : SearchCertificate) (i : Nat) : Nat × Nat :=
  decodeNode d.parentWidth (d.parentWidth+d.tokenWidth) d.forest i

def nodeStates (d : SearchCertificate) := dagTrace d.mask d.roots d.fuel (trail d)

def edgeLinks (d : SearchCertificate) :=
  dagLookupLinks d.linkOffsets d.linkEntries d.indexWidth d.sizeWidth d.tokenWidth
    d.parentWidth 0 (d.sizeWidth+1)

def nodeTags (d : SearchCertificate) :=
  dagTraceTags d.mask d.sampleWidth (dagTagBases d.roots d.positiveTags d.negativeTags
    d.sampleWidth) d.fuel (trail d)

def emptyMoves : Array (List (List (Nat × Nat) × List (Nat × Nat))) := #[]

def checkNode (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) :=
  dagCheckNode d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) d.count
    (nodeStates d) emptyMoves (edgeLinks d) (d.samplePairs,d.sampleWidth) (nodeTags d)

def checkRoot (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) (token : Nat) :=
  let state := rootState d.roots d.fuel token
  !dagAllowedRoot [] state.2.1 ||
    dagLocal d.mask (resultWord d) none (dagKnownCloses (resultWord d) cuts) state ||
    dagRef d.count (nodeStates d) emptyMoves (edgeLinks d) 0 token state

def descriptorOK (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat)) : Bool :=
  (d.mask &&& fullMask 25 == d.mask) && (resultWord d &&& d.mask == resultWord d) &&
    (resultWord d != 0) && (resultWord d != d.mask) &&
      (d.roots.all (fun w => w &&& d.mask == w)) && decide d.roots.Nodup &&
      cuts.all (fun c => d.mask &&& c.1 == c.1)

set_option maxRecDepth 100000 in
theorem certificateLower (d : SearchCertificate) (cuts : List (Nat × List Nat × Nat × Nat))
    (known : Known cuts) (ok : descriptorOK d cuts = true)
    (roots : treeBlock 0 (2^d.roots.length) (checkRoot d cuts) = true)
    (nodes : treeBlock 0 d.count (checkNode d cuts) = true) :
    Lower d.mask d.roots (resultWord d) (d.fuel+1) := by
  simp only [descriptorOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mask,goal⟩,nz⟩,nm⟩,stock⟩,nd⟩,sub⟩ := ok
  apply lowerDag (mask := d.mask) (goal := resultWord d) (stock := d.roots) (width := 25)
    (fuel := d.fuel) (count := d.count) (bounds := cuts) (witnesses := [])
    (forest := trail d) (moves := emptyMoves) (links := edgeLinks d) (tags := nodeTags d)
    (sample := (d.samplePairs,d.sampleWidth)) (chart := none)
    mask goal ⟨nz,nm⟩ _ _ (stockMaskedOfCheck stock) nd _ known _ roots nodes
  · intro c eq; cases eq
  · intro i m h; simp [emptyMoves] at h
  · rfl
  · intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp sub b hb)

def d0 : SearchCertificate := ⟨337920,[10240, 67584, 270336, 327680],2,4,3,4,6,3,0xc141418,0x20820804,0x78a8a83,4,0x80481a120802c1a0b,0xcc33,0xa5a5⟩
def c0 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r0At0 : treeBlock 0 16 (checkRoot d0 c0) = true := by decide +kernel
theorem r0 : treeBlock 0 16 (checkRoot d0 c0) = true := r0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n0At0 : treeBlock 0 4 (checkNode d0 c0) = true := by decide +kernel
theorem n0 : treeBlock 0 4 (checkNode d0 c0) = true := n0At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0 : Lower d0.mask d0.roots (resultWord d0) (d0.fuel+1) :=
  certificateLower d0 c0 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r0 n0

def d1 : SearchCertificate := ⟨6291462,[6, 2097154, 4194308, 6291456],2,4,3,4,6,3,0xc141418,0x20820804,0x78a8a83,4,0xb05402150b0080202,0xc3c3,0xaa55⟩
def c1 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1At0 : treeBlock 0 16 (checkRoot d1 c1) = true := by decide +kernel
theorem r1 : treeBlock 0 16 (checkRoot d1 c1) = true := r1At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n1At0 : treeBlock 0 4 (checkNode d1 c1) = true := by decide +kernel
theorem n1 : treeBlock 0 4 (checkNode d1 c1) = true := n1At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1 : Lower d1.mask d1.roots (resultWord d1) (d1.fuel+1) :=
  certificateLower d1 c1 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r1 n1

def d2 : SearchCertificate := ⟨6291648,[192, 2097216, 4194432, 6291456],2,4,3,4,6,3,0xc141418,0x20820804,0x78a8a83,4,0xb0540c150b01c0c07,0xc3c3,0xaa55⟩
def c2 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2At0 : treeBlock 0 16 (checkRoot d2 c2) = true := by decide +kernel
theorem r2 : treeBlock 0 16 (checkRoot d2 c2) = true := r2At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n2At0 : treeBlock 0 4 (checkNode d2 c2) = true := by decide +kernel
theorem n2 : treeBlock 0 4 (checkNode d2 c2) = true := n2At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2 : Lower d2.mask d2.roots (resultWord d2) (d2.fuel+1) :=
  certificateLower d2 c2 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r2 n2

def d3 : SearchCertificate := ⟨164005,[5, 160, 32801, 131204, 163840],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x1c22050883c000f0881c0005088080002,0x308b74cc03,0x6a6a950095⟩
def c3 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3At0 : treeBlock 0 32 (checkRoot d3 c3) = true := by decide +kernel
theorem r3 : treeBlock 0 32 (checkRoot d3 c3) = true := r3At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n3At0 : treeBlock 0 8 (checkNode d3 c3) = true := by decide +kernel
theorem n3 : treeBlock 0 8 (checkNode d3 c3) = true := n3At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3 : Lower d3.mask d3.roots (resultWord d3) (d3.fuel+1) :=
  certificateLower d3 c3 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r3 n3

def d4 : SearchCertificate := ⟨168965,[5, 5120, 33793, 135172, 163840],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x30220a0883c000f08830000a088080002,0x308b74cc03,0x6a6a950095⟩
def c4 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r4At0 : treeBlock 0 32 (checkRoot d4 c4) = true := by decide +kernel
theorem r4 : treeBlock 0 32 (checkRoot d4 c4) = true := r4At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n4At0 : treeBlock 0 8 (checkNode d4 c4) = true := by decide +kernel
theorem n4 : treeBlock 0 8 (checkNode d4 c4) = true := n4At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4 : Lower d4.mask d4.roots (resultWord d4) (d4.fuel+1) :=
  certificateLower d4 c4 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r4 n4

def d5 : SearchCertificate := ⟨371712,[11264, 33792, 67584, 270336, 360448],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x683c200a080481a120803c200b0682c1a0a,0xb83006c947,0x6c936c0093⟩
def c5 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r5At0 : treeBlock 0 32 (checkRoot d5 c5) = true := by decide +kernel
theorem r5 : treeBlock 0 32 (checkRoot d5 c5) = true := r5At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n5At0 : treeBlock 0 8 (checkNode d5 c5) = true := by decide +kernel
theorem n5 : treeBlock 0 8 (checkNode d5 c5) = true := n5At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5 : Lower d5.mask d5.roots (resultWord d5) (d5.fuel+1) :=
  certificateLower d5 c5 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r5 n5

def d6 : SearchCertificate := ⟨393612,[12, 384, 131204, 262408, 393216],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x6070400822120404806120881c1007088080602,0x703863e1883,0x4ada9294911⟩
def c6 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r6At0 : treeBlock 0 32 (checkRoot d6 c6) = true := by decide +kernel
theorem r6 : treeBlock 0 32 (checkRoot d6 c6) = true := r6At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n6At0 : treeBlock 0 13 (checkNode d6 c6) = true := by decide +kernel
theorem n6 : treeBlock 0 13 (checkNode d6 c6) = true := n6At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6 : Lower d6.mask d6.roots (resultWord d6) (d6.fuel+1) :=
  certificateLower d6 c6 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r6 n6

def d7 : SearchCertificate := ⟨405516,[12, 12288, 135172, 270344, 393216],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x60c068082212068480612088301a0c088080602,0x703863e1883,0x4ada9294911⟩
def c7 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r7At0 : treeBlock 0 32 (checkRoot d7 c7) = true := by decide +kernel
theorem r7 : treeBlock 0 32 (checkRoot d7 c7) = true := r7At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n7At0 : treeBlock 0 13 (checkNode d7 c7) = true := by decide +kernel
theorem n7 : treeBlock 0 13 (checkNode d7 c7) = true := n7At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7 : Lower d7.mask d7.roots (resultWord d7) (d7.fuel+1) :=
  certificateLower d7 c7 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r7 n7

def d8 : SearchCertificate := ⟨405888,[384, 12288, 135296, 270592, 393216],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x100c0681c2212068481012088301a0c0881c1007,0x703863e1883,0x4ada9294911⟩
def c8 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r8At0 : treeBlock 0 32 (checkRoot d8 c8) = true := by decide +kernel
theorem r8 : treeBlock 0 32 (checkRoot d8 c8) = true := r8At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n8At0 : treeBlock 0 13 (checkNode d8 c8) = true := by decide +kernel
theorem n8 : treeBlock 0 13 (checkNode d8 c8) = true := n8At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8 : Lower d8.mask d8.roots (resultWord d8) (d8.fuel+1) :=
  certificateLower d8 c8 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r8 n8

def d9 : SearchCertificate := ⟨425997,[13, 32769, 131076, 262152, 425984],3,13,4,10,8,4,0x3145021714102041c00680160054014003400b001c0050,0xf0f0f0f0f0e1e0e0c2c0b1b09209,0x2c10cc52c08ac72b14902201c70698165055014303480b101c005,9,0x120183c221201848220f0003c2202018080002,0x1f8b001d3007,0x545115213ab⟩
def c9 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r9At0 : treeBlock 0 32 (checkRoot d9 c9) = true := by decide +kernel
theorem r9 : treeBlock 0 32 (checkRoot d9 c9) = true := r9At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n9At0 : treeBlock 0 13 (checkNode d9 c9) = true := by decide +kernel
theorem n9 : treeBlock 0 13 (checkNode d9 c9) = true := n9At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9 : Lower d9.mask d9.roots (resultWord d9) (d9.fuel+1) :=
  certificateLower d9 c9 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r9 n9

def d10 : SearchCertificate := ⟨426400,[416, 32800, 131200, 262400, 425984],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x403c22050884810120883c22070401c1005,0xb83006c947,0x6c936c0093⟩
def c10 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r10At0 : treeBlock 0 32 (checkRoot d10 c10) = true := by decide +kernel
theorem r10 : treeBlock 0 32 (checkRoot d10 c10) = true := r10At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n10At0 : treeBlock 0 8 (checkNode d10 c10) = true := by decide +kernel
theorem n10 : treeBlock 0 8 (checkNode d10 c10) = true := n10At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10 : Lower d10.mask d10.roots (resultWord d10) (d10.fuel+1) :=
  certificateLower d10 c10 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r10 n10

def d11 : SearchCertificate := ⟨439296,[13312, 33792, 135168, 270336, 425984],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x683c220a088481a120883c220c068301a0a,0xb83006c947,0x6c936c0093⟩
def c11 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r11At0 : treeBlock 0 32 (checkRoot d11 c11) = true := by decide +kernel
theorem r11 : treeBlock 0 32 (checkRoot d11 c11) = true := r11At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n11At0 : treeBlock 0 8 (checkNode d11 c11) = true := by decide +kernel
theorem n11 : treeBlock 0 8 (checkNode d11 c11) = true := n11At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11 : Lower d11.mask d11.roots (resultWord d11) (d11.fuel+1) :=
  certificateLower d11 c11 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r11 n11

def d12 : SearchCertificate := ⟨473088,[14336, 67584, 135168, 270336, 458752],3,13,4,10,8,4,0x31460414082c7041c00680190060016003400b00240070,0xf0f0f0f0f0f0f0d2c1c0c0a29109,0x3314b022c109c528089c7201c70698195061016303480b1024007,9,0x200c0882c2212080481a12088301a0c0802c1a0b,0x7038431078f,0x1ea0ab224415⟩
def c12 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r12At0 : treeBlock 0 32 (checkRoot d12 c12) = true := by decide +kernel
theorem r12 : treeBlock 0 32 (checkRoot d12 c12) = true := r12At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n12At0 : treeBlock 0 13 (checkNode d12 c12) = true := by decide +kernel
theorem n12 : treeBlock 0 13 (checkNode d12 c12) = true := n12At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12 : Lower d12.mask d12.roots (resultWord d12) (d12.fuel+1) :=
  certificateLower d12 c12 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r12 n12

def d13 : SearchCertificate := ⟨5243045,[5, 160, 1048609, 4194436, 5242880],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x1c2c050b05000140b01c00050b0080002,0x308b74cc03,0x6a6a950095⟩
def c13 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r13At0 : treeBlock 0 32 (checkRoot d13 c13) = true := by decide +kernel
theorem r13 : treeBlock 0 32 (checkRoot d13 c13) = true := r13At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n13At0 : treeBlock 0 8 (checkNode d13 c13) = true := by decide +kernel
theorem n13 : treeBlock 0 8 (checkNode d13 c13) = true := n13At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13 : Lower d13.mask d13.roots (resultWord d13) (d13.fuel+1) :=
  certificateLower d13 c13 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r13 n13

def d14 : SearchCertificate := ⟨5248005,[5, 5120, 1049601, 4198404, 5242880],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x302c0a0b05000140b030000a0b0080002,0x308b74cc03,0x6a6a950095⟩
def c14 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r14At0 : treeBlock 0 32 (checkRoot d14 c14) = true := by decide +kernel
theorem r14 : treeBlock 0 32 (checkRoot d14 c14) = true := r14At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n14At0 : treeBlock 0 8 (checkNode d14 c14) = true := by decide +kernel
theorem n14 : treeBlock 0 8 (checkNode d14 c14) = true := n14At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14 : Lower d14.mask d14.roots (resultWord d14) (d14.fuel+1) :=
  certificateLower d14 c14 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r14 n14

def d15 : SearchCertificate := ⟨5406725,[5, 163840, 1081345, 4325380, 5242880],3,13,4,10,8,4,0x3143020f14102041a0064016005400d002c009001c0050,0xf0f0f0f0e1e0d1d0d0d0b2b09209,0x2c1c9073314b022b14902201a7065816505500d302c809101c005,9,0x22140b03c2c1400050220f0003c2c02088080002,0x16003fe13007,0xc4eb0a62429⟩
def c15 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r15At0 : treeBlock 0 32 (checkRoot d15 c15) = true := by decide +kernel
theorem r15 : treeBlock 0 32 (checkRoot d15 c15) = true := r15At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n15At0 : treeBlock 0 13 (checkNode d15 c15) = true := by decide +kernel
theorem n15 : treeBlock 0 13 (checkNode d15 c15) = true := n15At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15 : Lower d15.mask d15.roots (resultWord d15) (d15.fuel+1) :=
  certificateLower d15 c15 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r15 n15

def d16 : SearchCertificate := ⟨6291654,[6, 192, 2097218, 4194436, 6291456],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x207030082c150305402150b01c0c070b0080202,0x70c79c21883,0x4a256d54911⟩
def c16 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r16At0 : treeBlock 0 32 (checkRoot d16 c16) = true := by decide +kernel
theorem r16 : treeBlock 0 32 (checkRoot d16 c16) = true := r16At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n16At0 : treeBlock 0 13 (checkNode d16 c16) = true := by decide +kernel
theorem n16 : treeBlock 0 13 (checkNode d16 c16) = true := n16At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16 : Lower d16.mask d16.roots (resultWord d16) (d16.fuel+1) :=
  certificateLower d16 c16 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r16 n16

def d17 : SearchCertificate := ⟨6297606,[6, 6144, 2099202, 4198404, 6291456],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x8302c0b0b05402150b030020b0b0080202,0x308b74cc03,0x6a6a950095⟩
def c17 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r17At0 : treeBlock 0 32 (checkRoot d17 c17) = true := by decide +kernel
theorem r17 : treeBlock 0 32 (checkRoot d17 c17) = true := r17At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n17At0 : treeBlock 0 8 (checkNode d17 c17) = true := by decide +kernel
theorem n17 : treeBlock 0 8 (checkNode d17 c17) = true := n17At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17 : Lower d17.mask d17.roots (resultWord d17) (d17.fuel+1) :=
  certificateLower d17 c17 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r17 n17

def d18 : SearchCertificate := ⟨6297792,[192, 6144, 2099264, 4198528, 6291456],3,8,4,10,7,3,0x41b1c10680190058015002c0070,0x4080e5c3870e1886,0x7041b1c50690193058815102c007,8,0x30302c0b0b0540c150b0300c0b0b01c0c07,0x308b74cc03,0x6a6a950095⟩
def c18 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r18At0 : treeBlock 0 32 (checkRoot d18 c18) = true := by decide +kernel
theorem r18 : treeBlock 0 32 (checkRoot d18 c18) = true := r18At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n18At0 : treeBlock 0 8 (checkNode d18 c18) = true := by decide +kernel
theorem n18 : treeBlock 0 8 (checkNode d18 c18) = true := n18At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18 : Lower d18.mask d18.roots (resultWord d18) (d18.fuel+1) :=
  certificateLower d18 c18 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r18 n18

def d19 : SearchCertificate := ⟨7340039,[7, 1048577, 2097154, 4194308, 7340032],3,13,4,10,8,4,0x31460414082c7041c00680190060016003400b00240070,0xf0f0f0f0f0f0f0d2c1c0c0a29109,0x3314b022c109c528089c7201c70698195061016303480b1024007,9,0x15008502c15008542c14000502c02008080002,0x1f803d813007,0x542a28a13ab⟩
def c19 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r19At0 : treeBlock 0 32 (checkRoot d19 c19) = true := by decide +kernel
theorem r19 : treeBlock 0 32 (checkRoot d19 c19) = true := r19At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n19At0 : treeBlock 0 13 (checkNode d19 c19) = true := by decide +kernel
theorem n19 : treeBlock 0 13 (checkNode d19 c19) = true := n19At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19 : Lower d19.mask d19.roots (resultWord d19) (d19.fuel+1) :=
  certificateLower d19 c19 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r19 n19

def d20 : SearchCertificate := ⟨7340256,[224, 1048608, 2097216, 4194432, 7340032],3,8,4,5,7,3,0xe2c0781a0b03416070,0x408101cb870e1886,0x7e341789a3b1345607,8,0x30502c050b0540c150b0502c070301c0c05,0xb80630c947,0x6c6c930093⟩
def c20 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r20At0 : treeBlock 0 32 (checkRoot d20 c20) = true := by decide +kernel
theorem r20 : treeBlock 0 32 (checkRoot d20 c20) = true := r20At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n20At0 : treeBlock 0 8 (checkNode d20 c20) = true := by decide +kernel
theorem n20 : treeBlock 0 8 (checkNode d20 c20) = true := n20At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20 : Lower d20.mask d20.roots (resultWord d20) (d20.fuel+1) :=
  certificateLower d20 c20 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r20 n20

def d21 : SearchCertificate := ⟨10823680,[10240, 327680, 2164736, 8658944, 10485760],3,8,4,10,7,3,0xc7171c40680190058015002c0070,0x408101cb160c1806,0x7c71b1c50690193058815102c007,8,0x805c1a150685c2015080481a120802c1a0b,0xf0ac530c03,0x659a9a65⟩
def c21 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r21At0 : treeBlock 0 32 (checkRoot d21 c21) = true := by decide +kernel
theorem r21 : treeBlock 0 32 (checkRoot d21 c21) = true := r21At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n21At0 : treeBlock 0 8 (checkNode d21 c21) = true := by decide +kernel
theorem n21 : treeBlock 0 8 (checkNode d21 c21) = true := n21At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21 : Lower d21.mask d21.roots (resultWord d21) (d21.fuel+1) :=
  certificateLower d21 c21 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r21 n21

def d22 : SearchCertificate := ⟨12583308,[12, 384, 4194436, 8388872, 12582912],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x607040082c170405c06170b01c10070b0080602,0x703863e1883,0x4ada9294911⟩
def c22 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r22At0 : treeBlock 0 32 (checkRoot d22 c22) = true := by decide +kernel
theorem r22 : treeBlock 0 32 (checkRoot d22 c22) = true := r22At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n22At0 : treeBlock 0 13 (checkNode d22 c22) = true := by decide +kernel
theorem n22 : treeBlock 0 13 (checkNode d22 c22) = true := n22At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22 : Lower d22.mask d22.roots (resultWord d22) (d22.fuel+1) :=
  certificateLower d22 c22 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r22 n22

def d23 : SearchCertificate := ⟨12595212,[12, 12288, 4198404, 8396808, 12582912],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x60c068082c170685c06170b0301a0c0b0080602,0x703863e1883,0x4ada9294911⟩
def c23 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r23At0 : treeBlock 0 32 (checkRoot d23 c23) = true := by decide +kernel
theorem r23 : treeBlock 0 32 (checkRoot d23 c23) = true := r23At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n23At0 : treeBlock 0 13 (checkNode d23 c23) = true := by decide +kernel
theorem n23 : treeBlock 0 13 (checkNode d23 c23) = true := n23At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b23 : Lower d23.mask d23.roots (resultWord d23) (d23.fuel+1) :=
  certificateLower d23 c23 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r23 n23

def d24 : SearchCertificate := ⟨12595584,[384, 12288, 4198528, 8397056, 12582912],3,13,4,10,8,4,0x86020c10204041c006801900600160054014002c0070,0xf0f0f0f0f0f0f0d2d0d0b2a19109,0x2b14c022714b022810904201c706981950610163054814102c007,9,0x100c0681c2c170685c10170b0301a0c0b01c1007,0x703863e1883,0x4ada9294911⟩
def c24 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r24At0 : treeBlock 0 32 (checkRoot d24 c24) = true := by decide +kernel
theorem r24 : treeBlock 0 32 (checkRoot d24 c24) = true := r24At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n24At0 : treeBlock 0 13 (checkNode d24 c24) = true := by decide +kernel
theorem n24 : treeBlock 0 13 (checkNode d24 c24) = true := n24At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24 : Lower d24.mask d24.roots (resultWord d24) (d24.fuel+1) :=
  certificateLower d24 c24 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r24 n24

def d25 : SearchCertificate := ⟨12976140,[12, 393216, 4325380, 8650760, 12582912],3,13,4,10,8,4,0x3143020f14102041a0064016005400d002c009001c0050,0xf0f0f0f0e1e0d1d0d0d0b2b09209,0x2c1c9073314b022b14902201a7065816505500d302c809101c005,9,0x22170b0482c170185c2212018482c02088080602,0x160fc01d3007,0xc414f5a2429⟩
def c25 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r25At0 : treeBlock 0 32 (checkRoot d25 c25) = true := by decide +kernel
theorem r25 : treeBlock 0 32 (checkRoot d25 c25) = true := r25At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n25At0 : treeBlock 0 13 (checkNode d25 c25) = true := by decide +kernel
theorem n25 : treeBlock 0 13 (checkNode d25 c25) = true := n25At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b25 : Lower d25.mask d25.roots (resultWord d25) (d25.fuel+1) :=
  certificateLower d25 c25 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r25 n25

def d26 : SearchCertificate := ⟨12976512,[384, 393216, 4325504, 8651008, 12582912],3,13,4,10,8,4,0x3143020f14102041a0064016005400d002c009001c0050,0xf0f0f0f0e1e0d1d0d0d0b2b09209,0x2c1c9073314b022b14902201a7065816505500d302c809101c005,9,0x22170b0482c170405c2212040482c070881c1007,0x160fc01d3007,0xc414f5a2429⟩
def c26 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r26At0 : treeBlock 0 32 (checkRoot d26 c26) = true := by decide +kernel
theorem r26 : treeBlock 0 32 (checkRoot d26 c26) = true := r26At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n26At0 : treeBlock 0 13 (checkNode d26 c26) = true := by decide +kernel
theorem n26 : treeBlock 0 13 (checkNode d26 c26) = true := n26At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b26 : Lower d26.mask d26.roots (resultWord d26) (d26.fuel+1) :=
  certificateLower d26 c26 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r26 n26

def d27 : SearchCertificate := ⟨12988416,[12288, 393216, 4329472, 8658944, 12582912],3,13,4,10,8,4,0x3143020f14102041a0064016005400d002c009001c0050,0xf0f0f0f0e1e0d1d0d0d0b2b09209,0x2c1c9073314b022b14902201a7065816505500d302c809101c005,9,0x22170b0482c170685c2212068482c0c088301a0c,0x160fc01d3007,0xc414f5a2429⟩
def c27 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r27At0 : treeBlock 0 32 (checkRoot d27 c27) = true := by decide +kernel
theorem r27 : treeBlock 0 32 (checkRoot d27 c27) = true := r27At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n27At0 : treeBlock 0 13 (checkNode d27 c27) = true := by decide +kernel
theorem n27 : treeBlock 0 13 (checkNode d27 c27) = true := n27At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b27 : Lower d27.mask d27.roots (resultWord d27) (d27.fuel+1) :=
  certificateLower d27 c27 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r27 n27

def d28 : SearchCertificate := ⟨13631904,[416, 1048608, 4194432, 8388864, 13631488],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x40502c050b05c10170b0502c070401c1005,0xb83006c947,0x6c936c0093⟩
def c28 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r28At0 : treeBlock 0 32 (checkRoot d28 c28) = true := by decide +kernel
theorem r28 : treeBlock 0 32 (checkRoot d28 c28) = true := r28At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n28At0 : treeBlock 0 8 (checkNode d28 c28) = true := by decide +kernel
theorem n28 : treeBlock 0 8 (checkNode d28 c28) = true := n28At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b28 : Lower d28.mask d28.roots (resultWord d28) (d28.fuel+1) :=
  certificateLower d28 c28 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r28 n28

def d29 : SearchCertificate := ⟨13644800,[13312, 1049600, 4198400, 8396800, 13631488],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x68502c0a0b05c1a170b0502c0c068301a0a,0xb83006c947,0x6c936c0093⟩
def c29 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r29At0 : treeBlock 0 32 (checkRoot d29 c29) = true := by decide +kernel
theorem r29 : treeBlock 0 32 (checkRoot d29 c29) = true := r29At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n29At0 : treeBlock 0 8 (checkNode d29 c29) = true := by decide +kernel
theorem n29 : treeBlock 0 8 (checkNode d29 c29) = true := n29At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b29 : Lower d29.mask d29.roots (resultWord d29) (d29.fuel+1) :=
  certificateLower d29 c29 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r29 n29

def d30 : SearchCertificate := ⟨14680078,[14, 2097154, 4194308, 8388616, 14680064],3,13,4,10,8,4,0x3145021714102041c00680160054014003400b001c0050,0xf0f0f0f0f0e1e0e0c2c0b1b09209,0x2c10cc52c08ac72b14902201c70698165055014303480b101c005,9,0x217018542c170185c2c15008542c02018080202,0x1f8b001d3007,0x545115213ab⟩
def c30 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r30At0 : treeBlock 0 32 (checkRoot d30 c30) = true := by decide +kernel
theorem r30 : treeBlock 0 32 (checkRoot d30 c30) = true := r30At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n30At0 : treeBlock 0 13 (checkNode d30 c30) = true := by decide +kernel
theorem n30 : treeBlock 0 13 (checkNode d30 c30) = true := n30At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b30 : Lower d30.mask d30.roots (resultWord d30) (d30.fuel+1) :=
  certificateLower d30 c30 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r30 n30

def d31 : SearchCertificate := ⟨14680512,[448, 2097216, 4194432, 8388864, 14680064],3,13,4,10,8,4,0x3145021714102041c00680160054014003400b001c0050,0xf0f0f0f0f0e1e0e0c2c0b1b09209,0x2c10cc52c08ac72b14902201c70698165055014303480b101c005,9,0xc17040542c170405c2c15030542c070401c0c07,0x1f8b001d3007,0x545115213ab⟩
def c31 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r31At0 : treeBlock 0 32 (checkRoot d31 c31) = true := by decide +kernel
theorem r31 : treeBlock 0 32 (checkRoot d31 c31) = true := r31At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n31At0 : treeBlock 0 13 (checkNode d31 c31) = true := by decide +kernel
theorem n31 : treeBlock 0 13 (checkNode d31 c31) = true := n31At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b31 : Lower d31.mask d31.roots (resultWord d31) (d31.fuel+1) :=
  certificateLower d31 c31 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r31 n31

def d32 : SearchCertificate := ⟨14694400,[14336, 2099200, 4198400, 8396800, 14680064],3,8,4,5,7,3,0xe240b81a0b03416070,0x40810203970c5806,0x7e341789a3b1345607,8,0x68542c0b0b05c1a170b0542c0c068301a0b,0xb83006c947,0x6c936c0093⟩
def c32 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r32At0 : treeBlock 0 32 (checkRoot d32 c32) = true := by decide +kernel
theorem r32 : treeBlock 0 32 (checkRoot d32 c32) = true := r32At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n32At0 : treeBlock 0 8 (checkNode d32 c32) = true := by decide +kernel
theorem n32 : treeBlock 0 8 (checkNode d32 c32) = true := n32At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b32 : Lower d32.mask d32.roots (resultWord d32) (d32.fuel+1) :=
  certificateLower d32 c32 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r32 n32

def d33 : SearchCertificate := ⟨5406885,[5, 160, 163840, 1081377, 4325508, 5242880],4,42,6,11,10,4,0xe44041d638d810640e2ec51002063282c0e16ca0a65043281d8e0cc9056382e200d8e86c68362818120c088602036501620058f02c7416380b1404090204410100836001a800cc005c002d00158006c002e001300078002c0,0x2f0bc2f0bc2f0bc2f0b86d1b42d0b42d0acab0a8691a067198660982609826098242902409023184a01801f1785d16c9b051d312e00b,0x5204290393b1ca0084ec7250213010918c4a072462918088c0844ca2103903287d943cca1d638e3246d8e35881963ac31a5d8a2c0495022a0084d9425881163c831d3d8e1cc50d02460112c04140d8906a40331c170c0b45056201b0c0b8404c101e000b,15,0x22140b03c00070b01422050b05000140883c000f0b01c2207000142c02088080002,0x21801037df908300e1c0007,0x15126eb6229312480001149⟩
def c33 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r33At0 : treeBlock 0 64 (checkRoot d33 c33) = true := by decide +kernel
theorem r33 : treeBlock 0 64 (checkRoot d33 c33) = true := r33At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At0 : treeBlock 0 32 (checkNode d33 c33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n33At32 : treeBlock 32 10 (checkNode d33 c33) = true := by decide +kernel
theorem n33 : treeBlock 0 42 (checkNode d33 c33) = true := (@treeBlock_merge 0 32 10 (checkNode d33 c33) n33At0 n33At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b33 : Lower d33.mask d33.roots (resultWord d33) (d33.fuel+1) :=
  certificateLower d33 c33 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r33 n33

def d34 : SearchCertificate := ⟨5411845,[5, 5120, 163840, 1082369, 4329476, 5242880],4,42,6,11,10,4,0xe44041d638d810640e2ec51002063282c0e16ca0a65043281d8e0cc9056382e200d8e86c68362818120c088602036501620058f02c7416380b1404090204410100836001a800cc005c002d00158006c002e001300078002c0,0x2f0bc2f0bc2f0bc2f0b86d1b42d0b42d0acab0a8691a067198660982609826098242902409023184a01801f1785d16c9b051d312e00b,0x5204290393b1ca0084ec7250213010918c4a072462918088c0844ca2103903287d943cca1d638e3246d8e35881963ac31a5d8a2c0495022a0084d9425881163c831d3d8e1cc50d02460112c04140d8906a40331c170c0b45056201b0c0b8404c101e000b,15,0x22140b03c000c0b028220a0b05000140883c000f0b030220c000282c02088080002,0x21801037df908300e1c0007,0x15126eb6229312480001149⟩
def c34 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r34At0 : treeBlock 0 64 (checkRoot d34 c34) = true := by decide +kernel
theorem r34 : treeBlock 0 64 (checkRoot d34 c34) = true := r34At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n34At0 : treeBlock 0 32 (checkNode d34 c34) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n34At32 : treeBlock 32 10 (checkNode d34 c34) = true := by decide +kernel
theorem n34 : treeBlock 0 42 (checkNode d34 c34) = true := (@treeBlock_merge 0 32 10 (checkNode d34 c34) n34At0 n34At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b34 : Lower d34.mask d34.roots (resultWord d34) (d34.fuel+1) :=
  certificateLower d34 c34 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r34 n34

def d35 : SearchCertificate := ⟨6297798,[6, 192, 6144, 2099266, 4198532, 6291456],4,42,6,11,10,4,0xe44c519020a81c480e220610638601c2c0616c70a6384e20218a10078803a4012200890040801040101f1008c50403c201d100888038401020100c08058a01020083c001b000d4006800330017000b40058002b000b8003c0,0x2f0bc2f0bc2f0bc2f0bc2d2b42d0b06c0b02c0b02c0a8aa0a82a0a4690a067198651942509063184a017c57858560580f7384d12c80b,0x520727021401ca18a4802270213010980e4a072403118108d8e440721019031c7d8e3d881d628e01e6c0eb40499022c0105c042c0415c40a3144c0f240751022800e3c041c040d02066282c08140f0906c40351c1a0c0cc505c202d0c16040ac102e000f,15,0xc0c008302c0b0081c0c020b0540c15008542c0c0302c020b0b01c0c070b0080202,0x1c06c4f2761c1c04060403,0x925124adb6a00022922891⟩
def c35 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r35At0 : treeBlock 0 64 (checkRoot d35 c35) = true := by decide +kernel
theorem r35 : treeBlock 0 64 (checkRoot d35 c35) = true := r35At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n35At0 : treeBlock 0 32 (checkNode d35 c35) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n35At32 : treeBlock 32 10 (checkNode d35 c35) = true := by decide +kernel
theorem n35 : treeBlock 0 42 (checkNode d35 c35) = true := (@treeBlock_merge 0 32 10 (checkNode d35 c35) n35At0 n35At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b35 : Lower d35.mask d35.roots (resultWord d35) (d35.fuel+1) :=
  certificateLower d35 c35 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r35 n35

def d36 : SearchCertificate := ⟨12976524,[12, 384, 393216, 4325508, 8651016, 12582912],4,18,5,10,8,3,0x1028204c506090c11182030206080b140824104420804080836005c009800f00160,0x9090909090909090909090909089815d512d05,0x220840107e28e049a08b0105810a04138a201238226040a04101b182e204c207800b,16,0x885c2c120181c10020b05c10170185c22120404806120b01c22070401c2c02088080602,0x8e00cfc0303f41c020381007,0x482436c9c936811214882241⟩
def c36 : List (Nat × List Nat × Nat × Nat) := [cutFact d6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r36At0 : treeBlock 0 64 (checkRoot d36 c36) = true := by decide +kernel
theorem r36 : treeBlock 0 64 (checkRoot d36 c36) = true := r36At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n36At0 : treeBlock 0 18 (checkNode d36 c36) = true := by decide +kernel
theorem n36 : treeBlock 0 18 (checkNode d36 c36) = true := n36At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b36 : Lower d36.mask d36.roots (resultWord d36) (d36.fuel+1) :=
  certificateLower d36 c36 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b6) (by decide +kernel) r36 n36

def d37 : SearchCertificate := ⟨12988428,[12, 12288, 393216, 4329476, 8658952, 12582912],4,18,5,10,8,3,0x1028204c506090c11182030206080b140824104420804080836005c009800f00160,0x9090909090909090909090909089815d512d05,0x220840107e28e049a08b0105810a04138a201238226040a04101b182e204c207800b,16,0x885c2c12018301a020b05c1a170185c22120684806120b030220c068302c02088080602,0x8e00cfc0303f41c020381007,0x482436c9c936811214882241⟩
def c37 : List (Nat × List Nat × Nat × Nat) := [cutFact d7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r37At0 : treeBlock 0 64 (checkRoot d37 c37) = true := by decide +kernel
theorem r37 : treeBlock 0 64 (checkRoot d37 c37) = true := r37At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n37At0 : treeBlock 0 18 (checkNode d37 c37) = true := by decide +kernel
theorem n37 : treeBlock 0 18 (checkNode d37 c37) = true := n37At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b37 : Lower d37.mask d37.roots (resultWord d37) (d37.fuel+1) :=
  certificateLower d37 c37 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b7) (by decide +kernel) r37 n37

def d38 : SearchCertificate := ⟨12988800,[384, 12288, 393216, 4329600, 8659200, 12582912],4,18,5,10,8,3,0x1028204c506090c11182030206080b140824104420804080836005c009800f00160,0x9090909090909090909090909089815d512d05,0x220840107e28e049a08b0105810a04138a201238226040a04101b182e204c207800b,16,0x885c2c12040301a070b05c1a170405c22120684810120b030220c068302c070881c1007,0x8e00cfc0303f41c020381007,0x482436c9c936811214882241⟩
def c38 : List (Nat × List Nat × Nat × Nat) := [cutFact d8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r38At0 : treeBlock 0 64 (checkRoot d38 c38) = true := by decide +kernel
theorem r38 : treeBlock 0 64 (checkRoot d38 c38) = true := r38At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n38At0 : treeBlock 0 18 (checkNode d38 c38) = true := by decide +kernel
theorem n38 : treeBlock 0 18 (checkNode d38 c38) = true := n38At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b38 : Lower d38.mask d38.roots (resultWord d38) (d38.fuel+1) :=
  certificateLower d38 c38 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b8) (by decide +kernel) r38 n38

def d39 : SearchCertificate := ⟨15729120,[480, 1048608, 2097216, 4194432, 8388864, 15728640],4,42,6,11,10,4,0x83c021963898183c0e1c070d038601c2c1414c70905043281c060f8806628301e180e8c0706024301118040cca05c5018100f1002c78163a0b140409020341010083c001d000d8005c002b0015000740036001700078002c0,0x2f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2d2b42c1b02c0a8aa0a82a0a8291a0680a0271986519063188611805f17495850540489202dc0b,0x460729021401c998a5002270213b1c94084c0625039201c8c0e440721051031c7c143cca1d018e6206d8a34079903ac01c5c092c0455010a3284f14240411c40831e3d8e9cc50d024600d2c04140f0907440361c170c0ac5054201d0c0d8405c101e000b,15,0xc17040541014030502c050b05c10170b0540c150b0502c070401c0c07040140c05,0x3df0430000388300e11841f,0x358310a0d612114000794f⟩
def c39 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r39At0 : treeBlock 0 64 (checkRoot d39 c39) = true := by decide +kernel
theorem r39 : treeBlock 0 64 (checkRoot d39 c39) = true := r39At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n39At0 : treeBlock 0 32 (checkNode d39 c39) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n39At32 : treeBlock 32 10 (checkNode d39 c39) = true := by decide +kernel
theorem n39 : treeBlock 0 42 (checkNode d39 c39) = true := (@treeBlock_merge 0 32 10 (checkNode d39 c39) n39At0 n39At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b39 : Lower d39.mask d39.roots (resultWord d39) (d39.fuel+1) :=
  certificateLower d39 c39 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r39 n39

def d40 : SearchCertificate := ⟨229607,[7, 224, 32801, 65602, 131204, 229376],4,19,5,12,9,4,0x3143c07140209934400e218a0ac50401c198e040e800720037001b000d4005c002d000d8005c001e0,0xa0502813190c8241209044602e270381a2c158ac1420a,0x900e498a2203900107c9a38071ac50c628580e28c7120748039381b980d8a06a402e18168806c202e000f,20,0x303c020f0801c02070001c2205080140205080080c020883c200f0003c22070301c0c05000142202008080002,0xc038038c6700000c73983f07800c07,0x26b4404244f3d3208089804305908b⟩
def c40 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r40At0 : treeBlock 0 64 (checkRoot d40 c40) = true := by decide +kernel
theorem r40 : treeBlock 0 64 (checkRoot d40 c40) = true := r40At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n40At0 : treeBlock 0 19 (checkNode d40 c40) = true := by decide +kernel
theorem n40 : treeBlock 0 19 (checkNode d40 c40) = true := n40At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b40 : Lower d40.mask d40.roots (resultWord d40) (d40.fuel+1) :=
  certificateLower d40 c40 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r40 n40

def d41 : SearchCertificate := ⟨371723,[11, 11264, 33793, 67586, 270344, 360448],4,19,5,11,9,4,0x6511c68a050a03880386650403836382050107c00740072006c006a005c005a0036002e001e0,0xa04c643209048241209040a00f178385c0d160ac5420a,0x901c93288e348028781c701c6b28601c5b1c5028483e403a383930362835202e182d101b0817000f,20,0x84800120683c060f0083c060b0002c200a01828020a080481a1201848200f0003c200b0682c020b06828000a,0xf83e0c03800601c39c6307c1f00000,0x12503498a89654420212010adeca5⟩
def c41 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r41At0 : treeBlock 0 64 (checkRoot d41 c41) = true := by decide +kernel
theorem r41 : treeBlock 0 64 (checkRoot d41 c41) = true := r41At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n41At0 : treeBlock 0 19 (checkNode d41 c41) = true := by decide +kernel
theorem n41 : treeBlock 0 19 (checkNode d41 c41) = true := n41At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b41 : Lower d41.mask d41.roots (resultWord d41) (d41.fuel+1) :=
  certificateLower d41 c41 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r41 n41

def d42 : SearchCertificate := ⟨426413,[13, 416, 32801, 131204, 262408, 425984],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x48100f0183c06070001c220501814100208848101201848220f0003c22070401c1005000142202018080002,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c42 : List (Nat × List Nat × Nat × Nat) := [cutFact d3,cutFact d10,cutFact d6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r42At0 : treeBlock 0 64 (checkRoot d42 c42) = true := by decide +kernel
theorem r42 : treeBlock 0 64 (checkRoot d42 c42) = true := r42At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n42At0 : treeBlock 0 32 (checkNode d42 c42) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n42At32 : treeBlock 32 32 (checkNode d42 c42) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n42At64 : treeBlock 64 3 (checkNode d42 c42) = true := by decide +kernel
theorem n42 : treeBlock 0 67 (checkNode d42 c42) = true := (@treeBlock_merge 0 32 35 (checkNode d42 c42) n42At0 (@treeBlock_merge 32 32 3 (checkNode d42 c42) n42At32 n42At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b42 : Lower d42.mask d42.roots (resultWord d42) (d42.fuel+1) :=
  certificateLower d42 c42 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b6) b10) b3) (by decide +kernel) r42 n42

def d43 : SearchCertificate := ⟨439309,[13, 13312, 33793, 135172, 270344, 425984],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x481a0f0183c060c00030220a018281a02088481a1201848220f0003c220c068301a0a000282202018080002,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c43 : List (Nat × List Nat × Nat × Nat) := [cutFact d4,cutFact d11,cutFact d7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r43At0 : treeBlock 0 64 (checkRoot d43 c43) = true := by decide +kernel
theorem r43 : treeBlock 0 64 (checkRoot d43 c43) = true := r43At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n43At0 : treeBlock 0 32 (checkNode d43 c43) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n43At32 : treeBlock 32 32 (checkNode d43 c43) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n43At64 : treeBlock 64 3 (checkNode d43 c43) = true := by decide +kernel
theorem n43 : treeBlock 0 67 (checkNode d43 c43) = true := (@treeBlock_merge 0 32 35 (checkNode d43 c43) n43At0 (@treeBlock_merge 32 32 3 (checkNode d43 c43) n43At32 n43At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b43 : Lower d43.mask d43.roots (resultWord d43) (d43.fuel+1) :=
  certificateLower d43 c43 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b7) b11) b4) (by decide +kernel) r43 n43

def d44 : SearchCertificate := ⟨439712,[416, 13312, 33824, 135296, 270592, 425984],4,43,6,11,10,4,0x10798c38c516010b0103c141a040c0205b1e280d140409020401d1c0d0e04870103b2819940ac50403c201d100e0804840222008100806c70203810100808020f000740039001c000d8006a00340017000b40058001b000b8003c0,0xe0380e0380e0380e0380e0380e0380dc761d8351d4350d0740d0322c8320c8320c4701bc6f0b86d1b06579063171db168528444e33440d,0x9c08540429631381ca18a4e0226021301098084a0a240211810471044c794629081a6c0924045c01100107c081d8813628f01d740d380498022d808699432ca0dc40c3145c0f2c0755038a0124c08a40211020831c3c0e1c040d020603c2c1d140e4907040361c1a8c0d0505c202d0c160406c102e000f,18,0x683c100f04030220a040281a07088141a05088481a1204048220f088301a0c0682822070401c1005,0xc0f000380240db6c49380e01c07,0x12993b59b12990000085461a083⟩
def c44 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r44At0 : treeBlock 0 64 (checkRoot d44 c44) = true := by decide +kernel
theorem r44 : treeBlock 0 64 (checkRoot d44 c44) = true := r44At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n44At0 : treeBlock 0 32 (checkNode d44 c44) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n44At32 : treeBlock 32 11 (checkNode d44 c44) = true := by decide +kernel
theorem n44 : treeBlock 0 43 (checkNode d44 c44) = true := (@treeBlock_merge 0 32 11 (checkNode d44 c44) n44At0 n44At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b44 : Lower d44.mask d44.roots (resultWord d44) (d44.fuel+1) :=
  certificateLower d44 c44 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r44 n44

def d45 : SearchCertificate := ⟨473102,[14, 14336, 67586, 135172, 270344, 458752],5,82,7,12,12,5,0x18d1f99a3f6347d260f40a1d9943500860628b00796310270284a0388404100081d01c2e6284b0f084a01064020668400d0800e103341e0503c07078140e01c1cc6834c7068140d32a1803c3004860088c010186542c0a8580f0b01c160242d8d0518e0a32a1265024c78480f090111265420c7840150801e100381cc78300f0631e0a05414078280e0431d060240d8a8118e8201204c540407008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xdc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0da1d62d41d02ce1cc1ca1c81c80c80c80c61c60c41c40c40c40c40be3bc1bc0bc0b63b60b60b60b60b03b00ae1ae0ac1aa1a81a61a60a41a21a20a20a20a20a019e19e09e09e09e09c19c09068a38628036e96075c24e74644413c43633412c4263203010,0x2700e513289e05140ca28b1a503349ec693a4c2680e4d0289803930ca21b10443149601124042518a4901e8a011218823809460088e0511807228084601c8a021100422008430108603908c520e1e409407ec80f8cd1e81a3c01c76668e80a1c80e380286e038d98d1a98e340282d258758819995253146403cc40498008af0105a0106d8817195213145a054b0079580e2a01252c68a0c709c962732a4c65094c79200f230114001088ca9098f2002a3e03c7807084961d31e3803c68020d98f1a02a3203c600709496156202e63a58048ab151431d26024498a8880e100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x848200c01830020c0882c060b080081a02088482012068480612088301a0c0802c1a0b0082c2202018080202,0x80f0080f00730c70c0387c0f803007,0x4aca42535208884d242901250b410b⟩
def c45 : List (Nat × List Nat × Nat × Nat) := [cutFact d7,cutFact d12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r45At0 : treeBlock 0 64 (checkRoot d45 c45) = true := by decide +kernel
theorem r45 : treeBlock 0 64 (checkRoot d45 c45) = true := r45At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n45At0 : treeBlock 0 32 (checkNode d45 c45) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n45At32 : treeBlock 32 32 (checkNode d45 c45) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n45At64 : treeBlock 64 18 (checkNode d45 c45) = true := by decide +kernel
theorem n45 : treeBlock 0 82 (checkNode d45 c45) = true := (@treeBlock_merge 0 32 50 (checkNode d45 c45) n45At0 (@treeBlock_merge 32 32 18 (checkNode d45 c45) n45At32 n45At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b45 : Lower d45.mask d45.roots (resultWord d45) (d45.fuel+1) :=
  certificateLower d45 c45 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b12) b7) (by decide +kernel) r45 n45

def d46 : SearchCertificate := ⟨473536,[448, 14336, 67648, 135296, 270592, 458752],5,82,7,12,12,5,0x18d1f99a3f6347d260f40a1d9943500860628b00796310270284a0388404100081d01c2e6284b0f084a01064020668400d0800e103341e0503c07078140e01c1cc6834c7068140d32a1803c3004860088c010186542c0a8580f0b01c160242d8d0518e0a32a1265024c78480f090111265420c7840150801e100381cc78300f0631e0a05414078280e0431d060240d8a8118e8201204c540407008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xdc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0da1d62d41d02ce1cc1ca1c81c80c80c80c61c60c41c40c40c40c40be3bc1bc0bc0b63b60b60b60b60b03b00ae1ae0ac1aa1a81a61a60a41a21a20a20a20a20a019e19e09e09e09e09c19c09068a38628036e96075c24e74644413c43633412c4263203010,0x2700e513289e05140ca28b1a503349ec693a4c2680e4d0289803930ca21b10443149601124042518a4901e8a011218823809460088e0511807228084601c8a021100422008430108603908c520e1e409407ec80f8cd1e81a3c01c76668e80a1c80e380286e038d98d1a98e340282d258758819995253146403cc40498008af0105a0106d8817195213145a054b0079580e2a01252c68a0c709c962732a4c65094c79200f230114001088ca9098f2002a3e03c7807084961d31e3803c68020d98f1a02a3203c600709496156202e63a58048ab151431d26024498a8880e100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x3048200c040300c0c0882c100b0801c1a07088482012068481012088301a0c0802c1a0b0302c22070401c0c07,0x80f0080f00730c70c0387c0f803007,0x4aca42535208884d242901250b410b⟩
def c46 : List (Nat × List Nat × Nat × Nat) := [cutFact d8,cutFact d12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r46At0 : treeBlock 0 64 (checkRoot d46 c46) = true := by decide +kernel
theorem r46 : treeBlock 0 64 (checkRoot d46 c46) = true := r46At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n46At0 : treeBlock 0 32 (checkNode d46 c46) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n46At32 : treeBlock 32 32 (checkNode d46 c46) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n46At64 : treeBlock 64 18 (checkNode d46 c46) = true := by decide +kernel
theorem n46 : treeBlock 0 82 (checkNode d46 c46) = true := (@treeBlock_merge 0 32 50 (checkNode d46 c46) n46At0 (@treeBlock_merge 32 32 18 (checkNode d46 c46) n46At32 n46At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b46 : Lower d46.mask d46.roots (resultWord d46) (d46.fuel+1) :=
  certificateLower d46 c46 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b12) b8) (by decide +kernel) r46 n46

def d47 : SearchCertificate := ⟨688821,[21, 672, 32801, 131204, 524816, 688128],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x483c080f0981c08070001c26050881408050980812020983c220f0003c22070481c1205000142202020080002,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c47 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r47At0 : treeBlock 0 64 (checkRoot d47 c47) = true := by decide +kernel
theorem r47 : treeBlock 0 64 (checkRoot d47 c47) = true := r47At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n47At0 : treeBlock 0 19 (checkNode d47 c47) = true := by decide +kernel
theorem n47 : treeBlock 0 19 (checkNode d47 c47) = true := n47At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b47 : Lower d47.mask d47.roots (resultWord d47) (d47.fuel+1) :=
  certificateLower d47 c47 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r47 n47

def d48 : SearchCertificate := ⟨709653,[21, 21504, 33793, 135172, 540688, 688128],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x703c080f09830080c00030260a08828080a098081c020983c220f0003c220c070301c0a000282202020080002,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c48 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r48At0 : treeBlock 0 64 (checkRoot d48 c48) = true := by decide +kernel
theorem r48 : treeBlock 0 64 (checkRoot d48 c48) = true := r48At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n48At0 : treeBlock 0 19 (checkNode d48 c48) = true := by decide +kernel
theorem n48 : treeBlock 0 19 (checkNode d48 c48) = true := n48At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b48 : Lower d48.mask d48.roots (resultWord d48) (d48.fuel+1) :=
  certificateLower d48 c48 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r48 n48

def d49 : SearchCertificate := ⟨844825,[25, 25600, 33793, 270344, 540688, 819200],3,2,2,6,3,1,0x71b8,0x119,0x5c2e,18,0x70480812000481c0f0683c080f0183c260a02028060a098481a1201848260f0003c1c0a06828000a,0xfe3e00000e03807f1f01c1c0000,0x124356940a5888009981199b29⟩
def c49 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r49At0 : treeBlock 0 64 (checkRoot d49 c49) = true := by decide +kernel
theorem r49 : treeBlock 0 64 (checkRoot d49 c49) = true := r49At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n49At0 : treeBlock 0 2 (checkNode d49 c49) = true := by decide +kernel
theorem n49 : treeBlock 0 2 (checkNode d49 c49) = true := n49At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b49 : Lower d49.mask d49.roots (resultWord d49) (d49.fuel+1) :=
  certificateLower d49 c49 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r49 n49

def d50 : SearchCertificate := ⟨7340263,[7, 224, 1048609, 2097218, 4194436, 7340032],5,67,7,12,12,5,0x1268d64d1a49a330285e650b0c51380f2701e460108d880e8141b0282a6284b10081941002820038400a0780e0f3341c05038070731a0d3281a03834ca8600f0c01d1803830ca858150b01e160202d8d0500e0a32a1203c24ca841940802a1003c20c7038088602a0a63810ca41809030120463a04c7008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19819809619419409219209208c38a18818808428408408408408408028007e17e07e07e07e07c17a17a07a07817807046c26636035464c44824043843613032e12c1282261203010,0x84651040a2000e4293483269024d1f80e3f0287c638f8ca1e008376207a628f0079d8143b0287603ce8021cb103801270050dc041b814363146b880d0ca198143201c62050c0071799a2e0285a038b18d159942a01c29258a4ca9400f2701d4c0389002129952402a4603c880410b1a2001c272587cca8f00f1b0083a65470ca0d8151a01e32638424b0c008970082e05458c70a994940122602448c74898e100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x540c140085002070001c2c05008140c020b0540c15008542c14000502c070301c0c05000142c02008080002,0xe0f801906780e00661981e07801007,0x494404944736328808941430ba28b⟩
def c50 : List (Nat × List Nat × Nat × Nat) := [cutFact d13,cutFact d20,cutFact d16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r50At0 : treeBlock 0 64 (checkRoot d50 c50) = true := by decide +kernel
theorem r50 : treeBlock 0 64 (checkRoot d50 c50) = true := r50At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n50At0 : treeBlock 0 32 (checkNode d50 c50) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n50At32 : treeBlock 32 32 (checkNode d50 c50) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n50At64 : treeBlock 64 3 (checkNode d50 c50) = true := by decide +kernel
theorem n50 : treeBlock 0 67 (checkNode d50 c50) = true := (@treeBlock_merge 0 32 35 (checkNode d50 c50) n50At0 (@treeBlock_merge 32 32 3 (checkNode d50 c50) n50At32 n50At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b50 : Lower d50.mask d50.roots (resultWord d50) (d50.fuel+1) :=
  certificateLower d50 c50 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b16) b20) b13) (by decide +kernel) r50 n50

def d51 : SearchCertificate := ⟨7347207,[7, 7168, 1049601, 2099202, 4198404, 7340032],4,43,6,11,10,4,0x87c082ac6140389b1c380e1aca0c0385b28298e1204880224010218c8e078702438081d8e0cc705638231c0d8e84c68262810120808840202c500b28058e020e800720036001a800cc006400310017000b40036001700098003c0,0xe0380e0380e0380e0380e0380e0380d8b60d8360d8360d8360d8351d0731c8720c8311c06f1b86d1b06b1a86286dda1645815c50734c0d,0x9d8a5402270214810a18c4e0726639331c998e4a0724651181c899442c712c40cb14680f200760024f8117808380211c40eb19618a38079303ad812680432c718638bb1c598e1f881563aa31a4d8a24049102280083f141cca0d638603a2c1c940d8906a40331c190c0c4505c202d0c0d8405c1026000f,18,0x54021400830000c0b02c000b0b028020a0b05402150b05000140b030020b000282c02008080002,0xc0f00c0278cc410cc83f0e00007,0xaa902aa46144a504900003d55b⟩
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
theorem n51At32 : treeBlock 32 11 (checkNode d51 c51) = true := by decide +kernel
theorem n51 : treeBlock 0 43 (checkNode d51 c51) = true := (@treeBlock_merge 0 32 11 (checkNode d51 c51) n51At0 n51At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b51 : Lower d51.mask d51.roots (resultWord d51) (d51.fuel+1) :=
  certificateLower d51 c51 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r51 n51

def d52 : SearchCertificate := ⟨7569415,[7, 229376, 1081345, 2162690, 4325380, 7340032],5,82,7,12,12,5,0xca1fc9a3e9347a050f58a1c98eb200864038b9881400e253144465080070d310173142e65057100819a1032820060400a0800e1001c1f26838cd0700e0e6341a03834ca863148b32a160222c04058040b634146502807051950931412c5220ca841948832810628200444004083280e63a1807031948531d0a01014cd0218e0432a0603a0c0441b100232a0465008c78100e8201104c5204c7808088103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xdc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0d82d61d41d21d01cc2cc0ca1ca0c81c80c80c80c61c60c60c03c00c00be1bc1ba1ba0ba0ba0ba0b43b40b40b21b20b20b01ae1ac1ac0ac0ac0aa1a81a61a41a409e39e09c19c09c09c09c09068e18838427e37076a36245094e14834043c2344267203010,0x280144f01c9c021440928994509349f269380a2680e4d6289802115882618ecb0089402128072400e496208c62920022400e473148c63918ca2198e450108a0390cc722310433148402308ca20e20403347e650f80c1e8143c01c76038ea4d1c99a3801c6ec68d8071a9952b31e60054664b1a314b332a4c63cc80458808300085ec68b8ca1680e2262058654acc5120151392c54c527d8814995283294e65098c512808a40084665088c74f0152101c2125880ca4f98e9e0083a66870c70c3151b32a3403a640449496186202e65458ca0a98f1401d26022498a4898f100111e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x88540015088502014008502c0f0083c20020b0542015008542c1400050220f0803c000f0b0082202008080002,0xf8f800100fc0e003e1f0060700100f,0x4908a494c1b62240091b14644a293⟩
def c52 : List (Nat × List Nat × Nat × Nat) := [cutFact d15,cutFact d19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r52At0 : treeBlock 0 64 (checkRoot d52 c52) = true := by decide +kernel
theorem r52 : treeBlock 0 64 (checkRoot d52 c52) = true := r52At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n52At0 : treeBlock 0 32 (checkNode d52 c52) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n52At32 : treeBlock 32 32 (checkNode d52 c52) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n52At64 : treeBlock 64 18 (checkNode d52 c52) = true := by decide +kernel
theorem n52 : treeBlock 0 82 (checkNode d52 c52) = true := (@treeBlock_merge 0 32 50 (checkNode d52 c52) n52At0 (@treeBlock_merge 32 32 18 (checkNode d52 c52) n52At32 n52At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b52 : Lower d52.mask d52.roots (resultWord d52) (d52.fuel+1) :=
  certificateLower d52 c52 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b19) b15) (by decide +kernel) r52 n52

def d53 : SearchCertificate := ⟨13631917,[13, 416, 1048609, 4194436, 8388872, 13631488],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x5c10140185006070001c2c050181410020b05c10170185c2c14000502c070401c1005000142c02018080002,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c53 : List (Nat × List Nat × Nat × Nat) := [cutFact d13,cutFact d28,cutFact d22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r53At0 : treeBlock 0 64 (checkRoot d53 c53) = true := by decide +kernel
theorem r53 : treeBlock 0 64 (checkRoot d53 c53) = true := r53At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n53At0 : treeBlock 0 32 (checkNode d53 c53) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n53At32 : treeBlock 32 32 (checkNode d53 c53) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n53At64 : treeBlock 64 3 (checkNode d53 c53) = true := by decide +kernel
theorem n53 : treeBlock 0 67 (checkNode d53 c53) = true := (@treeBlock_merge 0 32 35 (checkNode d53 c53) n53At0 (@treeBlock_merge 32 32 3 (checkNode d53 c53) n53At32 n53At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b53 : Lower d53.mask d53.roots (resultWord d53) (d53.fuel+1) :=
  certificateLower d53 c53 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b22) b28) b13) (by decide +kernel) r53 n53

def d54 : SearchCertificate := ⟨13644813,[13, 13312, 1049601, 4198404, 8396808, 13631488],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x5c1a1401850060c000302c0a018281a020b05c1a170185c2c14000502c0c068301a0a000282c02018080002,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c54 : List (Nat × List Nat × Nat × Nat) := [cutFact d14,cutFact d29,cutFact d23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r54At0 : treeBlock 0 64 (checkRoot d54 c54) = true := by decide +kernel
theorem r54 : treeBlock 0 64 (checkRoot d54 c54) = true := r54At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n54At0 : treeBlock 0 32 (checkNode d54 c54) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n54At32 : treeBlock 32 32 (checkNode d54 c54) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n54At64 : treeBlock 64 3 (checkNode d54 c54) = true := by decide +kernel
theorem n54 : treeBlock 0 67 (checkNode d54 c54) = true := (@treeBlock_merge 0 32 35 (checkNode d54 c54) n54At0 (@treeBlock_merge 32 32 3 (checkNode d54 c54) n54At32 n54At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b54 : Lower d54.mask d54.roots (resultWord d54) (d54.fuel+1) :=
  certificateLower d54 c54 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b23) b29) b14) (by decide +kernel) r54 n54

def d55 : SearchCertificate := ⟨13645216,[416, 13312, 1049632, 4198528, 8397056, 13631488],4,43,6,11,10,4,0x10798c38c516010b0103c141a040c0205b1e280d140409020401d1c0d0e04870103b2819940ac50403c201d100e0804840222008100806c70203810100808020f000740039001c000d8006a00340017000b40058001b000b8003c0,0xe0380e0380e0380e0380e0380e0380dc761d8351d4350d0740d0322c8320c8320c4701bc6f0b86d1b06579063171db168528444e33440d,0x9c08540429631381ca18a4e0226021301098084a0a240211810471044c794629081a6c0924045c01100107c081d8813628f01d740d380498022d808699432ca0dc40c3145c0f2c0755038a0124c08a40211020831c3c0e1c040d020603c2c1d140e4907040361c1a8c0d0505c202d0c160406c102e000f,18,0x68501014040302c0a040281a070b0141a050b05c1a170405c2c140b0301a0c068282c070401c1005,0xc0f000380240db6c49380e01c07,0x12993b59b12990000085461a083⟩
def c55 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r55At0 : treeBlock 0 64 (checkRoot d55 c55) = true := by decide +kernel
theorem r55 : treeBlock 0 64 (checkRoot d55 c55) = true := r55At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n55At0 : treeBlock 0 32 (checkNode d55 c55) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n55At32 : treeBlock 32 11 (checkNode d55 c55) = true := by decide +kernel
theorem n55 : treeBlock 0 43 (checkNode d55 c55) = true := (@treeBlock_merge 0 32 11 (checkNode d55 c55) n55At0 n55At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b55 : Lower d55.mask d55.roots (resultWord d55) (d55.fuel+1) :=
  certificateLower d55 c55 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r55 n55

def d56 : SearchCertificate := ⟨14057888,[416, 425984, 1081376, 4325504, 8651008, 13631488],4,43,6,11,10,4,0x85c0c220710038781c3b1418040a65048102594100407650301914088a0205038231e0d8a06048302218100c0406c702c400b1e058e82c501024080d0404020e800720036001a800b8005a001d000d80064002e00150007800340,0xe0380e0380e0380e0371d8760d8360d8360d8360d8360d8360d0b40d0340d0331c8711c06f1b86d1b06b1a0e719865179dd15614135c0d,0x980e4c07286295008a008520628039381c980e380a25c50a828900846ca0d0511010859440041f6509620658f20c75a628f0197408b8021b0388e20698f26c759628c0125c08ac0415010a31c4f1024c79163a83143c091c034d010603a2c1c940d8906a402e1c168c074503620190c0b84054101e000d,18,0x885c2214040502c120b03c100f0b01422050b05c10170b050221204048220f0b01c22070401c1005,0xe0e02436000039bc911c1c00c0f,0x1aa209123dbb700000c11509123⟩
def c56 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r56At0 : treeBlock 0 64 (checkRoot d56 c56) = true := by decide +kernel
theorem r56 : treeBlock 0 64 (checkRoot d56 c56) = true := r56At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n56At0 : treeBlock 0 32 (checkNode d56 c56) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n56At32 : treeBlock 32 11 (checkNode d56 c56) = true := by decide +kernel
theorem n56 : treeBlock 0 43 (checkNode d56 c56) = true := (@treeBlock_merge 0 32 11 (checkNode d56 c56) n56At0 n56At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b56 : Lower d56.mask d56.roots (resultWord d56) (d56.fuel+1) :=
  certificateLower d56 c56 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r56 n56

def d57 : SearchCertificate := ⟨14070784,[13312, 425984, 1082368, 4329472, 8658944, 13631488],4,43,6,11,10,4,0x85c0c220710038781c3b1418040a65048102594100407650301914088a0205038231e0d8a06048302218100c0406c702c400b1e058e82c501024080d0404020e800720036001a800b8005a001d000d80064002e00150007800340,0xe0380e0380e0380e0371d8760d8360d8360d8360d8360d8360d0b40d0340d0331c8711c06f1b86d1b06b1a0e719865179dd15614135c0d,0x980e4c07286295008a008520628039381c980e380a25c50a828900846ca0d0511010859440041f6509620658f20c75a628f0197408b8021b0388e20698f26c759628c0125c08ac0415010a31c4f1024c79163a83143c091c034d010603a2c1c940d8906a402e1c168c074503620190c0b84054101e000d,18,0x885c2214068502c120b03c1a0f0b028220a0b05c1a170b050221206848220f0b030220c068301a0a,0xe0e02436000039bc911c1c00c0f,0x1aa209123dbb700000c11509123⟩
def c57 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r57At0 : treeBlock 0 64 (checkRoot d57 c57) = true := by decide +kernel
theorem r57 : treeBlock 0 64 (checkRoot d57 c57) = true := r57At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At0 : treeBlock 0 32 (checkNode d57 c57) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n57At32 : treeBlock 32 11 (checkNode d57 c57) = true := by decide +kernel
theorem n57 : treeBlock 0 43 (checkNode d57 c57) = true := (@treeBlock_merge 0 32 11 (checkNode d57 c57) n57At0 n57At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b57 : Lower d57.mask d57.roots (resultWord d57) (d57.fuel+1) :=
  certificateLower d57 c57 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r57 n57

def d58 : SearchCertificate := ⟨14694414,[14, 14336, 2099202, 4198404, 8396808, 14680064],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x85c1a1501854060c008302c0b0182c1a020b05c1a170185c2c15008542c0c068301a0b0082c2c02018080202,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c58 : List (Nat × List Nat × Nat × Nat) := [cutFact d17,cutFact d32,cutFact d23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r58At0 : treeBlock 0 64 (checkRoot d58 c58) = true := by decide +kernel
theorem r58 : treeBlock 0 64 (checkRoot d58 c58) = true := r58At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n58At0 : treeBlock 0 32 (checkNode d58 c58) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n58At32 : treeBlock 32 32 (checkNode d58 c58) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n58At64 : treeBlock 64 3 (checkNode d58 c58) = true := by decide +kernel
theorem n58 : treeBlock 0 67 (checkNode d58 c58) = true := (@treeBlock_merge 0 32 35 (checkNode d58 c58) n58At0 (@treeBlock_merge 32 32 3 (checkNode d58 c58) n58At32 n58At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b58 : Lower d58.mask d58.roots (resultWord d58) (d58.fuel+1) :=
  certificateLower d58 c58 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b23) b32) b17) (by decide +kernel) r58 n58

def d59 : SearchCertificate := ⟨14694848,[448, 14336, 2099264, 4198528, 8397056, 14680064],5,67,7,12,12,5,0xc68d58d1a31a330285cc50b0c7938042731e4862891880d0141801c2a6284e500819a1003420038400a0780e0f3341c05038070749a0d31c1a050358a860090c01118020318a858150b01c160242cc7050088902a10c681c07039950601e0c65414ca028150501e0a63810c7418090331d046380804810090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a23a019e19c19c09c09a19a09819619419409219209208c38a18818428408408408408408408408408408028007e17e07c17a17a07817807807046c26636035464c44a14434213e23642e42c1282223201010,0x84651040a2000e4263482c69018d1f8083f0287c638f98a1e808376207a63cf0021d8143b3287663ce8c51cb103801270050dc041b80e363146b280d0cd1981a3201c62050c0071799a2e0285a038b24d1598e2a02829258a58a94009270114c020900212b152402a4603888049098e1192c400227c020f8151e6343a038424b0e1951b01e3001068ca8c9941802a2e03c58c70a98e940122663a48c708809100121e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x305c1a1504054100c030302c0b0402c1a070b05c1a170405c2c15030542c0c068301a0b0302c2c070401c0c07,0xe0f8080e0019067661981e07801007,0x494473632049448808941430ba28b⟩
def c59 : List (Nat × List Nat × Nat × Nat) := [cutFact d18,cutFact d32,cutFact d24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r59At0 : treeBlock 0 64 (checkRoot d59 c59) = true := by decide +kernel
theorem r59 : treeBlock 0 64 (checkRoot d59 c59) = true := r59At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n59At0 : treeBlock 0 32 (checkNode d59 c59) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n59At32 : treeBlock 32 32 (checkNode d59 c59) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n59At64 : treeBlock 64 3 (checkNode d59 c59) = true := by decide +kernel
theorem n59 : treeBlock 0 67 (checkNode d59 c59) = true := (@treeBlock_merge 0 32 35 (checkNode d59 c59) n59At0 (@treeBlock_merge 32 32 3 (checkNode d59 c59) n59At32 n59At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b59 : Lower d59.mask d59.roots (resultWord d59) (d59.fuel+1) :=
  certificateLower d59 c59 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b24) b32) b18) (by decide +kernel) r59 n59

def d60 : SearchCertificate := ⟨15138830,[14, 458752, 2162690, 4325380, 8650760, 14680064],5,82,7,12,12,5,0x18d1f80e3f31c7cc68f4ca1c8083662064638bc02161942a31d4001080c50d18e1931c260384650081941031c2006840090800e100101f268398d070080e9341a638340a06b150c62a16c522d8a059948b01d160102cc70518f0901012c5220c784004086340e0381cca8318f066290a65414c782808850100a01014cd021940432a0663c0cc7018148301106c5408ca810088262a026540407408088103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xdc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0d82d61d41d02ce1cc1cc0cc0ca1c81c80c61c41c21c20c20bc3bc0bc0ba1ba0ba0b81b61b41b40b40b40b40b40b21b20b20b20ac3ac0ac0ac0ac0ac0a63a41a40a40a40a40a21a019e19c19068e18838237a46896616035845424e34073c22e7283204010,0x288144e01ca00513c0628b1a5001c9e639398d268084d3289803930042500e4b6209062928022518e490089063920ca23808426208e63b180221b10453148803b10c72198e4331c84021080720ca0403287e638f80d1e8123c01c76020ea4d1cb1a380106f268d8c71a8143462a48c40b0c5170151792c66c54c98a58b142162060652a4c51780eae0085a638b0c7940152b01029258a98a5498f280084ec689807129952431e3c054424b11b14a232a4263c80044f8081e0083a66870ca09c96166203665468c78c98e180292e022598a8a9951401126c5448ca8880e900111e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x885c20170085c2215018542c120084820020b05c06170b05420150085422120804806120b0082202018080202,0xf8f80e6c700100f18380060700100f,0x4a080841294a4c631a1d11642a493⟩
def c60 : List (Nat × List Nat × Nat × Nat) := [cutFact d25,cutFact d30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r60At0 : treeBlock 0 64 (checkRoot d60 c60) = true := by decide +kernel
theorem r60 : treeBlock 0 64 (checkRoot d60 c60) = true := r60At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n60At0 : treeBlock 0 32 (checkNode d60 c60) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n60At32 : treeBlock 32 32 (checkNode d60 c60) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n60At64 : treeBlock 64 18 (checkNode d60 c60) = true := by decide +kernel
theorem n60 : treeBlock 0 82 (checkNode d60 c60) = true := (@treeBlock_merge 0 32 50 (checkNode d60 c60) n60At0 (@treeBlock_merge 32 32 18 (checkNode d60 c60) n60At32 n60At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b60 : Lower d60.mask d60.roots (resultWord d60) (d60.fuel+1) :=
  certificateLower d60 c60 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b30) b25) (by decide +kernel) r60 n60

def d61 : SearchCertificate := ⟨15139264,[448, 458752, 2162752, 4325504, 8651008, 14680064],5,82,7,12,12,5,0x18d1f80e3f31c7cc68f4ca1c8083662064638bc02161942a31d4001080c50d18e1931c260384650081941031c2006840090800e100101f268398d070080e9341a638340a06b150c62a16c522d8a059948b01d160102cc70518f0901012c5220c784004086340e0381cca8318f066290a65414c782808850100a01014cd021940432a0663c0cc7018148301106c5408ca810088262a026540407408088103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xdc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0dc0d82d61d41d02ce1cc1cc0cc0ca1c81c80c61c41c21c20c20bc3bc0bc0ba1ba0ba0b81b61b41b40b40b40b40b40b21b20b20b20ac3ac0ac0ac0ac0ac0a63a41a40a40a40a40a21a019e19c19068e18838237a46896616035845424e34073c22e7283204010,0x288144e01ca00513c0628b1a5001c9e639398d268084d3289803930042500e4b6209062928022518e490089063920ca23808426208e63b180221b10453148803b10c72198e4331c84021080720ca0403287e638f80d1e8123c01c76020ea4d1cb1a380106f268d8c71a8143462a48c40b0c5170151792c66c54c98a58b142162060652a4c51780eae0085a638b0c7940152b01029258a98a5498f280084ec689807129952431e3c054424b11b14a232a4263c80044f8081e0083a66870ca09c96166203665468c78c98e180292e022598a8a9951401126c5448ca8880e900111e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x885c20170305c2215040542c120304820070b05c10170b05420150305422120804810120b01c22070401c0c07,0xf8f80e6c700100f18380060700100f,0x4a080841294a4c631a1d11642a493⟩
def c61 : List (Nat × List Nat × Nat × Nat) := [cutFact d26,cutFact d31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r61At0 : treeBlock 0 64 (checkRoot d61 c61) = true := by decide +kernel
theorem r61 : treeBlock 0 64 (checkRoot d61 c61) = true := r61At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n61At0 : treeBlock 0 32 (checkNode d61 c61) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n61At32 : treeBlock 32 32 (checkNode d61 c61) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n61At64 : treeBlock 64 18 (checkNode d61 c61) = true := by decide +kernel
theorem n61 : treeBlock 0 82 (checkNode d61 c61) = true := (@treeBlock_merge 0 32 50 (checkNode d61 c61) n61At0 (@treeBlock_merge 32 32 18 (checkNode d61 c61) n61At32 n61At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b61 : Lower d61.mask d61.roots (resultWord d61) (d61.fuel+1) :=
  certificateLower d61 c61 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b31) b26) (by decide +kernel) r61 n61

def d62 : SearchCertificate := ⟨15153152,[14336, 458752, 2164736, 4329472, 8658944, 14680064],5,67,7,12,12,5,0xc68cc0719808336285ac40ad8a15310200283662864ca0b98a1301e266504650081941031c2006840cd07c9a0e6341d26834c70680e0d62916c502c044598e0a01c1465224c504b148831410022218d03994863280c63a18c74299a043280803810ca8198e0301d06c4008ca8100f0201d04038098a4080f0103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780,0xa80a80a80a80a80a80a80a80a80a80a80a80a80a61a41a219c39c09c09c09a19a09819809429219209209209209209209209209209019009008e18e08c18a18628608418218208207c37a17817046e16a26436215a45625034844614033e1383304246202010,0x84051040a20014426348203900041f80e3f6287cc40f4045eb143c62076020ec0a1c9943931e74628e4ca1b8083662070628dc079b00e363286b280d0ca1998e3203462668c24d17b1a2e9345a638b0071298f2b62954c508cc794808a831c4e038798813194a531448c5275881198a2201142c6880ca4f9941e31d3a63a70cd0d9941a01c2cc5464ca8c18e1701d2325859880a9951401e2603a480708b149001e1e07e380f8681e8c03b16074280e4481b880360e06a180bc28170402d0603e0806c080b8000f,20,0x885c2017088541a150b048200c0b02c220b0b05c1a170b0542015088482012068482c0c088301a0c0802c1a0b,0xf0f00c8ce00401c33303080e00701f,0xaa1010425aba9844142e51ca10425⟩
def c62 : List (Nat × List Nat × Nat × Nat) := [cutFact d21,cutFact d32,cutFact d12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r62At0 : treeBlock 0 64 (checkRoot d62 c62) = true := by decide +kernel
theorem r62 : treeBlock 0 64 (checkRoot d62 c62) = true := r62At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n62At0 : treeBlock 0 32 (checkNode d62 c62) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n62At32 : treeBlock 32 32 (checkNode d62 c62) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n62At64 : treeBlock 64 3 (checkNode d62 c62) = true := by decide +kernel
theorem n62 : treeBlock 0 67 (checkNode d62 c62) = true := (@treeBlock_merge 0 32 35 (checkNode d62 c62) n62At0 (@treeBlock_merge 32 32 3 (checkNode d62 c62) n62At32 n62At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b62 : Lower d62.mask d62.roots (resultWord d62) (d62.fuel+1) :=
  certificateLower d62 c62 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b12) b32) b21) (by decide +kernel) r62 n62

def d63 : SearchCertificate := ⟨22020789,[21, 672, 1048609, 4194436, 16777744, 22020096],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x485008140c01c08070001c30050b01408050c00812020c0502c14000502c070481c1205000142c02020080002,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c63 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r63At0 : treeBlock 0 64 (checkRoot d63 c63) = true := by decide +kernel
theorem r63 : treeBlock 0 64 (checkRoot d63 c63) = true := r63At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n63At0 : treeBlock 0 19 (checkNode d63 c63) = true := by decide +kernel
theorem n63 : treeBlock 0 19 (checkNode d63 c63) = true := n63At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b63 : Lower d63.mask d63.roots (resultWord d63) (d63.fuel+1) :=
  certificateLower d63 c63 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r63 n63

def d64 : SearchCertificate := ⟨22041621,[21, 21504, 1049601, 4198404, 16793616, 22020096],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x705008140c030080c00030300a0b028080a0c0081c020c0502c14000502c0c070301c0a000282c02020080002,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c64 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r64At0 : treeBlock 0 64 (checkRoot d64 c64) = true := by decide +kernel
theorem r64 : treeBlock 0 64 (checkRoot d64 c64) = true := r64At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n64At0 : treeBlock 0 19 (checkNode d64 c64) = true := by decide +kernel
theorem n64 : treeBlock 0 19 (checkNode d64 c64) = true := n64At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b64 : Lower d64.mask d64.roots (resultWord d64) (d64.fuel+1) :=
  certificateLower d64 c64 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r64 n64

def d65 : SearchCertificate := ⟨23091222,[22, 22528, 2099202, 4198404, 16793616, 23068672],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x705408150c030080c00830300b0b02c080b0c0081c020c0542c15008542c0c070301c0b0082c2c02020080202,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c65 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r65At0 : treeBlock 0 64 (checkRoot d65 c65) = true := by decide +kernel
theorem r65 : treeBlock 0 64 (checkRoot d65 c65) = true := r65At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n65At0 : treeBlock 0 19 (checkNode d65 c65) = true := by decide +kernel
theorem n65 : treeBlock 0 19 (checkNode d65 c65) = true := n65At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b65 : Lower d65.mask d65.roots (resultWord d65) (d65.fuel+1) :=
  certificateLower d65 c65 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r65 n65

def d66 : SearchCertificate := ⟨23091904,[704, 22528, 2099264, 4198528, 16794112, 23068672],4,19,5,12,9,4,0x314340414038962843141e4d0c0386028198e080e800720036001a800bc005c002d000d8005c001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x900e498a22021001c7b14398a1b268c01c581428c7120748039381b180d4a05e402e18168806c202e000f,20,0x705412150c030120c03030300b0b02c120b0c01c1c070c0542c15030542c0c070301c0b0302c2c070481c0c07,0xc03800000038c67c73983f07800c07,0x26b44f5e320214408089804305908b⟩
def c66 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r66At0 : treeBlock 0 64 (checkRoot d66 c66) = true := by decide +kernel
theorem r66 : treeBlock 0 64 (checkRoot d66 c66) = true := r66At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n66At0 : treeBlock 0 19 (checkNode d66 c66) = true := by decide +kernel
theorem n66 : treeBlock 0 19 (checkNode d66 c66) = true := n66At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b66 : Lower d66.mask d66.roots (resultWord d66) (d66.fuel+1) :=
  certificateLower d66 c66 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r66 n66

def d67 : SearchCertificate := ⟨28141568,[26624, 851968, 2164736, 8658944, 17317888, 27262976],4,19,5,10,9,4,0x8341c56509ca100e1f1c30506ca0614083a007200d801a802f005c00b400d8017001e0,0xa05028140a04c643209044602f170b0980c058a85400a,0x9039204220e43287e50e071b8e30285e50a0a121d2039386c60d4a17902e185a206c20b800f,20,0x985c20170705c2615070541a150c0481c120c02c260b0c05c1a170c054201509848201206848200b0702c1a0b,0xfc3c000000e33381ccc70303800c07,0x2a80bbea20410940054d04742d10b⟩
def c67 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r67At0 : treeBlock 0 64 (checkRoot d67 c67) = true := by decide +kernel
theorem r67 : treeBlock 0 64 (checkRoot d67 c67) = true := r67At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n67At0 : treeBlock 0 19 (checkNode d67 c67) = true := by decide +kernel
theorem n67 : treeBlock 0 19 (checkNode d67 c67) = true := n67At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b67 : Lower d67.mask d67.roots (resultWord d67) (d67.fuel+1) :=
  certificateLower d67 c67 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r67 n67

def d68 : SearchCertificate := ⟨30278528,[896, 917504, 4325504, 8651008, 17302016, 29360128],3,4,3,5,5,2,0xe2c8a868,0x1083583,0x7c59350d,18,0x985c22170485c30120b04812120c01c26070c05c2c170405c26120884810120b01c22070481c1007,0xe0e000000fcfc00c0f1c1c00c0f,0x1ac22de4200245212cc11909093⟩
def c68 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r68At0 : treeBlock 0 64 (checkRoot d68 c68) = true := by decide +kernel
theorem r68 : treeBlock 0 64 (checkRoot d68 c68) = true := r68At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n68At0 : treeBlock 0 4 (checkNode d68 c68) = true := by decide +kernel
theorem n68 : treeBlock 0 4 (checkNode d68 c68) = true := n68At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b68 : Lower d68.mask d68.roots (resultWord d68) (d68.fuel+1) :=
  certificateLower d68 c68 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r68 n68

def d69 : SearchCertificate := ⟨30306304,[28672, 917504, 4329472, 8658944, 17317888, 29360128],3,4,3,5,5,2,0xe2c8a868,0x1083583,0x7c59350d,18,0x985c22170705c30120b0481c120c030260c0c05c2c170685c2612088481a120b030220c070301a0c,0xe0e000000fcfc00c0f1c1c00c0f,0x1ac22de4200245212cc11909093⟩
def c69 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r69At0 : treeBlock 0 64 (checkRoot d69 c69) = true := by decide +kernel
theorem r69 : treeBlock 0 64 (checkRoot d69 c69) = true := r69At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n69At0 : treeBlock 0 4 (checkNode d69 c69) = true := by decide +kernel
theorem n69 : treeBlock 0 4 (checkNode d69 c69) = true := n69At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b69 : Lower d69.mask d69.roots (resultWord d69) (d69.fuel+1) :=
  certificateLower d69 c69 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r69 n69

def d70 : SearchCertificate := ⟨5412005,[5, 160, 5120, 163840, 1082401, 4329604, 5242880],4,11,4,11,7,3,0xc715942328363858a05940b1c10d2016401380170,0xd1a3468c3668c982e5184,0x531ca6394c7259443287638d8a1594231c30d241644138017,21,0x22140b03c000c0b028220a0001c2c05088142c1400050220f0003c2c0c08830000a0b01c2207000142c02088080002,0x4060009036fb7e48403001c07001c07000007,0x2944936eb6c48a49892490000000000048a49⟩
def c70 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r70At0 : treeBlock 0 128 (checkRoot d70 c70) = true := by decide +kernel
theorem r70 : treeBlock 0 128 (checkRoot d70 c70) = true := r70At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n70At0 : treeBlock 0 11 (checkNode d70 c70) = true := by decide +kernel
theorem n70 : treeBlock 0 11 (checkNode d70 c70) = true := n70At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b70 : Lower d70.mask d70.roots (resultWord d70) (d70.fuel+1) :=
  certificateLower d70 c70 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r70 n70

def d71 : SearchCertificate := ⟨6494406,[6, 192, 6144, 196608, 2164802, 4329604, 6291456],4,4,3,10,5,2,0x7163846c02e0,0x1083522,0x60e2c708d805c,25,0x2215080300c0c008302c0b0882c20070081c2002030082c15080540c15008542c0c08830200b0302c020b0b01c22070301c2c02088080202,0x401e001cf0c7f1879c00000003e01f000c0070018007,0x411092308c6ce7b9c9c691890000000812110220841⟩
def c71 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r71At0 : treeBlock 0 128 (checkRoot d71 c71) = true := by decide +kernel
theorem r71 : treeBlock 0 128 (checkRoot d71 c71) = true := r71At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n71At0 : treeBlock 0 4 (checkNode d71 c71) = true := by decide +kernel
theorem n71 : treeBlock 0 4 (checkNode d71 c71) = true := n71At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b71 : Lower d71.mask d71.roots (resultWord d71) (d71.fuel+1) :=
  certificateLower d71 c71 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r71 n71

def d72 : SearchCertificate := ⟨12988812,[12, 384, 12288, 393216, 4329604, 8659208, 12582912],4,0,1,1,1,1,0x0,0x0,0x0,25,0x22170b048100c018301a070181c1a02040082c170685c10170185c2212068481012018482c0c088301a0c0b01c22070401c2c02088080602,0x407800303fc007e01ff400f001800700300070060007,0x2040490fddc938111b68008490522100848810282201⟩
def c72 : List (Nat × List Nat × Nat × Nat) := [cutFact d36]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r72At0 : treeBlock 0 128 (checkRoot d72 c72) = true := by decide +kernel
theorem r72 : treeBlock 0 128 (checkRoot d72 c72) = true := r72At0
theorem n72 : treeBlock 0 0 (checkNode d72 c72) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b72 : Lower d72.mask d72.roots (resultWord d72) (d72.fuel+1) :=
  certificateLower d72 c72 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b36) (by decide +kernel) r72 n72

def d73 : SearchCertificate := ⟨372075,[11, 352, 11264, 33825, 67650, 270600, 360448],5,36,6,12,10,4,0x6348004183284e500d334340d0d028340a0b01c2c0a0a02824c70802820ca070281c0a06634140a05634100a0362808cd01034041f80076001d40073001b8006d001ac005e00174005b000dc002f0007c0,0x2709c27098651942509425094250906318c2308c221846108421084210751d06c9a1645725494148911404f13480d,0x233288d8d2201c88042101c84ca209407ccd1e034740a1c0286c071a028640a1831c5c0a16328540a140284d8d12028458d100283d8a0e334340d0c07e2c1d8a075241cc806e1c1b4606b14178405d0c16c2037040bc001f,35,0xc120084800120683c100f0303c060f0083c100b0182c000b08028100a03028060a00828200506814060500814201206848101201848200f0003c200b0682c0c0b0082c1a0a000281005030140005,0x1fe001f80380003c000070001e01f1ff0c3e01fe007e00003c003800000000,0x21114006b299c4a628acc5622020004122000882423230082331b198a29⟩
def c73 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r73At0 : treeBlock 0 128 (checkRoot d73 c73) = true := by decide +kernel
theorem r73 : treeBlock 0 128 (checkRoot d73 c73) = true := r73At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n73At0 : treeBlock 0 32 (checkNode d73 c73) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n73At32 : treeBlock 32 4 (checkNode d73 c73) = true := by decide +kernel
theorem n73 : treeBlock 0 36 (checkNode d73 c73) = true := (@treeBlock_merge 0 32 4 (checkNode d73 c73) n73At0 n73At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b73 : Lower d73.mask d73.roots (resultWord d73) (d73.fuel+1) :=
  certificateLower d73 c73 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r73 n73

def d74 : SearchCertificate := ⟨492015,[15, 480, 32801, 65602, 131204, 262408, 491520],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080107700076000750003700,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d06012050110400803077020760107500037,35,0xc120084800120403c0c0f0183c020f0801c06070081c000708814200501814020508008100203008221208048101201848220f0803c000f0881c10070301c1005030140005088080602008080002,0x1fc007f0038000f00000f0e038f0000000003c3c071c007f801f80000e000f,0x23266820521230a2000811208cb4b51144404001046600320f0337302417⟩
def c74 : List (Nat × List Nat × Nat × Nat) := [cutFact d40,cutFact d42,cutFact d3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r74At0 : treeBlock 0 128 (checkRoot d74 c74) = true := by decide +kernel
theorem r74 : treeBlock 0 128 (checkRoot d74 c74) = true := r74At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n74At0 : treeBlock 0 32 (checkNode d74 c74) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n74At32 : treeBlock 32 32 (checkNode d74 c74) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n74At64 : treeBlock 64 32 (checkNode d74 c74) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n74At96 : treeBlock 96 32 (checkNode d74 c74) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n74At128 : treeBlock 128 5 (checkNode d74 c74) = true := by decide +kernel
theorem n74 : treeBlock 0 133 (checkNode d74 c74) = true := (@treeBlock_merge 0 64 69 (checkNode d74 c74) (@treeBlock_merge 0 32 32 (checkNode d74 c74) n74At0 n74At32) (@treeBlock_merge 64 32 37 (checkNode d74 c74) n74At64 (@treeBlock_merge 96 32 5 (checkNode d74 c74) n74At96 n74At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b74 : Lower d74.mask d74.roots (resultWord d74) (d74.fuel+1) :=
  certificateLower d74 c74 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b3) b42) b40) (by decide +kernel) r74 n74

def d75 : SearchCertificate := ⟨506895,[15, 15360, 33793, 67586, 135172, 270344, 491520],6,0,1,1,1,1,0x0,0x0,0x0,36,0x84800120683c060f0083c200c01830020c00030220b0182c000b08828200a01828020a080081a020884820120684806120883c200f0003c220c06830200b0682c020b06828000a088080602008080002,0xf8003f800c0003c0000780c060f0070001c0380f0383007ff007f00000c000f,0x44cb350832224c2a40048224088d05911424090008112000482a0dbb304857⟩
def c75 : List (Nat × List Nat × Nat × Nat) := [cutFact d43,cutFact d45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r75At0 : treeBlock 0 128 (checkRoot d75 c75) = true := by decide +kernel
theorem r75 : treeBlock 0 128 (checkRoot d75 c75) = true := r75At0
theorem n75 : treeBlock 0 0 (checkNode d75 c75) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b75 : Lower d75.mask d75.roots (resultWord d75) (d75.fuel+1) :=
  certificateLower d75 c75 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b45) b43) (by decide +kernel) r75 n75

def d76 : SearchCertificate := ⟨507360,[480, 15360, 33824, 67648, 135296, 270592, 491520],6,116,7,12,13,5,0x328d4021300424008476287b268f24d1dc9a3a31c6e038de4c1b18e3232860668bcca178142e01058c54a9881518f2a31454052a8079500eaa01254010a807148142801c5063894071298e213283e650780c0e00e1b62a30c4060c78c18a1801e3003a60020c18e170342e0505c070bb14116341ec6838ca0599a080280e0501b100249e0432808638100a0249b0392c06c640d8a81b14836200666a0cca819948331e0663a0cc5018150301e0603a0c07018088300e0726c0a4b013190262a04c52098801195023290463c08c74118a020360405408078100e8201c0401c08020161c019360326a064b00b1b0163502c54058a40b10013290263a04c5008148101e020240404408040107b000f4001e4001d80,0x14a0a5052829414a0a5052829414a0a505206901480a405202901480a405202901480a405202901480a405202901480a4052028c3460a305182883440a205086841401a0050027853a19c0ce027013809c04e027013809c04c8e6032e1960ca86503261911470e3431a08b1448a1c50a2831408a002fe17e0ba29cc2e22700b785b44d626a0b5019c6ca2640b109842c015e12f01780ac85222901480a21500a8013c29a24c0a5852c0922480a4011c28c1450a2051007e529b0ad0122004,0x73328e4039c8043900872010e2051c0073880870010dc651b4c7360146f628dd269b64d3649a6201cc2039acc73500e69930d0639800a3398e6631cbc039a0c72e8086531cb80399cca3180866334ca651900a2d00860328c602164041fc966262ac2c4180c7af98a5e029ba03d70076d8095a008b2039600a2b80e4f01c9c03958c72a80e5431c9a0514cc72a18e5001c9602148c72500e53328a4651200324808510309a65140071f4964f62a9cc4134c7a618a4b01e9403b24022418e470348c0511407223144362888c51098a2000e4363484c6904c71f808413287c02100cd1f8143e0287b880f24f1d9943a31c720501b0e1c49b3792c6cc64d58a9a314b36206466ac4ca98194af31e5c63ab4c50a81b0403558054ac079500ea901c500229c038d80405c384d26c964b123192362a44c528588101951f3293c63c74c74e18a1b0361206a680a8c80f1801d2e03858038a80414c382726c4a4d48c96106361ec6a398a86b148c6201665228c74498a080290e03c18048280884008060f6081e8083c8003b,35,0xc120683c100f0303c200c040300c0c0882c100b08828200a040280c0a0801c1a07088142005068142212080481a1204048220f0803c220c06830200b0682c0c0b0682822070401c0c07040140c05,0x1e0007e0020000f00007030061c018000380e0f38608c3fe003f00003e001f,0x12cb674419249315500a0914109a2c9128a000000001000921505b4c0204f⟩
def c76 : List (Nat × List Nat × Nat × Nat) := [cutFact d46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r76At0 : treeBlock 0 128 (checkRoot d76 c76) = true := by decide +kernel
theorem r76 : treeBlock 0 128 (checkRoot d76 c76) = true := r76At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n76At0 : treeBlock 0 32 (checkNode d76 c76) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n76At32 : treeBlock 32 32 (checkNode d76 c76) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n76At64 : treeBlock 64 32 (checkNode d76 c76) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n76At96 : treeBlock 96 20 (checkNode d76 c76) = true := by decide +kernel
theorem n76 : treeBlock 0 116 (checkNode d76 c76) = true := (@treeBlock_merge 0 32 84 (checkNode d76 c76) n76At0 (@treeBlock_merge 32 32 52 (checkNode d76 c76) n76At32 (@treeBlock_merge 64 32 20 (checkNode d76 c76) n76At64 n76At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b76 : Lower d76.mask d76.roots (resultWord d76) (d76.fuel+1) :=
  certificateLower d76 c76 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b46) (by decide +kernel) r76 n76

def d77 : SearchCertificate := ⟨777239,[23, 23552, 33793, 67586, 135172, 540688, 753664],5,36,6,12,10,4,0x6287a4d1501040070d028324d0b01c2e4d0a0282a4d09634264d08c401e50070281c0707634180d0401c10c7030340cc702028041e80079001d80075001b8006d0017c005e00174003b000dc002f0007c0,0x2709c2709c27098651942509425094241902408c6308c2308861184210805f1749b264981511314c1123c8e13440d,0x2301c8d8a2201c8a4d2102884042001c7c0a1e93474071c9346c0a1a934658d189345f1016940540a1401c4d8d1203444071031c3c0d0e31c340a0c07a2c1e4a076241d4806e1c1b4605f14178405d0c0ec2037040bc001f,35,0x1c0f0203c020f09830200c02030020c00030260b0882c080b0002c260a08828200a02028020a09808200207008260f0883c200f0003c220c07030200b0702c020b07028000a088080802008080002,0x1c0001e000000000000f803860f00f000381c01f1e0c07ffe03f800003800f,0x319cdd42352a561520022024082a02a2284022002046000041503398c0857⟩
def c77 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r77At0 : treeBlock 0 128 (checkRoot d77 c77) = true := by decide +kernel
theorem r77 : treeBlock 0 128 (checkRoot d77 c77) = true := r77At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n77At0 : treeBlock 0 32 (checkNode d77 c77) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n77At32 : treeBlock 32 4 (checkNode d77 c77) = true := by decide +kernel
theorem n77 : treeBlock 0 36 (checkNode d77 c77) = true := (@treeBlock_merge 0 32 4 (checkNode d77 c77) n77At0 n77At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b77 : Lower d77.mask d77.roots (resultWord d77) (d77.fuel+1) :=
  certificateLower d77 c77 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r77 n77

def d78 : SearchCertificate := ⟨951229,[29, 928, 32801, 131204, 262408, 524816, 950272],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d0601205011040080305f0205e0105d0001f,35,0x12120204800120483c100f0203c060f0981c08070181c000709814220502014060509808120204008261208848101201848260f0883c000f0881c12070401c1205040140005088080802018080002,0x1fc007f0000000000070001e00001e1c071e3c3c071c007f801f80000e000f,0x23266823565688a20521260a2000811410404001046600320f0337302417⟩
def c78 : List (Nat × List Nat × Nat × Nat) := [cutFact d47,cutFact d42,cutFact d3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r78At0 : treeBlock 0 128 (checkRoot d78 c78) = true := by decide +kernel
theorem r78 : treeBlock 0 128 (checkRoot d78 c78) = true := r78At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At0 : treeBlock 0 32 (checkNode d78 c78) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At32 : treeBlock 32 32 (checkNode d78 c78) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At64 : treeBlock 64 32 (checkNode d78 c78) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At96 : treeBlock 96 32 (checkNode d78 c78) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n78At128 : treeBlock 128 5 (checkNode d78 c78) = true := by decide +kernel
theorem n78 : treeBlock 0 133 (checkNode d78 c78) = true := (@treeBlock_merge 0 64 69 (checkNode d78 c78) (@treeBlock_merge 0 32 32 (checkNode d78 c78) n78At0 n78At32) (@treeBlock_merge 64 32 37 (checkNode d78 c78) n78At64 (@treeBlock_merge 96 32 5 (checkNode d78 c78) n78At96 n78At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b78 : Lower d78.mask d78.roots (resultWord d78) (d78.fuel+1) :=
  certificateLower d78 c78 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b3) b42) b47) (by decide +kernel) r78 n78

def d79 : SearchCertificate := ⟨979997,[29, 29696, 33793, 135172, 270344, 540688, 950272],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d0601205011040080305f0205e0105d0001f,35,0x1c120204800120703c1a0f0203c060f09830080c01830000c09828220a02028060a098081c02068082612088481a1201848260f0883c000f088301c0c068301c0a06828000a088080802018080002,0x1fc007f0000000000070001e00001e1c071e3c3c071c007f801f80000e000f,0x23266823565688a20521260a2000811410404001046600320f0337302417⟩
def c79 : List (Nat × List Nat × Nat × Nat) := [cutFact d48,cutFact d43,cutFact d4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r79At0 : treeBlock 0 128 (checkRoot d79 c79) = true := by decide +kernel
theorem r79 : treeBlock 0 128 (checkRoot d79 c79) = true := r79At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At0 : treeBlock 0 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At32 : treeBlock 32 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At64 : treeBlock 64 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At96 : treeBlock 96 32 (checkNode d79 c79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n79At128 : treeBlock 128 5 (checkNode d79 c79) = true := by decide +kernel
theorem n79 : treeBlock 0 133 (checkNode d79 c79) = true := (@treeBlock_merge 0 64 69 (checkNode d79 c79) (@treeBlock_merge 0 32 32 (checkNode d79 c79) n79At0 n79At32) (@treeBlock_merge 64 32 37 (checkNode d79 c79) n79At64 (@treeBlock_merge 96 32 5 (checkNode d79 c79) n79At96 n79At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b79 : Lower d79.mask d79.roots (resultWord d79) (d79.fuel+1) :=
  certificateLower d79 c79 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b4) b43) b48) (by decide +kernel) r79 n79

def d80 : SearchCertificate := ⟨7347431,[7, 224, 7168, 1049633, 2099266, 4198532, 7340032],6,97,7,12,13,5,0x18c580109cc4934c725b10473198e6291c0a23014403287c650e8071c0142f634492608d8d1119a226284125874cc0e19a1b92c34c4a69880d1951a3293465068078d0141901c3326060ca0c19a1701c2ec6858ca0b31a153182a06854070a9941401c28c504a4b08195103281c66834c7068140c334160382d8d04496066290c65218c503014050100b8781250023200433408638100d0261c0393106c6c0d8d41b1a03336066540cca0181b03035060540c074180883008078700a4c4131b0263404c5408cd8119502036040540b0e00c9a8162a0266c04c70081b0107b000e6001ac002d80,0x26013009804c026013009804c026012e19704b825c12e09704b825c12c1950ca06485240910c8064012008a3448624112089044061c30c18414186083040810c005fc2fc17e03f01f80fc07d0be81f40f817b0bd81ec0f607b03d81ec0f607a0bc09dc2ec1750b989c82e026f0b705990c82611aab14c49e44d1250d18888244021850827c43d09d88e066e13511a04c846213009594a44466138052410c004,0xc063174c72e1945f010bcc4960042e98e5a328b8c416cc66d18a5701db202554022c81457328b0021600a2b98e56010ae651580a2b19456328aa02154072a00854010a805148c72999451028a00514d8d2949851634a06692ccd27b144a334906391cca274962d6209863d18c71f014c001e78022e002269984402894c6130cd1f80e4b92c94c4b258824195473298c650c4c521815410298a03cf4045b80444028860390a4c1f31a413287402100cd1f80e3e6347a650e4041e31a3b31874068e4071c1943701c6cc50ccca1ac963432a6463cbc079898e3332860050c8cd1898e2e01c60050bccd1700e2c3285ac50acc716b1a2802859258ad8a55194a93144e054a00a1380826c3c4b28091901199a2231c42068830e0fc988792c3cc6c758d4e31a0e6203666c68ca8c994180362e06a580a8a80e94011260104b0e08c98906361ec68398a8699b0c32a1606c280a84e1c089350ec5418cd8298e04036060f6081cc08358005b,32,0x540c14008500c0c00830000c0b02c000b0b0280c0a0082802070001c2c05008140c020b0540c15008542c14000502c0c0302c020b000282c070301c0c05000142c02008080002,0xe000f8001c1904678300e30060e618981fe00780001e007800010007,0x28494440284944478736332850808890000000050414230ad3a298b⟩
def c80 : List (Nat × List Nat × Nat × Nat) := [cutFact d51,cutFact d50,cutFact d18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r80At0 : treeBlock 0 128 (checkRoot d80 c80) = true := by decide +kernel
theorem r80 : treeBlock 0 128 (checkRoot d80 c80) = true := r80At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n80At0 : treeBlock 0 32 (checkNode d80 c80) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n80At32 : treeBlock 32 32 (checkNode d80 c80) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n80At64 : treeBlock 64 32 (checkNode d80 c80) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n80At96 : treeBlock 96 1 (checkNode d80 c80) = true := by decide +kernel
theorem n80 : treeBlock 0 97 (checkNode d80 c80) = true := (@treeBlock_merge 0 32 65 (checkNode d80 c80) n80At0 (@treeBlock_merge 32 32 33 (checkNode d80 c80) n80At32 (@treeBlock_merge 64 32 1 (checkNode d80 c80) n80At64 n80At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b80 : Lower d80.mask d80.roots (resultWord d80) (d80.fuel+1) :=
  certificateLower d80 c80 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b18) b50) b51) (by decide +kernel) r80 n80

def d81 : SearchCertificate := ⟨7569639,[7, 224, 229376, 1081377, 2162754, 4325508, 7340032],6,0,1,1,1,1,0x0,0x0,0x0,36,0x885400150885020140305002140b03c0c0f0083c20070081c00070b0142205080140205080080c020b05420150305402150b05000140883c200f0003c2c070881c0c070301400050b0082202008080002,0xfc003f0000070c01cfc0003c0003f8f03e30038000e00007f001f00000c000f,0x20822108a20c2298c1de3dc462401001211b04690c8409004806044b105213⟩
def c81 : List (Nat × List Nat × Nat × Nat) := [cutFact d50,cutFact d52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r81At0 : treeBlock 0 128 (checkRoot d81 c81) = true := by decide +kernel
theorem r81 : treeBlock 0 128 (checkRoot d81 c81) = true := r81At0
theorem n81 : treeBlock 0 0 (checkNode d81 c81) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b81 : Lower d81.mask d81.roots (resultWord d81) (d81.fuel+1) :=
  certificateLower d81 c81 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b52) b50) (by decide +kernel) r81 n81

def d82 : SearchCertificate := ⟨7576583,[7, 7168, 229376, 1082369, 2164738, 4329476, 7340032],6,116,7,12,13,5,0x328ce65198ca2e9944d3347cc68e8cd1d0083a62870650e24b1ab1a3233464650c804191943102860668b98d16b1a2c03458c68ac0d1580e2b32854c50a0ca144962532a4a6488cca1131a20334406687ccd0f0081e3343a650740a0e4981b33434c68658d0c01a186342e0685cca0b31a11634206682c0a0481a070280e0681b0f024a00464008638100d0261c0393106c6c0d8d41b1a033360666a0cc64198a030360606a0c0a8180e83012060220c0201e1c0293104c6c098d4131a0262a04c4008cd8119a823290463c08c64118a020360406a080a8100e820120402208020161c0193503258058d40b150162902c4004cd8099a813290263c04c50081b01035020240404408040107d000ea001b4002e80,0x14a0a5052829414a0a5052829414a0a5052828c5460a20d086841420a1050068014009f0cf067433a09d04e827413a09d04e827413a09d04e827413a09d04e827033809c04e027013809c04e027013809c04e027013809c04d86683321980ca8e54126293049822d114188142120c30418013f85f44f62781bb85dc0ea2740b985a54d20680b309904c42610af89744b81591ac055c2aa25312905480a2151027893829a14d026052c2941490a4812028e145122051007e52ba0ad8122004,0x7331ce4021ccca3919471010e2051c4ca3899470328de669b80a368146c028dcc69b4cd360086b628d4651a64b2231064314c20538807b00095e011b60118c0a3418c5f010d0c699ccd3319465010c86518c0a30b1a5d010c4669858d2e00860634be069798d2e81a5c01cb6651698a2c99455328a4639624b21b105732aa863b38c525014cb01e920251c046280456324aa651340a2999448010a8c694ccd2919a51334a00213ccd271944d02899261298d230084b33494c69258d2401a476348c06914ca223144362884639118d21b1a4102880020fc042119a410287c021000d1f8143e0347b878f2501db203a31c72068e30e1bc989092c6cc6cd58d5a31a2262a1cc528d881999b3233562632c0c51781b2e0355a054b007558092a01152010a30e13c988f92c4cc6c958d5231a2362a24c5289881099b203353e65278c78e98c9c3143606c680d4c8151801d2e02458044a80414c382726a4a4b08b1a9062a1ec5239880699b0c3351665228c78498a080360e06a18048280884008060fa081d408368005d,35,0x22150005422140805002140b03c020f08030020c000302c0b0882c000b0b028220a08028020a080082c150805402150b05000140883c200f0003c2c0c08830200b0082c000a0b0082202008080002,0x1f0007c000070100c7e01c1c0603e0787c200c000380007fe00f800002000f,0x8484842290d894c60dc0ec4624048024236226a331000000000256445233⟩
def c82 : List (Nat × List Nat × Nat × Nat) := [cutFact d52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r82At0 : treeBlock 0 128 (checkRoot d82 c82) = true := by decide +kernel
theorem r82 : treeBlock 0 128 (checkRoot d82 c82) = true := r82At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n82At0 : treeBlock 0 32 (checkNode d82 c82) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n82At32 : treeBlock 32 32 (checkNode d82 c82) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n82At64 : treeBlock 64 32 (checkNode d82 c82) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n82At96 : treeBlock 96 20 (checkNode d82 c82) = true := by decide +kernel
theorem n82 : treeBlock 0 116 (checkNode d82 c82) = true := (@treeBlock_merge 0 32 84 (checkNode d82 c82) n82At0 (@treeBlock_merge 32 32 52 (checkNode d82 c82) n82At32 (@treeBlock_merge 64 32 20 (checkNode d82 c82) n82At64 n82At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b82 : Lower d82.mask d82.roots (resultWord d82) (d82.fuel+1) :=
  certificateLower d82 c82 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b52) (by decide +kernel) r82 n82

def d83 : SearchCertificate := ⟨14057901,[13, 416, 425984, 1081377, 4325508, 8651016, 13631488],6,10,4,10,7,3,0xa971c4c70b2b1c5041210ec03300ac01b0,0x162c58a3424c180e5184,0x241090aa31c7c71b2b5c5101230ec83310ac01b,35,0x22170005c22140405006140b04800120b03c100f0183c06070001c2c05088140605040082c170405c06170b050001408848101201848220f0003c2c070881c10070401400050b0082202018080002,0x1f001f000318039c000018801cf39ce18c600f800f80000f800f800008000f,0xa1120420638d8c3152864a58c42100842340080921042050830253914a13⟩
def c83 : List (Nat × List Nat × Nat × Nat) := [cutFact d36,cutFact d56,cutFact d33,cutFact d42,cutFact d15,cutFact d53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r83At0 : treeBlock 0 128 (checkRoot d83 c83) = true := by decide +kernel
theorem r83 : treeBlock 0 128 (checkRoot d83 c83) = true := r83At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n83At0 : treeBlock 0 10 (checkNode d83 c83) = true := by decide +kernel
theorem n83 : treeBlock 0 10 (checkNode d83 c83) = true := n83At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b83 : Lower d83.mask d83.roots (resultWord d83) (d83.fuel+1) :=
  certificateLower d83 c83 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b53) b15) b42) b33) b56) b36) (by decide +kernel) r83 n83

def d84 : SearchCertificate := ⟨14070797,[13, 13312, 425984, 1082369, 4329476, 8658952, 13631488],6,10,4,10,7,3,0xa971c4c70b2b1c5041210ec03300ac01b0,0x162c58a3424c180e5184,0x241090aa31c7c71b2b5c5101230ec83310ac01b,35,0x22170005c22140685006140b04800120b03c1a0f0183c060c000302c0a08828060a068082c170685c06170b0500014088481a1201848220f0003c2c0c088301a0c06828000a0b0082202018080002,0x1f001f000318039c000018801cf39ce18c600f800f80000f800f800008000f,0xa1120420638d8c3152864a58c42100842340080921042050830253914a13⟩
def c84 : List (Nat × List Nat × Nat × Nat) := [cutFact d37,cutFact d57,cutFact d34,cutFact d43,cutFact d15,cutFact d54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r84At0 : treeBlock 0 128 (checkRoot d84 c84) = true := by decide +kernel
theorem r84 : treeBlock 0 128 (checkRoot d84 c84) = true := r84At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n84At0 : treeBlock 0 10 (checkNode d84 c84) = true := by decide +kernel
theorem n84 : treeBlock 0 10 (checkNode d84 c84) = true := n84At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b84 : Lower d84.mask d84.roots (resultWord d84) (d84.fuel+1) :=
  certificateLower d84 c84 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b54) b15) b43) b34) b57) b37) (by decide +kernel) r84 n84

def d85 : SearchCertificate := ⟨14071200,[416, 13312, 425984, 1082400, 4329600, 8659200, 13631488],5,42,6,12,9,3,0x286c0a1931c59881431e5006940284d8a1032838070a01c24064801120020833418070633414070592c118a8402a100a44028100744008124d030100d8d0201008c741314040741012040441010040201076001d40074001cc0037000cc0,0x6432190c86432190c86432190c86432189c0de6e370b4d86b3439cce2632990c66231084c05f2e370349848f3d1a86e06,0xa40429028a004280289c072731c8c072662094c7a401a8c0a22010898a2101084ca200107c042001c7c071e01974045c0086ccd1a01c64cd1801c5e4b1662a540a940294c0a1201d4402109343c040e63434040c31d2cc50a01d2404880111c0406008141d840750c1d02073040dc0033,32,0x885c22140685010140b0482c0f0683c100f040302c0a08828100a0681c2c05088141a050b05c1a170405c2c14088481a1204048220f0b030220c068301a0a0b01c22070401c1005,0xf000f0008800ee00008800ee777711110f000f0000f000f0000f000f,0xc44908833996633cc6699cc00000000c02209442209443011902203⟩
def c85 : List (Nat × List Nat × Nat × Nat) := [cutFact d38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r85At0 : treeBlock 0 128 (checkRoot d85 c85) = true := by decide +kernel
theorem r85 : treeBlock 0 128 (checkRoot d85 c85) = true := r85At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n85At0 : treeBlock 0 32 (checkNode d85 c85) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n85At32 : treeBlock 32 10 (checkNode d85 c85) = true := by decide +kernel
theorem n85 : treeBlock 0 42 (checkNode d85 c85) = true := (@treeBlock_merge 0 32 10 (checkNode d85 c85) n85At0 n85At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b85 : Lower d85.mask d85.roots (resultWord d85) (d85.fuel+1) :=
  certificateLower d85 c85 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b38) (by decide +kernel) r85 n85

def d86 : SearchCertificate := ⟨15139278,[14, 448, 458752, 2162754, 4325508, 8651016, 14680064],6,74,7,12,11,4,0xc7210082d31c58c509c0a134962362a46c408c0a918142103440c5070c70d80e9b01234638640d0c0081701c226283c0a478090f0081e068380d0680e0d03414638200d040140802410038200403e1c069360c66c180d8301a860290c05018078300d060110c0101a4b02b150532b0a05414c70201a840110801010040199a823140406a080a810130201d0403808048100882008040520407c08040107d000f8001d4003a0006d000d800174002e00,0x188310620c23807005f1be1786f05e0bc1782f05e0bc1782f05e0bc1782f05e0bc1782f05e0b85702d8da1b41682c8d72a8748a88d109a934260cb19612c2494728a508e013f17c2f81e13b1742e81c8b81688cc589310602bc5782a55227acd21642a22e841808,0x2480e4931c9203924c72400e47018900211cc72201a4632886069198a228144101c86c69140a1f8084492c86c55098820815400287e068f8c75e80e3e62878050f4c71e00eba02976024e0021d18e3901072068e0041a80e3201066020c4041b80e300106c628d40a5a0093300864068c40d1800e2f01e5e068b8c71681a2c02856048a8071480828c384f26c98cd9281b2403546052880a1080f2001a3e02278020ec961c62a36656680a8c98e180352e02258020a8081433526628480d48815100261e03a3807068090c01116010280a4480f880080e0fa181f0283a84074060da081b0082e8005c,35,0x22170805c0c170085c22150405406150b0480c120084820070181c0207080081002030082c170405c06170b05420150305402150884820120404806120b01c22070401c0c070b0082202018080202,0x1fc01fc003c7038780001f800ff0e001e000038003c0000e0007800038000f,0x20120220184981914480488cc70ed0e823904813110920d1118092c11103⟩
def c86 : List (Nat × List Nat × Nat × Nat) := [cutFact d36,cutFact d16,cutFact d6,cutFact d60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r86At0 : treeBlock 0 128 (checkRoot d86 c86) = true := by decide +kernel
theorem r86 : treeBlock 0 128 (checkRoot d86 c86) = true := r86At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n86At0 : treeBlock 0 32 (checkNode d86 c86) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n86At32 : treeBlock 32 32 (checkNode d86 c86) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n86At64 : treeBlock 64 10 (checkNode d86 c86) = true := by decide +kernel
theorem n86 : treeBlock 0 74 (checkNode d86 c86) = true := (@treeBlock_merge 0 32 42 (checkNode d86 c86) n86At0 (@treeBlock_merge 32 32 10 (checkNode d86 c86) n86At32 n86At64))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b86 : Lower d86.mask d86.roots (resultWord d86) (d86.fuel+1) :=
  certificateLower d86 c86 (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b60) b6) b16) b36) (by decide +kernel) r86 n86

def d87 : SearchCertificate := ⟨15153166,[14, 14336, 458752, 2164738, 4329476, 8658952, 14680064],7,518,10,12,15,5,0x1c7dc041f53247b0c91eb63079d8d1e16307800a1db01075c041d401073cca1cc628718071c40286e0031b701069cc91a60106824f1973366399018c33462e5018a6406218c18801c6200418864060007180010600cd97e6405f58d17b9345de501759405d0041743365c9901700285bc0a16e6205a80656a0085a80416692c57cc995f31457e4b1583255624d15733455c0715632853e4b14b32a52d8d14a3285298d14993452004146934510cd142620504ca541314504041409344f4ca12132846d8d11a01045c0a11101e4400711001c4318810b01942c0450b92c400070fb3343be4d0eb6343a8c50e0010370048db01036e4b0d992c358ca8d63343558d0cf92c338c94ce6343324d0cb6293298a0ca3343164b0c332530cc50c33282e0cd0b632a2d4ca0b531d2d0c50b46202b9908aa94c29d900a6c4c297100a494c28cca0a331c28e504a2940289900a232a288ca0a231e288c70a203628b100a1334286500a03342825309f32827cc709f03427e5049e940278ca89e3282780709ec402759009d334274c709dc4c270c709c0402725049b94026ccd09b32a26c0a09b3142640409892c25c0489701025c0409662025404895c3824cd009292c244cd4913402418808f33523ccd08fc382370e08bc4022a5008a9352258d489634224c5089c3821d8d887940217100846402124d48363520d8808331c20b100819352024d080620200ca88001e200c707f0281fc0707f92c1f98d47e31e1f8c707e02a1f80787ec401f40707d92c1e8ca87a31d1e98807932a1e4c507931f1e0c54783141e24b07631d1d9884756201d4c7c7532a1d30e07392d1ca4b07262b1cb10071c381c24d8709401bd9006f9401b25006a9351a18806801e1a0c706764019a4d4656351958806532a1958a06431c1900a06401c190c706362017cca85f31f178c545e31417a4b05d32a174c745d0121740405dc381719005b92c160cd45831d160c7058c3815f100569401558d4546341518d4539351498805232a14b0e04e92c138cd84e9401299004a6281298d0496401218a04864011d8d0476401180a04631c1164d44492c1118804432a110c784402a1118803d32a0f4ca03d92c0f18803c31e0f0c743c31c0f0c503c0120f30e03a92d0e64b03962b0e5880396400e0cd4343340d0c7434c380cd8d8339400c64d42d6200b4ca82d6290b18802c31f0b0c542c3140b30e02a92c0a0d002733409d88026336098cd02632a0998a42492c08d8d82362b089884226200898a41e92c0758d81d3360758ac1c6210718801c32a0730e0166290598a01692c0558d815634054cd815f4c05313414c4c052530146400518d8146340518a814628050d0814340050cd014328050108140400500d01402a0500a01431e04cc701303604c0d01302a04c0a013641049900120360480d01202a0480a012c41047100119410465001101e04407011c41043100109410418d81062a0418a010336040ca8103280400d8100340400a81062b03d8840f02a03c0780f01c03d8ac0e02a0380a00e01e03a4d40d9340364b40d6350358ac0dc410325040c9360324b00c6360318a80c628030cd80c32a030ca00c0360300a80c62b02d8a80b62002cc780b31c02c0a80b6350298ac0a62a0298800a02a02a4d40992d0258ac0962a0258800901e02710408c38022504089400224d8089350224b0086360218a808336020ca8080360200a8080280224b40792c01d8ac0762a01d8a40762001cc780702a01e4b0066350198d00662b0198a8066290198800602a01a4d40592c0158ac0562a0158a4056200140780501c015908046400118d804634010ca8043280124dc0363600d8a80362800e4dc0293600a4b002636008ca80232800b0e0019370064d8019350064b001636004ca80107f0001f80007d0001ec000770001d8000750001cc0006f0001b80006d0001ac0005f0001780005d00016c0003f0000dc0002f00007c00,0x1b6036c06d80db01b6036c06d80db01b6036c06d80db01b6036c06d61da83b487680ed00d9c3b3836706ce0d983b303650ec81d8c3b1836306c60d883b1036206c40d843b0075f0ebc1d781af035e06bc0d743ae835d06ba0d703ae035c06b61d6c1ad835a0eb21d603ac03570eac1d581ab035606aa1d541aa075406a61d4c1a9835306a60d4c1a9835306a60d4c1a9835306a22d403a8035006a00d401a8035006a00d401a8035006a00d401a8035006a00d385a6874d069a0d341a6834d06981d301a6034c06980d301a6034c06980d209a28f440e842d043a0073f0e7c1cf439c93380e6e1cd45998b320e5c4cb8196872c0e580cac39507290e4c3c943918b220e440c84390072006400c7c38e8b1b16322c6038b87160e2a1c503890b1206221c44186930d061a0c341858b0b06160c2c185830a0e140c1898303050e0a0c14182830506024bfc57e8afc0df61bec17d06fa05f21bdc57b06f50de81bc09770aed0dd81bac37506ea05d02b9c37306e225c21b8417006df0dbe0b7c16f82df05be0b7c16f82df05bc1b7816f02de05bc0b7816f02de05bc0b7436e82dd05ba0b7416e82dd05ba0b7036e02db0db60b6836d02d90db20b6036b86d705ac1b5436a82d505aa0b5036986d20da02b3c36782ce0d9a1b2876486c905920b2416482c905901b2016402c8058e1b1c16382c7058e0b1836302c6058a1b1416282c505881b1016202c405861b0836102c10d820b0035f86bf057e0afc15f82bf057c1af815f02be057a1af415e82bd05781ae095b86b60d6a1ad03590ab10d601ac015786ae0d5c0ab43550eaa05521aa03530aa50d4a0a9415282a315460a7c94f829f053e0a7c14f829f053e0a7834f029d0d381a6c34d069625282a5014a029405261a4c1490692051e3a2c941267f1cf649dc939166f1cd4599892ea65a1cae394c927164a248e3908b200a3a347218d0b19862d34562894d120620243e1868b0c861334241834b058a05340437ecefc89f713e837b4ef589e81bc277786eb9dd513a627482e78dca2b8c47104e109be237a16e0ada11b30b6036b84d511a8134c26980d209a30b3a666c4cd0594332046384c6098c031806246c2157f2af645e44bc057802e845b4eb6056a12d0259c2b1916112be25782ac195612a825500a8114e129445204a309450a7e64f829f013c127424e429c0534225a74b02948d242a4424880910122023e3468a8c8517122e045c08b81141a1e543828495080a08440847e18fa11f213dc47990f111e203c40770ceb19cc539807208e309c4138806f10da219122f565a24a959330241244207f48e2e1a50311c5a4098e11101e20344056908d00da01438014,0x8140420501c810c72040107fc07200010808c7203324808c92016308000a2000108018d1ff6307f80a1fd0107f0041fb0287e0041fb0107e8c71fa3287e4c71f96287e0071f631c7dc0a1f600c7d18a1f50107d0c91f30107ca4f1f13287980a1df01c7c0cd1e5034778071ef3287b8cd1e201c78c0a1e90287a00a1e70287c0ca1f13367b8c79ed02a784079ef31c7c1901ef3347ac0a9ee940780041ea02a7b5901ec6307ac071ea010774041e40287a40a1e802879c0a1e96407a0071e7010794ca1e6336790071e56407918d1e331c78e4d1e231c7840d1e29407800d1e1940780041de32877ccd9dd01c779901dd0287700a1d901c76c041db6206e4c51da019764021d7028760041d533475e4b1a9620758c99d53147500a1d492c6a1881d3325744c51d2934744cd1ce334740071cd31c728c71c60287100a1cf32870c071c801c704071ca32873a4b1cc620734ca9c901e7318d1cb3287298d1c9934720071c801071e4d1c531c718c71c6334715881c432970cc51c201e708041c101c7064d1b03146d64b1be31c700ca1bd01c6f8ca1bf3286f98d1bd01c6f4041b901c6d8071bc0286ec079ba01c6e0041b90106e4071b86206dc065b60116b24d1b59346d64b1b401c6c4071b301c6cc071b33346c4ca1b29346c58d1b031c6c0c51af0106b24b1ab02a6b8049ad0106a8071ac92c6a4071a931c6ae4b1aa32a6a4cd1a70286a0071a83286a18d1a792c698c95a531d6958d1a493468d8a5a2628680c71a1334678ca1a092c6758819f325678c519d31c674ca19d328664ca19c33465d8819b32a668ca19831e664c759831465d8a1976206498a1863345e40d195634638d017e0405c80a19664264d8a991336634cd1843286080d97d0345d40a9710286518a18c3345e00a18532860cc71770285c00719594c62cd017c0405bc07194640640cd98a3346040d97b03464f131893405d007192c4063ccd9883346000d9760286465319032863cc717f03463a5058d9406319018b32a628ca18931e620c71870365cc07986c40614cd16e01c612501833345e80d18294c604ca18031c5fc0d17e9415f65017c32a5ecca17a01c5e7101786405dccd17631c5d71317431c5cc101729415c6501703345bcca96e0285a80d1660283964b1126205b4c516c02a5a40a16801e5b00416b92c431881393145a8049690105a0040e092c59d8813632a388ca5373145980496203457c0a165c3835e4b1086205900a96101e5780716434058e4b105620588cd531314584d00d492c5818815f335578cd12d3145640715dc384064b12862a4098a52562056c0795801c5730e0d192c4918815a01e55c0715bc4056a5015993533a4b15863555d8d0fb620558c51536345418a14b3285570e12392c5518d95262a530ca94a3284f40a9516285080d153940520c7152c40545901410345424d4f592c53d8d54e620534ca94602a5000a14d31c5140a14cc404f80d13c01c52e4d54a9343ca4b149620520ca94402a51c0794631c5140a14401c50e4b1426354618814131e500c713f02a4f80793dc404f0071390284dc0713601c4ee4b13a32a4e4c74e192c4e18813732a378ca53631437d8813531f4d0c55333144c40a12d01c4ca4b13131d4c18852f6204b8c7d043144b4ca92cc384a24b0fe62a4958a5006204ae4b52a92c4a58acff6204a310127c3849a4d92462a4965012464048e4d1226344858a11c3283e64d11d32848e5011802848a5011931c450071219353d24b120620478ca91702a47c0791e31c4580a11d6404724d4f092c46d8d51a620464ca91502a4618a11731c4580a11501c3ad8d11431c448c710c02844d8811232a42c0a8e4620444c7d1031543cc510a01e43a4b10d32a430c750b01242804109c384218a8d86284180a9086404140a10401c41e4b106335414c750431c40f0e10292c4018a9016293fd8a0fe6203f407902c40406500fb01c4018d4ff6343f98d4fd9353f1880fb32a330ca0f76343b00a0f99403ac0a0f13283eb0e0f992c3d98a8f83363ccca8ef02a3d58a0f23283d18a0f03283de500f66403d58a0e901c3d18d0ed01c3cd900f26283b80a0e701c3c5900f06343bd900ee0283b4c70ec9353ae4b0ea6203a4ca8e831e39c0a8e2028394c70e0028384078df01c390c70de01e399880e532a390ca0dd02a38e4b0e2620384c78e031d37cc70de314374048d86343730e0d762a3580a8db92d36a4b0d962b361880d501e35d900d4028358cd4d5334350c74d3c383498d8d1629340078cd01c330070d1940338070d093533d880ce32a3358a4cc62032cc7cca315324c50c331c3230e0ba92c301880c631e308c70c131c2c70e0c792c2f9880c531e318d00c53342bb0e0b892c311880c3336308cd0c132a3018d0be6283018a4bf92c2f98d8b092c2f58acbc6212ed880ba6342e0ca0ba6292dcc78b331c2e64b0b86362dccd8ad92c2d98acb56212d1880b332a2c58d0ae3282c18a0ad3282cb0e0b16292c18a0ac31e2be4b0ae6362b58d0ac3362afd30aac4d2a7130a894c29d900a66362958d0a462a28d8a0a2342284d00a033427cca09e0422741009c03426c0a89a0281030e06192c1e98d8426351ed8809931e260c70970362580d09502a2500a037c3816a4b093641249900766202440d89003423c0a88e0282371048cc400c30e08b94122a5005492c1c18a8556291b98808901e22007087c4121b1004cc382165046a93612a4d46b92c2118d88362a2098a081336200ca87f3281f80d87d0341f00a83f92c1ed8ac5f62a0f58a47a6211818807902a1e00787701c0da4b07662b1618a8346291658807502a1d00a07301e1ca4d4719341c24b42f92c1bd8d46e62b1498a82d62914d8806dc4112f0e06c9411ae4d84f9351aa4b0696361a18a867628198cd86532a190ca0630361880a83e92c1858ac6062a1058a45f620178c785d31c1700a83592c16d8d45a62b1658a83a6291618805702a15a4d45592d0ba4b05462b14d8a8316291498805101e1431044fc3813a5044d9401324d84b93512a4b0496361218a847336118ca8450361100a84302810a4b44192c1018ac3f62a0f98a43d6200f0c783b02a0ea4b0396350e18d03762b0d98a8356290d18803302a0ca4d43192c0c18ac2f62a0b98a42d6200b00782b01c067d1020c380924b02a6420a59002863609d8d02632a094ca018c380924dc1e93605a4d41f92c08d8d82262a0858a017c380824dc1f93606a4d41e92c0758d81c32a06cca01ac380664dc1893605e4d41692c0558d81432a04c1fc1207e0441f41007b03c1dc0e0760341d40c07302c1bc0a06e0241b40806b01c17c0605e0141740405b00c0fc020370040bc0001f,36,0x885c20170085c22150685406150b048021208030060c008302c0b0882c060b080081a020b05c1a170185c2c150805402150884820120684806120b030220c06830200b0682c020b0b0082202018080202,0xfc00fc000e300e3c0000e30038f1c1c1c070030003c0000fc003f000030000f,0x210902080c4560ca292189230c61a20d051d08a0b1440801408a0256424413⟩
def c87 : List (Nat × List Nat × Nat × Nat) := [cutFact d58,cutFact d62,cutFact d45,cutFact d60,cutFact d37,cutFact d17,cutFact d21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r87At0 : treeBlock 0 128 (checkRoot d87 c87) = true := by decide +kernel
theorem r87 : treeBlock 0 128 (checkRoot d87 c87) = true := r87At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At0 : treeBlock 0 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At32 : treeBlock 32 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At64 : treeBlock 64 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At96 : treeBlock 96 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At128 : treeBlock 128 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At160 : treeBlock 160 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At192 : treeBlock 192 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At224 : treeBlock 224 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At256 : treeBlock 256 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At288 : treeBlock 288 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At320 : treeBlock 320 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At352 : treeBlock 352 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At384 : treeBlock 384 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At416 : treeBlock 416 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At448 : treeBlock 448 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At480 : treeBlock 480 32 (checkNode d87 c87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n87At512 : treeBlock 512 6 (checkNode d87 c87) = true := by decide +kernel
theorem n87 : treeBlock 0 518 (checkNode d87 c87) = true := (@treeBlock_merge 0 256 262 (checkNode d87 c87) (@treeBlock_merge 0 128 128 (checkNode d87 c87) (@treeBlock_merge 0 64 64 (checkNode d87 c87) (@treeBlock_merge 0 32 32 (checkNode d87 c87) n87At0 n87At32) (@treeBlock_merge 64 32 32 (checkNode d87 c87) n87At64 n87At96)) (@treeBlock_merge 128 64 64 (checkNode d87 c87) (@treeBlock_merge 128 32 32 (checkNode d87 c87) n87At128 n87At160) (@treeBlock_merge 192 32 32 (checkNode d87 c87) n87At192 n87At224))) (@treeBlock_merge 256 128 134 (checkNode d87 c87) (@treeBlock_merge 256 64 64 (checkNode d87 c87) (@treeBlock_merge 256 32 32 (checkNode d87 c87) n87At256 n87At288) (@treeBlock_merge 320 32 32 (checkNode d87 c87) n87At320 n87At352)) (@treeBlock_merge 384 64 70 (checkNode d87 c87) (@treeBlock_merge 384 32 32 (checkNode d87 c87) n87At384 n87At416) (@treeBlock_merge 448 32 38 (checkNode d87 c87) n87At448 (@treeBlock_merge 480 32 6 (checkNode d87 c87) n87At480 n87At512)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b87 : Lower d87.mask d87.roots (resultWord d87) (d87.fuel+1) :=
  certificateLower d87 c87 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b21) b17) b37) b60) b45) b62) b58) (by decide +kernel) r87 n87

def d88 : SearchCertificate := ⟨15153600,[448, 14336, 458752, 2164800, 4329600, 8659200, 14680064],7,518,10,12,15,5,0x1c7dc041f53247b0c91eb63079d8d1e16307800a1db01075c041d401073cca1cc628718071c40286e0031b701069cc91a60106824f1973366399018c33462e5018a6406218c18801c6200418864060007180010600cd97e6405f58d17b9345de501759405d0041743365c9901700285bc0a16e6205a80656a0085a80416692c57cc995f31457e4b1583255624d15733455c0715632853e4b14b32a52d8d14a3285298d14993452004146934510cd142620504ca541314504041409344f4ca12132846d8d11a01045c0a11101e4400711001c4318810b01942c0450b92c400070fb3343be4d0eb6343a8c50e0010370048db01036e4b0d992c358ca8d63343558d0cf92c338c94ce6343324d0cb6293298a0ca3343164b0c332530cc50c33282e0cd0b632a2d4ca0b531d2d0c50b46202b9908aa94c29d900a6c4c297100a494c28cca0a331c28e504a2940289900a232a288ca0a231e288c70a203628b100a1334286500a03342825309f32827cc709f03427e5049e940278ca89e3282780709ec402759009d334274c709dc4c270c709c0402725049b94026ccd09b32a26c0a09b3142640409892c25c0489701025c0409662025404895c3824cd009292c244cd4913402418808f33523ccd08fc382370e08bc4022a5008a9352258d489634224c5089c3821d8d887940217100846402124d48363520d8808331c20b100819352024d080620200ca88001e200c707f0281fc0707f92c1f98d47e31e1f8c707e02a1f80787ec401f40707d92c1e8ca87a31d1e98807932a1e4c507931f1e0c54783141e24b07631d1d9884756201d4c7c7532a1d30e07392d1ca4b07262b1cb10071c381c24d8709401bd9006f9401b25006a9351a18806801e1a0c706764019a4d4656351958806532a1958a06431c1900a06401c190c706362017cca85f31f178c545e31417a4b05d32a174c745d0121740405dc381719005b92c160cd45831d160c7058c3815f100569401558d4546341518d4539351498805232a14b0e04e92c138cd84e9401299004a6281298d0496401218a04864011d8d0476401180a04631c1164d44492c1118804432a110c784402a1118803d32a0f4ca03d92c0f18803c31e0f0c743c31c0f0c503c0120f30e03a92d0e64b03962b0e5880396400e0cd4343340d0c7434c380cd8d8339400c64d42d6200b4ca82d6290b18802c31f0b0c542c3140b30e02a92c0a0d002733409d88026336098cd02632a0998a42492c08d8d82362b089884226200898a41e92c0758d81d3360758ac1c6210718801c32a0730e0166290598a01692c0558d815634054cd815f4c05313414c4c052530146400518d8146340518a814628050d0814340050cd014328050108140400500d01402a0500a01431e04cc701303604c0d01302a04c0a013641049900120360480d01202a0480a012c41047100119410465001101e04407011c41043100109410418d81062a0418a010336040ca8103280400d8100340400a81062b03d8840f02a03c0780f01c03d8ac0e02a0380a00e01e03a4d40d9340364b40d6350358ac0dc410325040c9360324b00c6360318a80c628030cd80c32a030ca00c0360300a80c62b02d8a80b62002cc780b31c02c0a80b6350298ac0a62a0298800a02a02a4d40992d0258ac0962a0258800901e02710408c38022504089400224d8089350224b0086360218a808336020ca8080360200a8080280224b40792c01d8ac0762a01d8a40762001cc780702a01e4b0066350198d00662b0198a8066290198800602a01a4d40592c0158ac0562a0158a4056200140780501c015908046400118d804634010ca8043280124dc0363600d8a80362800e4dc0293600a4b002636008ca80232800b0e0019370064d8019350064b001636004ca80107f0001f80007d0001ec000770001d8000750001cc0006f0001b80006d0001ac0005f0001780005d00016c0003f0000dc0002f00007c00,0x1b6036c06d80db01b6036c06d80db01b6036c06d80db01b6036c06d61da83b487680ed00d9c3b3836706ce0d983b303650ec81d8c3b1836306c60d883b1036206c40d843b0075f0ebc1d781af035e06bc0d743ae835d06ba0d703ae035c06b61d6c1ad835a0eb21d603ac03570eac1d581ab035606aa1d541aa075406a61d4c1a9835306a60d4c1a9835306a60d4c1a9835306a22d403a8035006a00d401a8035006a00d401a8035006a00d401a8035006a00d385a6874d069a0d341a6834d06981d301a6034c06980d301a6034c06980d209a28f440e842d043a0073f0e7c1cf439c93380e6e1cd45998b320e5c4cb8196872c0e580cac39507290e4c3c943918b220e440c84390072006400c7c38e8b1b16322c6038b87160e2a1c503890b1206221c44186930d061a0c341858b0b06160c2c185830a0e140c1898303050e0a0c14182830506024bfc57e8afc0df61bec17d06fa05f21bdc57b06f50de81bc09770aed0dd81bac37506ea05d02b9c37306e225c21b8417006df0dbe0b7c16f82df05be0b7c16f82df05bc1b7816f02de05bc0b7816f02de05bc0b7436e82dd05ba0b7416e82dd05ba0b7036e02db0db60b6836d02d90db20b6036b86d705ac1b5436a82d505aa0b5036986d20da02b3c36782ce0d9a1b2876486c905920b2416482c905901b2016402c8058e1b1c16382c7058e0b1836302c6058a1b1416282c505881b1016202c405861b0836102c10d820b0035f86bf057e0afc15f82bf057c1af815f02be057a1af415e82bd05781ae095b86b60d6a1ad03590ab10d601ac015786ae0d5c0ab43550eaa05521aa03530aa50d4a0a9415282a315460a7c94f829f053e0a7c14f829f053e0a7834f029d0d381a6c34d069625282a5014a029405261a4c1490692051e3a2c941267f1cf649dc939166f1cd4599892ea65a1cae394c927164a248e3908b200a3a347218d0b19862d34562894d120620243e1868b0c861334241834b058a05340437ecefc89f713e837b4ef589e81bc277786eb9dd513a627482e78dca2b8c47104e109be237a16e0ada11b30b6036b84d511a8134c26980d209a30b3a666c4cd0594332046384c6098c031806246c2157f2af645e44bc057802e845b4eb6056a12d0259c2b1916112be25782ac195612a825500a8114e129445204a309450a7e64f829f013c127424e429c0534225a74b02948d242a4424880910122023e3468a8c8517122e045c08b81141a1e543828495080a08440847e18fa11f213dc47990f111e203c40770ceb19cc539807208e309c4138806f10da219122f565a24a959330241244207f48e2e1a50311c5a4098e11101e20344056908d00da01438014,0x8140420501c810c72040107fc07200010808c7203324808c92016308000a2000108018d1ff6307f80a1fd0107f0041fb0287e0041fb0107e8c71fa3287e4c71f96287e0071f631c7dc0a1f600c7d18a1f50107d0c91f30107ca4f1f13287980a1df01c7c0cd1e5034778071ef3287b8cd1e201c78c0a1e90287a00a1e70287c0ca1f13367b8c79ed02a784079ef31c7c1901ef3347ac0a9ee940780041ea02a7b5901ec6307ac071ea010774041e40287a40a1e802879c0a1e96407a0071e7010794ca1e6336790071e56407918d1e331c78e4d1e231c7840d1e29407800d1e1940780041de32877ccd9dd01c779901dd0287700a1d901c76c041db6206e4c51da019764021d7028760041d533475e4b1a9620758c99d53147500a1d492c6a1881d3325744c51d2934744cd1ce334740071cd31c728c71c60287100a1cf32870c071c801c704071ca32873a4b1cc620734ca9c901e7318d1cb3287298d1c9934720071c801071e4d1c531c718c71c6334715881c432970cc51c201e708041c101c7064d1b03146d64b1be31c700ca1bd01c6f8ca1bf3286f98d1bd01c6f4041b901c6d8071bc0286ec079ba01c6e0041b90106e4071b86206dc065b60116b24d1b59346d64b1b401c6c4071b301c6cc071b33346c4ca1b29346c58d1b031c6c0c51af0106b24b1ab02a6b8049ad0106a8071ac92c6a4071a931c6ae4b1aa32a6a4cd1a70286a0071a83286a18d1a792c698c95a531d6958d1a493468d8a5a2628680c71a1334678ca1a092c6758819f325678c519d31c674ca19d328664ca19c33465d8819b32a668ca19831e664c759831465d8a1976206498a1863345e40d195634638d017e0405c80a19664264d8a991336634cd1843286080d97d0345d40a9710286518a18c3345e00a18532860cc71770285c00719594c62cd017c0405bc07194640640cd98a3346040d97b03464f131893405d007192c4063ccd9883346000d9760286465319032863cc717f03463a5058d9406319018b32a628ca18931e620c71870365cc07986c40614cd16e01c612501833345e80d18294c604ca18031c5fc0d17e9415f65017c32a5ecca17a01c5e7101786405dccd17631c5d71317431c5cc101729415c6501703345bcca96e0285a80d1660283964b1126205b4c516c02a5a40a16801e5b00416b92c431881393145a8049690105a0040e092c59d8813632a388ca5373145980496203457c0a165c3835e4b1086205900a96101e5780716434058e4b105620588cd531314584d00d492c5818815f335578cd12d3145640715dc384064b12862a4098a52562056c0795801c5730e0d192c4918815a01e55c0715bc4056a5015993533a4b15863555d8d0fb620558c51536345418a14b3285570e12392c5518d95262a530ca94a3284f40a9516285080d153940520c7152c40545901410345424d4f592c53d8d54e620534ca94602a5000a14d31c5140a14cc404f80d13c01c52e4d54a9343ca4b149620520ca94402a51c0794631c5140a14401c50e4b1426354618814131e500c713f02a4f80793dc404f0071390284dc0713601c4ee4b13a32a4e4c74e192c4e18813732a378ca53631437d8813531f4d0c55333144c40a12d01c4ca4b13131d4c18852f6204b8c7d043144b4ca92cc384a24b0fe62a4958a5006204ae4b52a92c4a58acff6204a310127c3849a4d92462a4965012464048e4d1226344858a11c3283e64d11d32848e5011802848a5011931c450071219353d24b120620478ca91702a47c0791e31c4580a11d6404724d4f092c46d8d51a620464ca91502a4618a11731c4580a11501c3ad8d11431c448c710c02844d8811232a42c0a8e4620444c7d1031543cc510a01e43a4b10d32a430c750b01242804109c384218a8d86284180a9086404140a10401c41e4b106335414c750431c40f0e10292c4018a9016293fd8a0fe6203f407902c40406500fb01c4018d4ff6343f98d4fd9353f1880fb32a330ca0f76343b00a0f99403ac0a0f13283eb0e0f992c3d98a8f83363ccca8ef02a3d58a0f23283d18a0f03283de500f66403d58a0e901c3d18d0ed01c3cd900f26283b80a0e701c3c5900f06343bd900ee0283b4c70ec9353ae4b0ea6203a4ca8e831e39c0a8e2028394c70e0028384078df01c390c70de01e399880e532a390ca0dd02a38e4b0e2620384c78e031d37cc70de314374048d86343730e0d762a3580a8db92d36a4b0d962b361880d501e35d900d4028358cd4d5334350c74d3c383498d8d1629340078cd01c330070d1940338070d093533d880ce32a3358a4cc62032cc7cca315324c50c331c3230e0ba92c301880c631e308c70c131c2c70e0c792c2f9880c531e318d00c53342bb0e0b892c311880c3336308cd0c132a3018d0be6283018a4bf92c2f98d8b092c2f58acbc6212ed880ba6342e0ca0ba6292dcc78b331c2e64b0b86362dccd8ad92c2d98acb56212d1880b332a2c58d0ae3282c18a0ad3282cb0e0b16292c18a0ac31e2be4b0ae6362b58d0ac3362afd30aac4d2a7130a894c29d900a66362958d0a462a28d8a0a2342284d00a033427cca09e0422741009c03426c0a89a0281030e06192c1e98d8426351ed8809931e260c70970362580d09502a2500a037c3816a4b093641249900766202440d89003423c0a88e0282371048cc400c30e08b94122a5005492c1c18a8556291b98808901e22007087c4121b1004cc382165046a93612a4d46b92c2118d88362a2098a081336200ca87f3281f80d87d0341f00a83f92c1ed8ac5f62a0f58a47a6211818807902a1e00787701c0da4b07662b1618a8346291658807502a1d00a07301e1ca4d4719341c24b42f92c1bd8d46e62b1498a82d62914d8806dc4112f0e06c9411ae4d84f9351aa4b0696361a18a867628198cd86532a190ca0630361880a83e92c1858ac6062a1058a45f620178c785d31c1700a83592c16d8d45a62b1658a83a6291618805702a15a4d45592d0ba4b05462b14d8a8316291498805101e1431044fc3813a5044d9401324d84b93512a4b0496361218a847336118ca8450361100a84302810a4b44192c1018ac3f62a0f98a43d6200f0c783b02a0ea4b0396350e18d03762b0d98a8356290d18803302a0ca4d43192c0c18ac2f62a0b98a42d6200b00782b01c067d1020c380924b02a6420a59002863609d8d02632a094ca018c380924dc1e93605a4d41f92c08d8d82262a0858a017c380824dc1f93606a4d41e92c0758d81c32a06cca01ac380664dc1893605e4d41692c0558d81432a04c1fc1207e0441f41007b03c1dc0e0760341d40c07302c1bc0a06e0241b40806b01c17c0605e0141740405b00c0fc020370040bc0001f,36,0x885c20170305c22150685410150b0480c1208030100c030302c0b0882c100b0801c1a070b05c1a170405c2c15080540c150884820120684810120b030220c06830200b0682c0c0b0b01c22070401c0c07,0xfc00fc000e300e3c0000e30038f1c1c1c070030003c0000fc003f000030000f,0x210902080c4560ca292189230c61a20d051d08a0b1440801408a0256424413⟩
def c88 : List (Nat × List Nat × Nat × Nat) := [cutFact d59,cutFact d62,cutFact d46,cutFact d61,cutFact d38,cutFact d18,cutFact d21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r88At0 : treeBlock 0 128 (checkRoot d88 c88) = true := by decide +kernel
theorem r88 : treeBlock 0 128 (checkRoot d88 c88) = true := r88At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At0 : treeBlock 0 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At32 : treeBlock 32 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At64 : treeBlock 64 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At96 : treeBlock 96 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At128 : treeBlock 128 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At160 : treeBlock 160 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At192 : treeBlock 192 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At224 : treeBlock 224 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At256 : treeBlock 256 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At288 : treeBlock 288 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At320 : treeBlock 320 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At352 : treeBlock 352 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At384 : treeBlock 384 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At416 : treeBlock 416 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At448 : treeBlock 448 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At480 : treeBlock 480 32 (checkNode d88 c88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n88At512 : treeBlock 512 6 (checkNode d88 c88) = true := by decide +kernel
theorem n88 : treeBlock 0 518 (checkNode d88 c88) = true := (@treeBlock_merge 0 256 262 (checkNode d88 c88) (@treeBlock_merge 0 128 128 (checkNode d88 c88) (@treeBlock_merge 0 64 64 (checkNode d88 c88) (@treeBlock_merge 0 32 32 (checkNode d88 c88) n88At0 n88At32) (@treeBlock_merge 64 32 32 (checkNode d88 c88) n88At64 n88At96)) (@treeBlock_merge 128 64 64 (checkNode d88 c88) (@treeBlock_merge 128 32 32 (checkNode d88 c88) n88At128 n88At160) (@treeBlock_merge 192 32 32 (checkNode d88 c88) n88At192 n88At224))) (@treeBlock_merge 256 128 134 (checkNode d88 c88) (@treeBlock_merge 256 64 64 (checkNode d88 c88) (@treeBlock_merge 256 32 32 (checkNode d88 c88) n88At256 n88At288) (@treeBlock_merge 320 32 32 (checkNode d88 c88) n88At320 n88At352)) (@treeBlock_merge 384 64 70 (checkNode d88 c88) (@treeBlock_merge 384 32 32 (checkNode d88 c88) n88At384 n88At416) (@treeBlock_merge 448 32 38 (checkNode d88 c88) n88At448 (@treeBlock_merge 480 32 6 (checkNode d88 c88) n88At480 n88At512)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b88 : Lower d88.mask d88.roots (resultWord d88) (d88.fuel+1) :=
  certificateLower d88 c88 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b21) b18) b38) b61) b46) b62) b59) (by decide +kernel) r88 n88

def d89 : SearchCertificate := ⟨15744480,[480, 15360, 1049632, 2099264, 4198528, 8397056, 15728640],6,97,7,12,13,5,0x18c5731c9402108071d98e3202464c40c4c79898a3101a62024c402188083093448c608e4d1119a2201c40c5074ca0e0081b62a34628680a8d0091a01c2f260598a09c961262a24c4048c98918f1231d2462848c7088121132820030400d0780e0f0341c668358a863100c31e18628300a860140c01e180502d8d04314876200e63a1cc50398e060280b880124f023200432808638100a0249b0363206c520d880199b0331e0603c0c0701c9b0292c04c64098a81314826200466c08cd011950231e0405408078100e8201c040100a4d40c960162a02638040a408088107b000f4001e4001d80,0x26013009804c026013009804c02601300970cb825c12e09704b825c12e0960cb025812a19504a0650126193049064432018f0c7063431a08d046063011808b0c50624312089044061c30a2840c109f0cf617b03d81ec0f607b03d81ec0f607913c05dc2ec1750b989c44e016f0b781b06d42690b2918c4c225f12d91644b01551a4b11488624019f84f826c83509988c826212c29508a424661a4854010c004,0xc06317c042f80e5f31cbc05170042d00e59010b002178042b00e5401cba03958072a0085c01cb0051580a2a00855028b86396c092d3105931eb06295c06ab00955008a80214cca288145231ca00394e4d2931851934a066938ca2580e4f01c9a639398a17014490109a6513004260084b62a94629240aa4009453286a03908cd1a00e413348e0391a4c2019a3d31c66050fccd1d98e3e3348ac5104c9188084492c86c550988209934031e7e63af8c51c80f370126c022c004170043d31c78048e007178083b32874030ccca1c81a3801c6e068d8cd13c963562a68c40ccc79918a3102a60050bc07970142d62858638acc716b1a2c62956c40a8c75498a2801d506389c041381426c404b2789190119942231c42050824d8fb191e6293ac4070cd8d98f0a0363403c64070261c189362f258598c8ab151462926c4048cd8899a1032a1e63c380a8680f0c01d16038280204c9a8892c0ec5418c70281484011060f6081e8083c8003b,32,0x305c1a15040541a14040500c14040300c0c0b02c100b0b028100a030281a070b0141a050b05c1a170405c2c15030542c140b0301a0c0682c0c0b068282c070401c0c07040140c05,0xfc00fc008000e0000304031c60c018c01c3b042303f803e00007001f,0xa296107a5561aa00a296108508084500000000500541a0af58284f⟩
def c89 : List (Nat × List Nat × Nat × Nat) := [cutFact d55,cutFact d59,cutFact d20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r89At0 : treeBlock 0 128 (checkRoot d89 c89) = true := by decide +kernel
theorem r89 : treeBlock 0 128 (checkRoot d89 c89) = true := r89At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n89At0 : treeBlock 0 32 (checkNode d89 c89) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n89At32 : treeBlock 32 32 (checkNode d89 c89) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n89At64 : treeBlock 64 32 (checkNode d89 c89) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n89At96 : treeBlock 96 1 (checkNode d89 c89) = true := by decide +kernel
theorem n89 : treeBlock 0 97 (checkNode d89 c89) = true := (@treeBlock_merge 0 32 65 (checkNode d89 c89) n89At0 (@treeBlock_merge 32 32 33 (checkNode d89 c89) n89At32 (@treeBlock_merge 64 32 1 (checkNode d89 c89) n89At64 n89At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b89 : Lower d89.mask d89.roots (resultWord d89) (d89.fuel+1) :=
  certificateLower d89 c89 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b20) b59) b55) (by decide +kernel) r89 n89

def d90 : SearchCertificate := ⟨16220175,[15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640],5,0,1,1,1,1,0x0,0x0,0x0,36,0x885c20170085c0017088540615000542214080500614008502c120084800120b03c060f0083c20020b05c06170b0542015008542c140005022120804806120883c200f0003c2c02088080602008080002,0xffe03f800f01c3070000004001f0e000e00001e3818e0001f807e000004001f,0x122901004411010489122949860a8c6242120400821c980446c8366d92927⟩
def c90 : List (Nat × List Nat × Nat × Nat) := [cutFact d52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r90At0 : treeBlock 0 128 (checkRoot d90 c90) = true := by decide +kernel
theorem r90 : treeBlock 0 128 (checkRoot d90 c90) = true := r90At0
theorem n90 : treeBlock 0 0 (checkNode d90 c90) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b90 : Lower d90.mask d90.roots (resultWord d90) (d90.fuel+1) :=
  certificateLower d90 c90 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b52) (by decide +kernel) r90 n90

def d91 : SearchCertificate := ⟨16220640,[480, 491520, 1081376, 2162752, 4325504, 8651008, 15728640],6,116,7,12,13,5,0x10c865120ca229944401c77268e8cd1d0143a62868638ccca189943001c5b258a8ca9549a260244cc68958a1219a2332846c6888c71149a20328412687cca0fc9a1e6343c06870070e49a1b93434050698a0cb141463424c68464b06b100d31e1a63a34c506c9a0c31c18c682ccd059940b0101605024070499a083180c0501710023200433408060100a0249b0392c06c540d8a41b1003336066540cca4198f0331d066280c0a41809039360526a0a4d014960263504c54098a41310023360466208ca811948231e0463a08c50101b020250403a08048100402c380326c064d40c960163602c6a058a80b14816200266c04cd4099a0132a0263404c50081881029020240404408040107b000f4001e4001d80,0x14a0a5052829414a0a5052829414a0a5052829414a0a505282941481a405202901480a405202901480a405202901480a405202901480a405202901461a3051828c1441a2051028434019e14f027433819c04e027013809c04d86683321980ca8e4c5260920c8864412018f0c7063431628b04506243101870bea9f40f817b0bc0ddc2ec17413909c04dc26c13509a80d02670b289902c80630b089802be15d12d0d604ae15702b813d09a249224811c48c146022851027e52e88c58128004,0x73010e4651c8ca3918e72328e2639c0043899470328dc051b4073600e6f01cdd269b4cd360146b328a2051a8c73498e6b628d4639a0c73499468328ce020f80d3380e61328bc6519a4b32314e2620ca65570c7ad18ed7314a803b4c04a880464934ba639924d2d98e63024c4c69858a3019a5f328bcc6974c72c98e52010b92696cca2d49a59328b12695d8d2b01a5501ca92694e4d2901451628a0c513d8a2419a4c328a0c51398a2318c4f634966691cc72731a4a33492651364b24314cc6209663d28c76498a4001d7c011224d2398e466348a66910ca21808420288203900cd1f98c3e0287b880f1901d99a3a030720501b0e1c49b3792c6cc54d58a5a3103333664654c4ca5818f2f31d5c628600d8201aad02958024700202e1c2b9365526aa64d14496276354cc54958a52310233364466284ca901949f31e3c63a74c50e01b090353604a68074c809180082f8705a4d8ac9a9492c26c6c498d48b15106291ec4038cd8699a8c3341665428c68498a080310e05218048280884008060f6081e8083c8003b,35,0x22170805c0c17088541015088502014040500c140b0480c120b03c100f0303c20070b0142205080142c170405c2c15080540c150b05022120804810120883c200f0b01c22070401c0c07040140c05,0x1ff007e0038180c38000010003c18000e0000f3b8230c01f003e00001e003f,0xa252080242040854a28d4cb062a64648a000000003580b136814d60910f⟩
def c91 : List (Nat × List Nat × Nat × Nat) := [cutFact d61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r91At0 : treeBlock 0 128 (checkRoot d91 c91) = true := by decide +kernel
theorem r91 : treeBlock 0 128 (checkRoot d91 c91) = true := r91At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n91At0 : treeBlock 0 32 (checkNode d91 c91) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n91At32 : treeBlock 32 32 (checkNode d91 c91) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n91At64 : treeBlock 64 32 (checkNode d91 c91) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n91At96 : treeBlock 96 20 (checkNode d91 c91) = true := by decide +kernel
theorem n91 : treeBlock 0 116 (checkNode d91 c91) = true := (@treeBlock_merge 0 32 84 (checkNode d91 c91) n91At0 (@treeBlock_merge 32 32 52 (checkNode d91 c91) n91At32 (@treeBlock_merge 64 32 20 (checkNode d91 c91) n91At64 n91At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b91 : Lower d91.mask d91.roots (resultWord d91) (d91.fuel+1) :=
  certificateLower d91 c91 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b61) (by decide +kernel) r91 n91

def d92 : SearchCertificate := ⟨16235520,[15360, 491520, 1082368, 2164736, 4329472, 8658944, 15728640],6,97,7,12,13,5,0xc556288663900ca1c992360286a020c1881598a2b01956022ac0215b142a634492688c0a118142292c3ec547d880f98f1f31c3c668764b0d9951b63430638600d0bc9a169342a038540c093141033020c683cc907c960c6201863c324d0598e0b01c1266820cd038140792c0cc54198a43310063250c63a18c503015060290c050180783004060280b88011900219a04030080501007024960362a066680cca8181483935052680a4b013150232a0404a08074100882c380326c064d40c960163602c5404cd8099a813340265404c500818810290203a0407008040107b000f4001e4001d80,0x26013009804c026013009804c026013009804c025c32e09704b825c12e09704b825c12e09704b825c12e09704b825832a1940ca02501261920c9024432018f0c68a3031618a0c40a1c30e08704306143081830c1060810407c33d85ec0f607a0bc85dc4ec17413985c82e026b2b505a04ce16323181882c025f0ae89686b2157129914449e24b225052428283e19e84ec47223619530a424661d30a24120004,0xc00317c042f80e5f628bc63974ca2c80858010ba65174c72a0085d328b40396c042e1925b01cb6051500a2c00e5a010ac05154072cb105431db06295c066b008d5008a8c51480a298125101ca00214d8d2949a51028a005134cd2619a4b31c9f259398aa6b104c31e9403b2cc72519a270348e651264b241954401d8602318c723b1a4631c8a069124d21008439345006908071980e4062864038f98a1c99a4103062038ecca1800e406287e660f98d1d19a3d32470638b0041580e3c92c72c52ed881d18f3601d6a022a804138043993470638a404140082f3286e038d8cd1a00e353345e060d00a19c963262a62c52c18817992ae31d5a628b00a95814aa0285203ca0021381426c404ac8090cd118182202842038824b0fb151e3343a654100d4e0149b93535268664b0c3151732a1206a58094a80e94011278704a4d88c9a9092c1ec6c398a8699b0c3351666828ca8498a080310e05218074280e04008060f6081e8083c8003b,32,0x885c2017088541a15088502014068502c120b03c1a0f080302c0b0882c2c0a08828200a0b05c1a170b05420150b0502212080481a120883c200f0b030220c06830200b0682c1a0a,0xfe00f800c100c70000200038301830060ec708c101c007c0003f003f,0x194a8201240410ba99eacb04421124400000000ec2b16d41240410b⟩
def c92 : List (Nat × List Nat × Nat × Nat) := [cutFact d57,cutFact d62,cutFact d5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r92At0 : treeBlock 0 128 (checkRoot d92 c92) = true := by decide +kernel
theorem r92 : treeBlock 0 128 (checkRoot d92 c92) = true := r92At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n92At0 : treeBlock 0 32 (checkNode d92 c92) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n92At32 : treeBlock 32 32 (checkNode d92 c92) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n92At64 : treeBlock 64 32 (checkNode d92 c92) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n92At96 : treeBlock 96 1 (checkNode d92 c92) = true := by decide +kernel
theorem n92 : treeBlock 0 97 (checkNode d92 c92) = true := (@treeBlock_merge 0 32 65 (checkNode d92 c92) n92At0 (@treeBlock_merge 32 32 33 (checkNode d92 c92) n92At32 (@treeBlock_merge 64 32 1 (checkNode d92 c92) n92At64 n92At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b92 : Lower d92.mask d92.roots (resultWord d92) (d92.fuel+1) :=
  certificateLower d92 c92 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b5) b62) b57) (by decide +kernel) r92 n92

def d93 : SearchCertificate := ⟨24118007,[23, 736, 1048609, 2097218, 4194436, 16777744, 24117248],6,133,8,12,12,4,0x6287d6287b31c7a01c7a9346693464934639346201c629346101c616265d9345b9345a93459934579345363053934523284f0244e6204d010470104632844c403093c30c402f9362e9352e9342e01e2ec402d3282d0282d01c2d0102dc402c9362b9352b9342bc402a6282a3282a0282ac40290282993628935289342831d2801d28330273282792c2692d1f62a1f6201f31e1f3141f0081f31c1e0341e0281e01c1e9301b334190281862a146201431e143141402914012140081401c130281201c1203011028080280702806c4204c4104c400462904329043280403204029040280401e0401d0401c04c39039360392c0362a0331d033140302a0301d0301c0300e039360292c0262a023350231d02314020360202a0201d0201c020110200e0200802c38019360162901620013290131e01314010290101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12e01df1de1dd1dc1da2da0da0da0da0da0da0da0da0da0da0da0da0da0d82d71d43d40d31d03ce2ca4c73c52c32c12c01c00c00bd3ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a81a80a80a80a80a62a51a41a40a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48467f57d27857447226d56946726616516416316216205b75745615515325125014e24e04d14c14484314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8301c840108301c8401c846288301c836288231c8101c780287701c7301c710287201c6f0107f0247f0268001e7601280934706247f3287e0287d01c7b0107f9347a01c7c0107e9347a01c7d9347c01c7b9347a01c7501c796267831d7101d7862877328760287893477934736307693475028759347431d7201d7493473630729347032871934713286f0286f934700246f6206e0286d01c6e0106d0106c328683285e0285501c67328640305d0285401c6b6296932966328640325f0295c0285b01e5701d5301c4e0126bc406a93c5a0285901c69c404f0285101c4d010689366793566934630266501e5801264c4063328620286101c600105fc405601c5e9365d9355c9345a31d4f01d5bc405a628593285802857c40560285593654935539345231d5101d4ec40503304f3284d0284e92c4c01c4b01c4a0284700c480104a3284d92d3492c4c62a4b6204a31e49314480084731c46034450284401c4001c3f01c439303e0284231c3c01c42334410283a0103e328390103392c4062a3f6203e31e3d3143c0293b0123a0083901c380283701c36030340103501c3301035028340283302832c4231c4130c402f6292e3292d3282c0322b0292a0282901e2801d2701c2601226c3906c38259362492c2362a2231d2131410036040352002a1f01d1e01c1d00e1600805c381c9361b92c1a62a193351831d1731416036090351502a1401d1301c120111100e100080fc380e9360d6290c6200b3290a31e09314080290701d0601205011040080305f0205e0105d0001f,35,0x1215020540015048500c140205002140c01c08070081c00070c0142c050201402050c00812020300830150b0540c150085430140b05000140b01c12070301c12050301400050b0080802008080002,0x1fc007f0000000000000f0e038fe0003c0003c3c071c007f801f80000e000f,0x23266823565688a2000408a080a424c144404001046600320f0337302417⟩
def c93 : List (Nat × List Nat × Nat × Nat) := [cutFact d63,cutFact d50,cutFact d13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r93At0 : treeBlock 0 128 (checkRoot d93 c93) = true := by decide +kernel
theorem r93 : treeBlock 0 128 (checkRoot d93 c93) = true := r93At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n93At0 : treeBlock 0 32 (checkNode d93 c93) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n93At32 : treeBlock 32 32 (checkNode d93 c93) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n93At64 : treeBlock 64 32 (checkNode d93 c93) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n93At96 : treeBlock 96 32 (checkNode d93 c93) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n93At128 : treeBlock 128 5 (checkNode d93 c93) = true := by decide +kernel
theorem n93 : treeBlock 0 133 (checkNode d93 c93) = true := (@treeBlock_merge 0 64 69 (checkNode d93 c93) (@treeBlock_merge 0 32 32 (checkNode d93 c93) n93At0 n93At32) (@treeBlock_merge 64 32 37 (checkNode d93 c93) n93At64 (@treeBlock_merge 96 32 5 (checkNode d93 c93) n93At96 n93At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b93 : Lower d93.mask d93.roots (resultWord d93) (d93.fuel+1) :=
  certificateLower d93 c93 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b13) b50) b63) (by decide +kernel) r93 n93

def d94 : SearchCertificate := ⟨24140823,[23, 23552, 1049601, 2099202, 4198404, 16793616, 24117248],5,0,1,1,1,1,0x0,0x0,0x0,36,0x70540815000541c140205002140c030080c00830000c0c02c2c0b0202c000b0c0282c0a02028020a0c0081c020c0542c150085430140b05000140b0301c0c0702c020b07028000a0b0080802008080002,0xfc000fc0000000000003c03030fe03c0e0c01c03c1c3003ffc03f000003000f,0x2332da08db2ab91a4001104a080480420422044004119000101a06dccc2457⟩
def c94 : List (Nat × List Nat × Nat × Nat) := [cutFact d64,cutFact d51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r94At0 : treeBlock 0 128 (checkRoot d94 c94) = true := by decide +kernel
theorem r94 : treeBlock 0 128 (checkRoot d94 c94) = true := r94At0
theorem n94 : treeBlock 0 0 (checkNode d94 c94) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b94 : Lower d94.mask d94.roots (resultWord d94) (d94.fuel+1) :=
  certificateLower d94 c94 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b51) b64) (by decide +kernel) r94 n94

def d95 : SearchCertificate := ⟨24870935,[23, 753664, 1081345, 2162690, 4325380, 17301520, 24117248],5,52,6,12,10,4,0x1ca004280288cca1b9346a4d1902864c71662854ca1431c50041400c4c0a0c010300a0b334280a0a934240a0901c264d08c401ccd073281c0c070281c070701c1a4d05630140705318100d043340cca030340ccd02334041e80079001d80075001b8006d0017c005e00174003b000dc002f0007c0,0x3e0f83e0f83e0f83e0f83e0f47c1ec792e4390e4381dc770dc370dc352d0731c8711bcaf0b86d1b06849c6709c2709c2709c252906227cde16197150d223cce13440d,0xcc073201ccc073301cc8043101cc40a2f028b8072d010c00930328be4d2e934b40a2b01cb0c72b628a8ca2931c9c0a280109c03260289404240288ccd22028864d200287c071e93477101c3346cca1a030640a1801c5c0716934558c1401c4cc61203444cd103283c0d0e33434cd0c07a2c1e4a076241d4806e1c1b4605f14178405d0c0ec2037040bc001f,32,0x9854221502054001509850221408050081400850300f0b03c080f0083c30020980820020c0542c150805402150c0502c1400050260f0883c200f0003c2c02088080802008080002,0xff80fe00000000000007001ff000f0000ff80fe0007801e00007001f,0x64cc10a9568904442044980289304210000221ce0321c831981227⟩
def c95 : List (Nat × List Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r95At0 : treeBlock 0 128 (checkRoot d95 c95) = true := by decide +kernel
theorem r95 : treeBlock 0 128 (checkRoot d95 c95) = true := r95At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n95At0 : treeBlock 0 32 (checkNode d95 c95) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n95At32 : treeBlock 32 20 (checkNode d95 c95) = true := by decide +kernel
theorem n95 : treeBlock 0 52 (checkNode d95 c95) = true := (@treeBlock_merge 0 32 20 (checkNode d95 c95) n95At0 n95At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95 : Lower d95.mask d95.roots (resultWord d95) (d95.fuel+1) :=
  certificateLower d95 c95 (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) (by decide +kernel) r95 n95

def d96 : SearchCertificate := ⟨30409661,[29, 928, 1048609, 4194436, 8388872, 16777744, 30408704],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d0601205011040080305f0205e0105d0001f,35,0x12170205c00170485010140205006140c01c08070181c00070c0142c050201406050c00812020400830170b05c10170185c30140b05000140b01c12070401c12050401400050b0080802018080002,0x1fc007f0000000000070001e00001e1c071e3c3c071c007f801f80000e000f,0x23266823565688a20521260a2000811410404001046600320f0337302417⟩
def c96 : List (Nat × List Nat × Nat × Nat) := [cutFact d63,cutFact d53,cutFact d13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r96At0 : treeBlock 0 128 (checkRoot d96 c96) = true := by decide +kernel
theorem r96 : treeBlock 0 128 (checkRoot d96 c96) = true := r96At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n96At0 : treeBlock 0 32 (checkNode d96 c96) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n96At32 : treeBlock 32 32 (checkNode d96 c96) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n96At64 : treeBlock 64 32 (checkNode d96 c96) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n96At96 : treeBlock 96 32 (checkNode d96 c96) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n96At128 : treeBlock 128 5 (checkNode d96 c96) = true := by decide +kernel
theorem n96 : treeBlock 0 133 (checkNode d96 c96) = true := (@treeBlock_merge 0 64 69 (checkNode d96 c96) (@treeBlock_merge 0 32 32 (checkNode d96 c96) n96At0 n96At32) (@treeBlock_merge 64 32 37 (checkNode d96 c96) n96At64 (@treeBlock_merge 96 32 5 (checkNode d96 c96) n96At96 n96At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b96 : Lower d96.mask d96.roots (resultWord d96) (d96.fuel+1) :=
  certificateLower d96 c96 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b13) b53) b63) (by decide +kernel) r96 n96

def d97 : SearchCertificate := ⟨30438429,[29, 29696, 1049601, 4198404, 8396808, 16793616, 30408704],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d0601205011040080305f0205e0105d0001f,35,0x1c170205c0017070501a140205006140c030080c01830000c0c0282c0a02028060a0c0081c020680830170b05c1a170185c30140b05000140b0301c0c068301c0a06828000a0b0080802018080002,0x1fc007f0000000000070001e00001e1c071e3c3c071c007f801f80000e000f,0x23266823565688a20521260a2000811410404001046600320f0337302417⟩
def c97 : List (Nat × List Nat × Nat × Nat) := [cutFact d64,cutFact d54,cutFact d14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r97At0 : treeBlock 0 128 (checkRoot d97 c97) = true := by decide +kernel
theorem r97 : treeBlock 0 128 (checkRoot d97 c97) = true := r97At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At0 : treeBlock 0 32 (checkNode d97 c97) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At32 : treeBlock 32 32 (checkNode d97 c97) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At64 : treeBlock 64 32 (checkNode d97 c97) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At96 : treeBlock 96 32 (checkNode d97 c97) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n97At128 : treeBlock 128 5 (checkNode d97 c97) = true := by decide +kernel
theorem n97 : treeBlock 0 133 (checkNode d97 c97) = true := (@treeBlock_merge 0 64 69 (checkNode d97 c97) (@treeBlock_merge 0 32 32 (checkNode d97 c97) n97At0 n97At32) (@treeBlock_merge 64 32 37 (checkNode d97 c97) n97At64 (@treeBlock_merge 96 32 5 (checkNode d97 c97) n97At96 n97At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b97 : Lower d97.mask d97.roots (resultWord d97) (d97.fuel+1) :=
  certificateLower d97 c97 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b14) b54) b64) (by decide +kernel) r97 n97

def d98 : SearchCertificate := ⟨31488960,[960, 30720, 2099264, 4198528, 8397056, 16794112, 31457280],6,133,8,12,12,4,0x31c8001c803287c3287a3346662662634606345f6345e0285e6345d0285d6345b6345a63459634579305363453634523284f0184e6204c01c4701c4532844c3c30940309402f6362e6352e6342e02a2e9402d6362c6352c6342c9402b3342b0342b01c2b0102b9402a6342a3342a0342a94029034296362863528634283292802928334273242792c2692d206202032a2031420008206281f3281e0341e0281e01c1e9301c33419028186201532a15314150291501e150081562814028130281201c120301103408034070340694204941049400463504335043340403504034040260401e0401d0401c04c39036360362903620033290331403029030280301e0300e0363602629026200233502329023140203602029020280201e020110200e02008029350192c0163501620013350131e01314010350101d0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e30e12df2de1dd1dc1db1da1da0da0da0da0da0da0da0da0da0da0da0da0da0d91d72d43d40d31d03ce2cd1cd0cd0ca3c64c33c12bf2bd2ba3b91b72b61b51b41b40b40b22b02af1ae1ad1ab2a92a90a81a80a80a80a62a51a50a41a31a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a30a039c492a8e48a48468227d57857447226d56946726616516416316305c75b15745615425315125014e24e04d14584414314124014004004004003f13f03f03d23c13b13a13a02dd1fe10f04c004,0x8431c8301c8101c820108101c8201c823288101c813287401c780287701c710287201c6f0107e0187e0268001e7601280334703247501c7f6267831d7101d7e3287d0287c01c7a0107e634790287b0107d634790287c6347b0287a634790287862877328760287863474930776347663475028756347331d7201d7493073634726347163470328713286f0286f634700186f6206e0286d0106e01c6d01c6c32868328630285501c6733462034600245401c6a62969329663286003264029610285b01e5701d5301c4e0126bc3c6a9405a0345901c69940500345101c4d0106863667635666346502a5f01a58012649405601c6363662635616345a32950029609405f3345e0345d01c5c0105b9405a6345933458034579405603455636546355363452329510294e940503344f3244d0344e92c4b01c480284a01c4700c4901c4d92d3492c4c6204b32a4831d4a31449008486284732846034450284401c3f01c439303a0283e01c423283d02842334410283b01c390103392c406203f32a3a31d3e3143d0293c01e3b0083a62839028380283701c36030340103501c330103503434034330343294231941309402f6352e3352d3342c0352b0342a0262901e2801d2701c2601226c3906c3825636246292362022329213141003604035200291f0281e01e1d00e1600805c381c6361b6291a620193351832917314160360903515029140281301e120111100e100080f9350e92c0d6350c6200b3350a31e09314080350701d0601205011040080305f0205e0105d0001f,35,0x1c170485c0c17070541a150485410150c030120c040300c0c0c02c2c0b0482c100b0c01c1c070681c30170b05c1a170405c30150b0540c150b0301c0c068301c0b0682c0c0b0b01c12070401c0c07,0x1fc007f0000000000070001e00001e1c071e3c3c071c007f801f80000e000f,0x23266823565688a20521260a2000811410404001046600320f0337302417⟩
def c98 : List (Nat × List Nat × Nat × Nat) := [cutFact d66,cutFact d59,cutFact d18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r98At0 : treeBlock 0 128 (checkRoot d98 c98) = true := by decide +kernel
theorem r98 : treeBlock 0 128 (checkRoot d98 c98) = true := r98At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n98At0 : treeBlock 0 32 (checkNode d98 c98) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n98At32 : treeBlock 32 32 (checkNode d98 c98) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n98At64 : treeBlock 64 32 (checkNode d98 c98) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n98At96 : treeBlock 96 32 (checkNode d98 c98) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n98At128 : treeBlock 128 5 (checkNode d98 c98) = true := by decide +kernel
theorem n98 : treeBlock 0 133 (checkNode d98 c98) = true := (@treeBlock_merge 0 64 69 (checkNode d98 c98) (@treeBlock_merge 0 32 32 (checkNode d98 c98) n98At0 n98At32) (@treeBlock_merge 64 32 37 (checkNode d98 c98) n98At64 (@treeBlock_merge 96 32 5 (checkNode d98 c98) n98At96 n98At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b98 : Lower d98.mask d98.roots (resultWord d98) (d98.fuel+1) :=
  certificateLower d98 c98 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b18) b59) b66) (by decide +kernel) r98 n98

def d99 : SearchCertificate := ⟨32471040,[30720, 983040, 2164736, 4329472, 8658944, 17317888, 31457280],6,133,8,12,12,4,0x3287b3287a028790107963468634670186102a59634570345701c570105731a556345431c5401c5401c5332a52011523284a0104a63045334443284401c42336320243194030340303283031c309402d6282d3282d3282c6362b31d2b6402a01c2a0102a940293282931c29636286342831d280262801d2801c2801228011280102801c2092c1c6201c9341b3341a3281a0101a33019334186341693c1564015634150281532814030123341092c0d62a0d6200d31e0d3140d3280c3340b3280b3300a32809328080280801c0594204940046290433204329043280431e0431d0431c0403604035040340492c036360362a033350331d033140301d03011039350292c02636026340262a023310231d023140203602029020090200802c380193601629016200133601329013280131d0131a01314010350101e0101201011010080105f0005e0005d0001f00,0xe30e30e30e30e21e11e10e10df2de1dd1dc1da2da0da0da0da0da0da0da0da0da0da0da0da0d82d71d43d22d02ce2cd1cc1ca2c91c81c62c51c50c50c50c50c50c23bf3bd2b94b81b53b23b11af2af0af0af0af0ae1ae0ad1ab2ab0aa1a91a81a62a42a40a31a30a30a30a30a30a30a30a30a30a30a30a30a30a309f49969549058e28958548327e57a47736da6d06c16c06c06c06c06a26916816716706075f15b45a15915905725345215114f24e14c24b14a14284113f23e13d13b23b03b03a12dd21c13e04f004,0x8401c8301c840288301084328843288332882028810106f6307d01c7e31c803347f31c7c028806347b028806347a0287f634790287702876028750287e018740287301c720287e0187c0186e0346d028730107d02a7c01a770127601c750107c6347b0347a01c79010740106e32a7831a76011776347631c7501c7401c7332a720117131c7031c71328700106d0086f6346e01c6f6306d01c6e3346d3286c01c45340443346131c590286b336693266531e5f02a5c02958028643286331c570346a0246994068340673286631c560346231c55034456366431d5e02a5b02954028659406462863328530346232852034616366031d5d02a5a029510285f640560245e01c5d0105c9405b3285a31c59636586345731d43036560265501d5401c5301252011510104202833034500105001c4d6344e6344f92c4d6294e620483144701d44009420084d934496284c3344b3284a010493304833447634430084693c456404463443028423283f3283e334410303501c403343b31c3e6343a31c3f92c3e62a3d6203c31e3b3143602934012330083a3283933438328373303632835328340283301c329423194030629143422f3322e3292d3282c31e2b31d2a31c29036280352703406c382692c256362462a233352231d2131413036040352001d1f0111600805c381e9351d92c1c6361b6341a62a193311831d17314160360903515029140091300812c3811936106290f6200e3360d3290c3280b31d0a31a09314080350701e0601205011040080305f0205e0105d0001f,35,0x26170885c20170705c2615088541c150685430120b0481c120c030260c08030300b0b02c260b0882c30170b05c1a170c0542c15080542612088482012068482c0c088301c0c06830200b0702c1a0b,0x1fe007e0000000000078701c780001c000f01e078e01c038003c0000fe007f,0x1a66c1026aea92090080040894441524c0400802413b033079209900409b⟩
def c99 : List (Nat × List Nat × Nat × Nat) := [cutFact d67,cutFact d62,cutFact d21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r99At0 : treeBlock 0 128 (checkRoot d99 c99) = true := by decide +kernel
theorem r99 : treeBlock 0 128 (checkRoot d99 c99) = true := r99At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n99At0 : treeBlock 0 32 (checkNode d99 c99) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n99At32 : treeBlock 32 32 (checkNode d99 c99) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n99At64 : treeBlock 64 32 (checkNode d99 c99) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n99At96 : treeBlock 96 32 (checkNode d99 c99) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n99At128 : treeBlock 128 5 (checkNode d99 c99) = true := by decide +kernel
theorem n99 : treeBlock 0 133 (checkNode d99 c99) = true := (@treeBlock_merge 0 64 69 (checkNode d99 c99) (@treeBlock_merge 0 32 32 (checkNode d99 c99) n99At0 n99At32) (@treeBlock_merge 64 32 37 (checkNode d99 c99) n99At64 (@treeBlock_merge 96 32 5 (checkNode d99 c99) n99At96 n99At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b99 : Lower d99.mask d99.roots (resultWord d99) (d99.fuel+1) :=
  certificateLower d99 c99 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b21) b62) b67) (by decide +kernel) r99 n99

def d100 : SearchCertificate := ⟨1047583,[31, 31744, 33793, 67586, 135172, 270344, 540688, 1015808],7,0,1,1,1,1,0x0,0x0,0x0,52,0x84800120703c1a0f0203c060f0083c260c08030080c01830020c00030260b0882c080b0182c000b09828220a08028080a01828020a098082002070081a02098482212080481a1201848260f0883c200f0003c220c070301a0c0802c1c0b0682c020b070281a0a000282202020080602008080002,0xfe00000ff80000000000000000c000000f8000001f800f00701f0007c00000f003e003f00780e001ffff0007fe0000000f00001f,0x18638ce74810294524a842488142082118124400021004240108290094210902400840000802130000031036c0ce79c7008812f⟩
def c100 : List (Nat × List Nat × Nat × Nat) := [cutFact d75,cutFact d79]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r100At0 : treeBlock 0 256 (checkRoot d100 c100) = true := by decide +kernel
theorem r100 : treeBlock 0 256 (checkRoot d100 c100) = true := r100At0
theorem n100 : treeBlock 0 0 (checkNode d100 c100) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b100 : Lower d100.mask d100.roots (resultWord d100) (d100.fuel+1) :=
  certificateLower d100 c100 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b79) b75) (by decide +kernel) r100 n100

def d101 : SearchCertificate := ⟨7576807,[7, 224, 7168, 229376, 1082401, 2164802, 4329604, 7340032],7,0,1,1,1,1,0x0,0x0,0x0,52,0x885020140305002140b03c0c0f0083c200c03030020c000302c0b0882c000b0b028220a080280c0a0082820070081c00070b0142205080140205080080c020b05420150305402150b05000140883c200f0003c2c0c08830200b0302c020b000282c070881c0c070301400050b0082202008080002,0xf000000fc000001e01c30061cf001c000f01c00fe03e3c0f82300e0000003800001ffe00007e0000001fc0001f0000000300000f,0x812020884108881b0308a618c77c0f8f711c620024040048211c10991a4330840000000000000248040120086012642c4148613⟩
def c101 : List (Nat × List Nat × Nat × Nat) := [cutFact d81,cutFact d80]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r101At0 : treeBlock 0 256 (checkRoot d101 c101) = true := by decide +kernel
theorem r101 : treeBlock 0 256 (checkRoot d101 c101) = true := r101At0
theorem n101 : treeBlock 0 0 (checkNode d101 c101) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b101 : Lower d101.mask d101.roots (resultWord d101) (d101.fuel+1) :=
  certificateLower d101 c101 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b80) b81) (by decide +kernel) r101 n101

def d102 : SearchCertificate := ⟨11906411,[11, 352, 11264, 360448, 1082401, 2164802, 8659208, 11534336],6,8,4,12,6,2,0x6346940363436342934106f005f003f0,0x2485d71c591343,0x762876346940563446343934206f105f003f,52,0x68541015018540015080501a14040500c14018500214030480212000481a0f0403c0c0f0183c020f0402c060b0002c200a040280c0a01828020a080141a050181402050685c10170185c201503054021500050201206848101201848200f0003c200b0682c0c0b0082c1a0a000281005030140005,0xffc00003f80000038000387800f0003800701e00fc7c7fc0861f003fc00007e0000003fc0001f80000003c000070000000000000,0xe686b29b838940971456474562100808000820908000420445008404001202090432323012104630d8d8cc98a29⟩
def c102 : List (Nat × List Nat × Nat × Nat) := [cutFact d73]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r102At0 : treeBlock 0 256 (checkRoot d102 c102) = true := by decide +kernel
theorem r102 : treeBlock 0 256 (checkRoot d102 c102) = true := r102At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n102At0 : treeBlock 0 8 (checkNode d102 c102) = true := by decide +kernel
theorem n102 : treeBlock 0 8 (checkNode d102 c102) = true := n102At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b102 : Lower d102.mask d102.roots (resultWord d102) (d102.fuel+1) :=
  certificateLower d102 c102 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b73) (by decide +kernel) r102 n102

def d103 : SearchCertificate := ⟨15153614,[14, 448, 14336, 458752, 2164802, 4329604, 8659208, 14680064],7,0,1,1,1,1,0x0,0x0,0x0,52,0x88541a150405406150b0480c1200848200c040300c0c01830020c0b02c220b0402c060b0801c1a070181c0207080081a02040080c020b05c1a170405c06170b0542015030540215088482012068481012018482c0c088301a0c0802c1a0b0302c020b0b01c22070401c0c070b0082202018080202,0xf00000ff000000e0000f0f800001f0ff00070fff00f000f00f000e000000f800001ff000007f000000f000000f000000f000000f,0x80800880408870a3667039422880c0088860cc0750990740b1181048804c2844400044402140024c20322102301231301108103⟩
def c103 : List (Nat × List Nat × Nat × Nat) := [cutFact d87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r103At0 : treeBlock 0 256 (checkRoot d103 c103) = true := by decide +kernel
theorem r103 : treeBlock 0 256 (checkRoot d103 c103) = true := r103At0
theorem n103 : treeBlock 0 0 (checkNode d103 c103) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b103 : Lower d103.mask d103.roots (resultWord d103) (d103.fuel+1) :=
  certificateLower d103 c103 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b87) (by decide +kernel) r103 n103

def d104 : SearchCertificate := ⟨32538592,[992, 31744, 1049632, 2099264, 4198528, 8397056, 16794112, 32505856],7,0,1,1,1,1,0x0,0x0,0x0,52,0x68541215040541c14068501214040500c140c030120c040300c0c0c02c2c0b0482c100b0c0282c0a04828100a0302830070701c1a070c0142c05070141a050c05c2c170685c10170c0542c150305430140b0502c0c070301a0c0702c1a0b0302c1c0a068282c070481c10070301c1205040140c05,0xff00000ff800000000000000000000000f0000000f0070007078e00f0000e0e001f00f8f01818700fff80007f80000007f00007f,0x8cc4ccdc04054caa6a892924aa21111301492000440444c040011008002020900000000000009800033203d80677338012023f⟩
def c104 : List (Nat × List Nat × Nat × Nat) := [cutFact d89,cutFact d98]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r104At0 : treeBlock 0 256 (checkRoot d104 c104) = true := by decide +kernel
theorem r104 : treeBlock 0 256 (checkRoot d104 c104) = true := r104At0
theorem n104 : treeBlock 0 0 (checkNode d104 c104) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b104 : Lower d104.mask d104.roots (resultWord d104) (d104.fuel+1) :=
  certificateLower d104 c104 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b98) b89) (by decide +kernel) r104 n104

def d105 : SearchCertificate := ⟨33521695,[31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856],6,0,1,1,1,1,0x0,0x0,0x0,52,0x805c08170085c00170985422150205406150005426140885020140205006140085030120b04808120084800120c03c2c0f0203c060f0083c30020980820020c05c2c170185c30150b05420150085430140b05000140984822120804806120983c220f0803c000f0b0082202020080602008080002,0xfffe000ffc0000000000000000f001f00e03c00000000700003f0f800001e0000007e0f801c3c00001ff8003fc0000000700003f,0x18c4d980204a494a691220801040102004040420840489130a01220906088210801000040418c70003043b90738e73822444f⟩
def c105 : List (Nat × List Nat × Nat × Nat) := [cutFact d90,cutFact d95]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r105At0 : treeBlock 0 256 (checkRoot d105 c105) = true := by decide +kernel
theorem r105 : treeBlock 0 256 (checkRoot d105 c105) = true := r105At0
theorem n105 : treeBlock 0 0 (checkNode d105 c105) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b105 : Lower d105.mask d105.roots (resultWord d105) (d105.fuel+1) :=
  certificateLower d105 c105 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b95) b90) (by decide +kernel) r105 n105

def d106 : SearchCertificate := ⟨33553408,[31744, 1015808, 1082368, 2164736, 4329472, 8658944, 17317888, 32505856],7,0,1,1,1,1,0x0,0x0,0x0,52,0x98542215070541a15098502214080501c140685030120b0481c120c03c2c0f0703c1a0f0c030260c08030300b0b02c260b0882c300a0b028260a08828200a0c05c2c170685c30150b05420150c0502c14098482212080481a120983c220f0803c2c0c088301c0c06830200b0702c1a0b070281a0a,0xff80000ff000000000000000000070000e0f0000000e000001e0f0001e01c001c0f8f01f030e03007f00000fe000000fff0001ff,0x6c998db0100a95ad5492884a108100020102544240aa49458002002010422100000000000000ce0066704ee90319300020106f⟩
def c106 : List (Nat × List Nat × Nat × Nat) := [cutFact d92,cutFact d99]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r106At0 : treeBlock 0 256 (checkRoot d106 c106) = true := by decide +kernel
theorem r106 : treeBlock 0 256 (checkRoot d106 c106) = true := r106At0
theorem n106 : treeBlock 0 0 (checkNode d106 c106) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b106 : Lower d106.mask d106.roots (resultWord d106) (d106.fuel+1) :=
  certificateLower d106 c106 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b99) b92) (by decide +kernel) r106 n106

def d107 : SearchCertificate := ⟨507375,[15, 480, 15360, 33825, 67650, 135300, 270600, 491520],7,0,1,1,1,1,0x0,0x0,0x0,52,0x830000c0882c100b0182c000b08828200a040280c0a01828020a0801c1a070181c02070001c2205080141a05018140205080081a02040080c0208848201206848101201848220f0803c000f088301a0c0802c1a0b0302c020b06828000a0881c10070301c1005030140005088080602008080002,0x3fc00000000003e00000c00f83c03038f3c0000000f00003f07c01c0c70fff000003fc00000ffc00003f0000003c00000f,0x23086231a820818a6198e149442200402120208815926508b0a24400800040411000411081480010c000c4021e0cc338c0241417⟩
def c107 : List (Nat × List Nat × Nat × Nat) := [cutFact d75,cutFact d76]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r107At0 : treeBlock 0 256 (checkRoot d107 c107) = true := by decide +kernel
theorem r107 : treeBlock 0 256 (checkRoot d107 c107) = true := r107At0
theorem n107 : treeBlock 0 0 (checkNode d107 c107) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b107 : Lower d107.mask d107.roots (resultWord d107) (d107.fuel+1) :=
  certificateLower d107 c107 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b76) b75) (by decide +kernel) r107 n107

def d108 : SearchCertificate := ⟨15744495,[15, 480, 15360, 1049633, 2099266, 4198532, 8397064, 15728640],7,0,1,1,1,1,0x0,0x0,0x0,52,0x850100c03030060c00830000c0b02c100b0182c000b0b028100a03028060a008281a070181c02070001c2c05068140605008141a02040080c020b05c1a170405c06170b0540c15008542c14000502c0c068301a0b0302c020b06828000a0b01c10070301c10050301400050b0080602008080002,0x8000003fe00000000003c000007c01e1c01838f03c0000387000803e1e0060c707ffe00001fc000001fe00003f0000001c00000f,0x22010225020851958d9c0c9440220102250208a80a4241830a20440200020411000109100c800611800c9021e09cc6e604a1417⟩
def c108 : List (Nat × List Nat × Nat × Nat) := [cutFact d80,cutFact d89,cutFact d53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r108At0 : treeBlock 0 256 (checkRoot d108 c108) = true := by decide +kernel
theorem r108 : treeBlock 0 256 (checkRoot d108 c108) = true := r108At0
theorem n108 : treeBlock 0 0 (checkNode d108 c108) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b108 : Lower d108.mask d108.roots (resultWord d108) (d108.fuel+1) :=
  certificateLower d108 c108 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b53) b89) b80) (by decide +kernel) r108 n108

def d109 : SearchCertificate := ⟨16220655,[15, 480, 491520, 1081377, 2162754, 4325508, 8651016, 15728640],8,1081,11,13,16,5,0x18e43200843231442718e42700e42731442618e42619242518e41d19441219a40931440731440501b3e63203e549a3de3143de0143de3183dd3193da01b3da3203d93143ce3143c73143c64963c43153c418a3c40153c401a3c101a3ba31a3ad0143ac31a3a631a3a44963a231a3a019a39f31a39e01439e19a367194b6218a36219a36149a35a32035932035732034f01a34f49a34732034749a33b32033b1943303143293143260143261942f31942f001a2e80142e718a2df01a2de0042dc4962cb31a2c84962c700f2c731a2be31a2bc1a12aa4a62a86202a21a12a01a029e4a629d62629c49829c1a12984a62974a629631b2954a0a944a02940152944a02930142931a028f62028e1a028e62028d49f28b1a128b4a62894a0a874a02870152870082874a02861a12844a628331027c49a27449a27361c27149b27131027119b2711a026e19426902026761c26449b26431026419b26401b26431026301a26331026201aa62014a6200426219a25e31025c194a5c18a25c01aa5c014a5c00425c31a25949a25261c24e4a024c32024b61c24a49b24a31024a194a4a18a24a4a024919a24902024961c24761c2434a02413202404a023f19a23f4a023e19a23e31aa3d31a23d31023d194a3d18a23d00923d62022d61c22931b22919b2294a02283102273102266202251a022501a22501a22232021f18e21f19421e6202191a021901a21901a21631aa1331021318a21332021201a21119a21001a21019a20a49a20931520831020131020018ea0018a20031a1fa19a1f93101f519a1f418a1f33101f261c1ee4961ee3149ee49a1eb61c1e731b1e761c1e63201e44a01e261c1e149b1e131a9e03201df31a9dd3101dd3201dc19a1dc19a9db18a1db31a9da3101da0141da00f1da31a1d74a61d54a01d331a1cf49a1ce6201c64a61c60201c64a61c30201c361c1c13101c119b1c13201bf3101bf1a01bf31a9be3109be3101be6201bb4a61b83201b43101b44961b331a9b33109b33101b31951b300e1b218e1b11a01ae6201ad1a01ad4a61aa3201a83101a831a9a73109a73101a719a19c19499b49619849a19731b19449619331519331419319499318a19318e98c49618b61c18649b18631498631018619b18619498618a18601b18631a18519a18449618031498049a17d61c17931b17949617649a17561c17231b17231517161c17032016e31416131a15c32015961c15449615431015419b1544a01521a01521a015132014d1a014d00814d1a014c4a014649a94549614531014519a94518a1451941440081440081434a013f31413f18e13718f13631492b31492918f1291a012219412161c11c49611c31b11c31011c19b11c19511c18f11c01b11c19411b18e11a49611931011919511918f11901a91900e91900411918a11419511301511231091131011118f91118a11101491100f91100991100411131a10e31490661c10531010532010261c10019b1004a00ff4a00fd31a8fc4960fb3158fb3108fb3100fb1958fb18f8fb18a0fb31a8fa49a8f91950f901a0f961c0f819b0f84a00f74a00f531a8f431a8f318a0f349a8f21950f249a8f11950f10150f14960e83200de31a8dd3200d76200d649b0d53140ce3140cd3270c43260c162c0c04a60bf7a60be3260be7a60bd6268bc6260bc3260bc19b0bc19a0bc18e0bc7a60bb4a60bb1a00bb1940bb6268ba6260ba3260ba1a00ba19b0ba0150ba6260b919a0b96268b86260b84a10b819b0b819a0b80140b800e0b87a60b74a60b73260b71a00b71940b718e0b76268b66260b61a00b619b0b618e0b60200b600e0b66268b56260b519b0b519a0b501a0b54960b34960b200e0b14960b000e0b04960af31a8af3100af00f0af7a20ad6210ad4960ad3210ad1a10ad4960ac1a00ac4960ab1a08ab19a8ab18a0ab61c0aa4960aa31b0aa19b0aa1a60a900e0a90080a94960a81a00a800e0a80080a84960a731a8a73100a718f0a700f0a70080a77a20a64a10a63210a67a20a46260a37a60a27a20a16210a14960a13210a13150a11a10a14a08a04a00a04960a031a8a03100a01a00a000f0a04a089f4a009f49609f31509f4a089e4a009e49609e31a89e31009e18f09e00f09e00809e7a209d4a109d32109d62609a1a009a49a8994960997a60984a00984a08974960973150977a60964a60963260963140967a60953260951a009562009449609432009419a09401509461c0934a089349609331b09331509319509301b0930150937a60923260921a00920140924a089149a89149609131a89131009119a09119509101509100f09131a88d31a08d49608c31a88c31008c18f08c31088b31008b31a88731a08749688649608631588631088631008619508618f08649a88549608531a88531008519508518f08531488431088431008419488418f88418a08400908461c88361c08349b88331b0837a20826210823210824a08816260804a60804a007f62007e32087e31a87e31a07e31007e31a87d31487d31087d31007d19487d18f87d18a07d00907d7a207c4a107c32107c62c0790260796260783200787a207762107749a8774960773210777a60764a00767a60754a60754960753260754a08744968744960744a08734968734960733200733150731950731940737a607232607231407261c0714a087149687149607131b07131507119507119407101b0710150717a60703260700200700140704a086f49a86f49686f49606f19506f19406f01506f31a86b31a06b31086a31006a18f06a49a86949606931a86931006918f06918e06961c86561c06549b06531b86531486531086531006519b06531a86431a06449606331586331086331006319506318f06349a86249606231a8623100621a006219506218f06261c86161c06149b86131b0617a20606210603210604a085f62605e4a605e4a005d61c85c61c05c49b05c31b85c31485c31085c31005c19b05c62005b32085b31a85b31a05b61c0537a205161c0514a105149b0513210514a605049a05062604f4a604f49a04f32604f62084e61c04e49b04e32084e31004e4a604d32604d31a04d18e04d62084c61c04c49604c32004c31b04c19b04c01504c4a604b32604b18e04b01a04b01404b62084a61c04a49604a31b04a31504a19b04a18e04a01b04a01504a62084961c04949b04919b04901b04931504531404561c04449604431b04431504419504419404449684349604331584331004319504300f04361c03f49b83f49683f49603f31b03f31503f19b03f31503e31403e49683d49603d31503d19a83d19583d18a03d61c03c49603c31b03c31503c1a003c19b03c19503c00803c49683b49603b31583b31003b19503b18f03b00f03b00803b7a203a4a103a32103a6260394a083749603761c03649b83649683649603631b03631503619b0364a083531503531403549a83449683449603431583431003419a03419503400f03449a83349683349603331583331003319503318f03300f03361c03161c02f61c02e32082e31002e18f02e61c02d19b02d19a02d4a08294a002949682849602831502862082761c0274a08274960273150273140274a08234a002361c0224a082249602231502249682149602149b01c49a01c7a201b61c01b49b01b49a01b32101b31b01b61c81a61c01a49b01a31b81a31001a18f01a92c0197ac8197ac01962c0194ac01932601932101932001931a0193140191a60191a001919a01919401902601902001901a01901401961c01819401802001801b01801a01801401861c01732601719401718e01702001701b01701a0170140177a601662681662601661c01649b01632601619401618e0160140167a601562681562081561c0154a601549b01532001531b01519b01519a01502001501b01501401549a81449681449601431501401501401401449a81349681349601331501301a01301501300e0136200124a081249a81249681249601231501200e0127a601162681162081161c81161c0114a601149b01131b01131a0111a001119b01102001101b01101401149a81049681049601031501001a01001501049a80f49680f49600f32000f31500f01a00f01500f62000e4a080e49a80e49680e49600e32000e31500e31a00d19400d19400c19400b18e00a7a68097a20096260096210094a60094a10093210093140091a100919a00902100901a00901400961c80861c00849b00831b00801b00801400861c80761c00749b00732000731b00718e00701b00701400762080661c80661c00649b00632000631b0061940060140067a200532600532100532000531400519400562080461c80461c00449b00432000431b00462080361c80361c00349b00331b00331a0031940027a28017a20016210014a100132100131400107f80007f00007e80007d80007b80007b00007a80007980007780007700007680007580006f80006f00006e80006d80005f80005f00005e80005d80003f80003b80003780002f80001f800,0xf320f320f301f2e1f2c1f2a1f281f242f240f240f240f240f240f240f240f202f1c2f182f104f0a3f081f080f061f041f021f020f001f000efe1efe0efe0efe0efe0efc1efa1efa0ef81ef80ef61ef41ef40ef40ef40ef40ef02eec2eec0eea1ee81ee61ee41ee21ee01ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ede1edc1edc0eda1eda0ed81ed80ed80ed61ed60ed41ed40ed21ed01ece1ece0ece0ece0ece0ece0ece0ec45ec02ebe1ebc1eb82eb61eb60eb60eb60eb60eb60eb22eae2eac1ea82ea80ea42ea02ea00ea00e9e1e983e961e922e8e2e8c1e844e840e821e801e800e800e800e800e800e7e1e7c1e7c0e7c0e7c0e7c0e7a1e7a0e7a0e7a0e7a0e781e780e761e722e701e6e1e6c1e663e641e602e5c2e582e542e540e4c4e4c0e482e461e422e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e420e3e2e3c1e382e361e360e360e322e301e2c2e2a1e2a0e281e280e280e280e223e185e123e101e0e1e0e0e0e0e0e0e0e0e0e0e0e0e0c1e082e080e080e080e080e080e080e061e022e020e020e020e020e020e020e020e020e020e020e001dfc2dfc0dfc0dfc0dfc0dfa1df81df80df80df42df21df01df00df00df00dec2dec0dec0de82de80de80de42de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de40de21de01de00ddc2dda1dda0dda0dd62dd60dd41dd40dd40dd21dd20dd20dd20dd20dd20dd20dd01dce1dcc1dcc0dcc0dcc0dcc0dcc0dcc0dc82dc42dc21dc20dc01dc00dc00dc00dc00dc00dc00dc00dc00dbe1dbe0dba2dba0dba0dba0dba0db81db61db60db41db02dac2dac0dac0dac0da82da80da80da80da61da41da21da01da00da00da00da00da00da00da00da00da00d965d922d885d880d842d821d801d7c2d782d780d742d740d721d701d700d700d6e1d6a2d643d621d601d5c2d582d542d521d4e2d464d422d3e2d3a2d343d302d2c2d2c0d282d261d222d201d1c2d144d140d102d0e1d064d041d021d001cfe1cfe0cfe0cfe0cfe0cfe0cfc1cfa1cfa0cfa0cfa0cfa0cf62cee4cec1ce63ce03cde1cd26cd01cca3cc43cc02cc00cc00cbe1cbc1cba1cb81cb80cb23ca66ca22c9a4c981c942c921c901c900c846c840c821c801c7a3c7a0c7a0c781c742c721c701c700c700c700c684c661c603c5c2c506c4a3c481c442c421c420c401c346c321c2a4c262c203c1a3c0e6c0c1c0a1c081c080c042c040c040c021c020c001bfe1bfe0bfc1bf82bf80bf42bf21bf01bec2be25bdc3bd82bd42bce3bce0bcc1bca1bc81bc61bc22bc01bc00bbe1bbc1bba1bb43bb02bb00bac2baa1ba81b9e5b9c1b9a1b962b941b940b940b921b920b901b8e1b8c1b8a1b8a0b881b861b841b840b802b7a3b7a0b781b780b761b760b741b721b720b720b6c3b682b661b641b621b601b5c2b5a1b524b501b4c2b4a1b462b441b421b3e2b3a2b381b361b360b341b248b221b201b1a3b124b0c3b082b004b000afe1afc1af44af02aee1aea2ae81ae61ae60ae22ade2adc1adc0adc0ad63ad03ace1ac64aba6ab43ab02aaa3aa81a9e5a9e0a983a923a8e2a8c1a882a861a822a7e2a7e0a7c1a7a1a762a6a6a681a661a641a602a5e1a5a2a562a560a522a520a4e2a483a480a461a460a460a460a460a441a440a421a420a401a3e1a3a2a381a2c6a263a241a221a1e2a126a101a100a0e1a0c1a0c0a0c0a0a1a081a042a0219fe29fc19ec89ea19e819e619e229e019da39da09d819d619d419d409d409d029ce19cc19c449c219c209c209be29bc19ba19b819b619b609b609b419b219b209b019ae19ac19ac09a639a609a2299e299c199a199a099819942990298e198a298629841982198019727972096e296c196a19662964195e395c1958295619541952195209501942793e293c193a193a09381934293409321932093209320930192e192c192a192a092a092a092a092a092a0928192239201920091c2918291239101910090c290a1908190238fc38f638f228ee28e838e238d288d018ce18c078be18bc18b828b428b028ae18ac189c889828961890388c288a188818842880287c287a187818742874086e386c186c085e785a28581852384e283e883c1836382688241824081e381a28143810280a380a0808180808080808080808080808080618041804080408040804080218020800180007fe17fc17fa17fa07fa07f817f807f617f417f217f017f007f007f007ee17ec17ea17e817e807e807e807e807e807e807e047d467c677c037b657ac57a06796578e47864778776e57607758474a773e673077265720371a371817161712270a470056f086e846da76d246cc36c446b866ae56a836a04696569036827674766a565a86489640463a362e66226618560a75fe65f265e855d885d045be95b835b615b605b035a845a4259c45963592258a457c7570656275547546753e4536453225285518850884fe54f834ec64e064ce94c454b674aa649a848e647aa4724464745e345a2458144e5448343c6434442e342a24189410440463f673e873dc63d443ce33ca23ba83b243b203b203b203b203b203a8539c639253885376936c535e734e8340733083265314930a5306230412fe32f452e862dc62d442ce32c452b482ac429c828c827c826c8262525c3252524282385228821882123210120e120a220241fc31f631f221f011e651e031d461ce31cc11cc01c631be41ba21ba01b621b411aa51a43198618c6169215c614c813a9120d114610670f870dce0d060c270b470b020ae10ac10aa1090d084607480648058604c6040603e103260019,0x87001c86e01c87031c87002886e02887031c86e01086c33486602886a33486402886662886803486c62886a31c86202886801c86662886431c86203486232486001086001c86002886001c86031c85e01085e01085e01085e01c85e32885a02885801c85a62885c01c85c02885c33485a63485a62885863485862884801c84601c85602885403485601c85401c85402885603685464085293485062884c34084a03484e02884c63084802884603484602884a63284803684664084432884201c84433484001c83e02884432883c01c84462883801083601c83401083e31c84232884002883c01083a01084262883803484062883803483a03483e92c83c62a83a31483802a83602883603483402883403483201c83001083232883263483003483002882a02882a01c82e31c82c01c82801082601082e32882401c82e63482201082c32882401c82c63482201082a92c82831d82631482401282863482201082633482463482202882031c81e01081c01082032881a01082033481e02881a01c81c01c81e32981c31481a33481402881894080e03480a01c81893481232881603480c02880801c80e93481664081002881403481464081262081264081003480c62080e93480c64080862080a93480864080401c8063288063148020128000108063288043288020288046288000288026288000287fe01c7fc01c7fa01c7f40107f80127fe3287fc0287fe3287fc3287fa01c7fa0347f80287f60297f20087f63147f401e7f40347f20087ee01c7f06207ec01e7ea0107f092c7ee3287ee6347ea0347ec92c7ea01e7e831c7e601c7e83287e86347e63287e66347e43347de3287d40347b80287aa01c7dc31c7c20287e23407da3287d00407b60287a801c7e03347c00347be0287bc0347e23347b40287e43427b20287e294c7b001c7ae01c7e03287e0c407da3347cc0407de3427ca0347d802a7dc3347dc3407da94c7c80407d8c4c7d69307c60347ac0287c40347d03347cc0287d29367d43427ca0287c601c7d294c7ce3287d094c7c801c7ce6367c40107cc9417ca9407c802a7c69407c40287c03287bc31c7c23347be31c7c23407c0c407be3407bcc407b63347b40407ba93e7b83427b20347ac01c7b694c7b00407ae0347b49417b29407b002a7ae0107ac9407a83347aa3427a894c7a601c7a66207a06287920347a46347a233479e31c79002879c31c7a493479a34078c01c7a293479a34078a01c79c3407a0c3879e93679c62079a33679401e78601c77a01c79833478202877401c79834078002877201c77e01c77001079632879632879401079404078e34078801c784010792c3879093678e62078c33678a03678601078862078603478462078203578002977e00877a01077c31c77801077601077c33477a62077832977631477403577202977000876e63476e63476a33475432875203476432876c63476231c76031c76c93476ac3876862976662075a01e76034076894075e34075801c76664075c340764c3876293676062075e32975c31475601275a94075833475604074401c754c3874201c74001c744010752c3875062974e62074c31e74801e74201074001075094074a31c74601c73e01074e64073c01074c94074a33473a01c74894074633473a01c74463574263474062073e32973c31473a01273634073432873232872402871601c73862871401c71201c73862872203470e01c738c4072003471c02871a01c71801c70c010736c3873092c73463673233672a02a73094072e64072c32872e62072801e72c62072601e72ac4072834072603472232872403471e02872031c72264072031c71e32871c02871a01c71801c71cc4071a34071803471433470e32871232871603470a01c71032871463571262071031470c01e70801270e64070c03470a33470803470601c70631c70633470493470262a6f601c6fe3347006206fc3287006206fa31e6fe6206fc31d6fa3146f83286f631c6f86346f63346f431d6f03146ee0126f46206f231e6f23346f03146ee6206ea9406e4c386e09366e86346ecc386ea92c6e86296e26206da0286e66346d801c6e69346de6286d601c6dc6286d401c6e4c386e26366e0c386dc6206de6346de6406dc9406dac386d89366d66296d46206d23296ce31d6ca3146c60126d66356d46406d031d6c83146c40126d26356d06206cc31e6c20106ce6406cc3346c00106ca3356c83146c66356c46206c20286c001e6be6346be6346ae3346bc04069603467c0286bc94c6ac0346ba6346ba9406b86406aa3406b66346b86346a83286b69346a63286983286a433469403467a01c6a233469203467801c6a03346b292c69e33468e03467601c6b4c406b294c69c3346b004068c03467401c69a32868a02867201c6ae92c6a43286ae94c6a23286ac0406a86406aac386a86206a63366a031e68201e6a46406a26206a034069e63569c62169a62069862868002867e01c698c4068403469032869692c69432869694c69232868831c68401c69464069262069092c68e63568c62168a62068832a68602a68601c68431c68002868203467e01c682340680c4067e34067c92c67a32867c94c67832867a64067862067663567462167262067001c66e31c67031c67033466e32966cc4066664065802a66c92c66a62966862066432a66232865601e66a93466033465001c64e01e64c01c66863665e33666692c66462a66262866032965e31464a01264601c65a31e65c32865c31d65a92c65434064832865234064e34064631c64c340658c3865693665462965262065033664e32964c31464a03664863464633464494063ec3863093664263464492c64262963c62064063464093462e62863ec3863c63663ac4063692c63a92c63862963462063232a638934636c3863463663262a630c3862e63462e64062633462432862c62862031c62832861e3286100285fe01c62c6405fc01c62c62861c31c60e02860c02860802862a63460601c62862861802861602862864060401c61402860201c61e334624640622640626c3862492c62262062033661c32a61202a61a01e61e94061c34061a34061802861602861201c61402861864061634061401061234061033460e31c60c31c60a31c60402861094060e93560c92c60a62060833560631460202a60001e6043286020106000105fe3345fc3285fe9405fc6285fa01c5f831c5fa31c5fa31c5f831e5ec0365f66345f43345e80285e60285f66295e401e5f23365e001e5f46295f231e5de01e5da01c5d60285c401c5c201c5d201e5f032a5d002a5bc01c5f03405ce0285ba01c5ee3285cc01e5b60105ea3405d80105e63405d60105e23405dc3285d40105e03405da31c5d20105ecc385ea92c5e86365e66205e43365e232a5e031e5de0365dc3285da31c5d892c5d66205d432a5d231e5d00355ce01d5cc0085c40105c20105c831c5c00105ca31e5be0105ca3145c60125c832a5c602a5c46215c26205c031f5be3145bc0295ba01f5b80135b60085aa33458a0345b46345b46345a831c58801c5a63285860285ac6285ae6405b09365a03285b263459e31c5ae62859c31c59a31c5b26295b0c385ae6205ac62859231c58001c5ac6405aac385a692c5a46295a26205a833659232a59001e5a694059c34059a3345a494059634058e01c5a26355943345a092c59e62b59c62159a62059832b59631f59431458c01259263559093558e32a58c03458ac3858692c58462958262058833658032a57c31e57801e58694058494057a31c57601c58263557e31e58063557e31457401257c93557a32a57893557632a57402a57231c57292c57062856e62857062857064056e63556c62856c62856c64056ac4056893656462856462856662a56662856462855a63455662854834052204055e64055434c54033453004c51603450802856264e55234053e33453432852e04051403450602855c63454633452003456064055862855034053c32851e03456064c54433453a32851c03451202855ec5854e34c53832852a04c51002850401c55c94c54c34053231c52804050201c55af4c55864c54233451a034556f4c54a34051803450e028554c4d552c4c55064c54e33654c33454a31c50c028548f4c54694c54434054232850001c540c4d53ec4c53c64c53a34053833652604053602a534c4c53233452404050a028530c4d52ec4c52c94252a33652833452602852401c522f4c52094c51e64c51c34051a32851831c516c4d514c4c51234051033650e31c50c04050a01c508c4d506c4c5043365023345000344fe3284fc0344f40284fe92c4fa02a4f60284fc92c4fa01c4f892c4f601c4f492c4f26354f06204ee01e4e864c4e23284de31c4d40344c00284ecf444eac424e892c4e66424e43424e031c4ce02a4c60284e292c4e03404cc02a4c40284de92c4dc3414da3354d83144ca02a4c20284b601c4d6c384d492c4d26364d03364ce34c4cc01c4ca0104c892c4c63404c401c4c20104c092c4be6354bc6204ba31e4b801e4b60104b4f444acc384b29424aa9364b064249c32848e31c4860284aef4449a32848c31c4840284acc4c4a464c49832848a31c4820284aaf4c4a064c48831c4a8f444a6c424a492c4a26424a062a49e34249231c49c94149a94049892c49663549462049234049001e48e94148c94048a92c48862a47801c48694148494048292c48063547e62047c31e47a01e478010476f44470c3847494246893647264245e63645633645033443603646464045c63444404042e02846c94c46693442c028470c4c46a94c46263446e34044203442a02846c93546a92c45a62a45432a44c32843402a468f4c46694046064045862843e04046494146292c46062a45232a44a32843202a42401c45ef4c45c94c45a64c45862843c04042201c456f4c45464c45234043804043002842001c450c4044e92c44c64044a33444802a446c3844494144292c44063643e62a43c32a43a03643802a436f4c43464c43234043002842e94142c93542a92c42863542662042433442232a42002a41e01e41c62a41a62841602a41402841c63541a63441201e41892c41663541462041231e41062140e62040c62a40a6283f602a3ee01c4020343f40283ec01c4000283ea01c40c63540a6343fc0343f001e40892d40692c40462b4026214006203fe32a3fc31e3fa9353f892c3f66353f46203f232a3f031e3ee6293ec6213ea6203e83293e631f3e43143e20123e0c393dec383dc9373d092d3cc92c3da6363ca62a3d8f443d6c423d29353ce92c3d46423c862a3c001c3d29413c662a3c46283be01c3d0c4c3ce94c3c26283bc01c3cc9403ba01c3cac403c86413c66353c46343c26203c06353be6293bc6213ba6203b83293b631f3b43143b20123b0f443a6c383ae9423989363ac64239463637833635e0363aac3839263438634037004035602839e94c3969343540283aac583906343843403a804c36e0403520283a6c4c39c94c3a464038233436c0343500283a2f443a0c4239e93539c92c39a64238e62a38033437632a35c02a398f4c39694037e340374328368040394f4c39294c39092c38e64c37c34036604034e01c38c94138a92d38892c37a33436403434c01c38694138492d38292c38064037e62a37c32a37a32835a02a378f4c37664c37462836004035802834a01c372c3837094136e92d36c92c36a63636862a36632a36432836203636002a35ef4c35c64c35a04035802835694135493535292d35092c34e32a34c32834a02a34862a34662833a02a34403433802834202834863534663434003433601e33401c34462134262034031e33e93533c92c33a63533862033631e33431c32a64032262a32062830e02a32864c31a03430c028326640318028332c39330c3832e93632c63732a62932862132662032433630a01e32263532063431403430601e31e92c31c62b31a62131862031632a31431e31293531092c30e63530c62030a34030832a30631e304c39302c383009372f492d2f092c2fe6362de62a2fcf442fac422f69352f292c2f86422dc62a2f69412e66402da62a2d86282f4c4c2f294c2e464c2f09402e26402eec392ecc382ea9362e86372e66292e46212e26202e03362dec402dc6412da6352d86342c66402be6282ac3342940342820282d6c4c2d294c2bc6282aa3342920342800282d6c382ca9362c46362b433629e0362ce94c2c89342c26342ba62827e0282d4f442d2c382d09422ce9362cc6422c06362b23362a632829c0362ca94c2c89342b03342a432828e0282c6c4c2c494c2c29342c064c2a232828a02827c01c2bec412bcc382ba9362b86412b66202ae33629a0362880282b494c2b264c2b06342ae31c29803428602827a01c2acc412aac382a892c2a66402a46362a23362960362a002a29e94c29c64c29a31c298034296028294c41292c3829092c28e63628c62a28a33628831c28603628402a282c41280c3827e93627c33627a03627203426802826602827862a27662826e02a27862a27662826c02a26a02826001c274c3827292c27063626e62a26c32a26a32826892d26692c26462b26262026032a25e01e25864c24a31c23c03422e02825664024831c22c02825264024e62a24c62824631c23802a25cc3825a93725892d25692c25463625262a25033623602a24e62a24c62823202a22601c24a92d24892c24662a24433524232b24031423002a22001c23ec3823c92c23a63623862a23634023433623232a23001022e92d22c92c22a62b22862022632a22431e22201e22001021ef44218c3821c94221693621a6422046361fe3281ee028218c4c21493420e64c1fc3281ec02820c6401fa3281ea02821694121492c20864020262a200628212c3821093720e92d20c92c20a63620862a2063361f431c20494120262a2006281f231c1e401c1fe9351fc92d1fa92c1f862b1f66201f43341f232a1f001e1ee9351ec92d1ea92c1e862b1e66201e432a1e231e1e001e1de6401da6281d23281dec381d031c1dcc381ce31c1dac381d86411d66201d431e1d2c381d03361ce3341cc9361ca9341be6361c86401bc6341c66341cc9411ca9401c46401ba62a1b86281c892d1c692c1c462a1c2c411c0c381be9411bc92c1ba62a1b86281b69361b49341b06361ae6341b69411b49401ac62a1b2c381b09411ae92c1ac62a1aa92d1a892c1a06401966281946281a69361a493419e63619c6341926281a69361a49341986361a2f441a0c3819e93619c93419a642198636196c39194c3819293619063718e62018c31e18b258188f59186f58184c5818295818064c17e64217c64017a63417862817634c17434017233417032816e04c16c04016a034168028166c3816432816204016003615e03415c02815ac3815864c15632815431c15204015003614e03414c02814af4c148c4d146c4c144c3814293614064c13e32813c31c13a028138f4c136c4d134c41132c3813094c12e93612c64012a63612833612633412404012203612002811e93511c92d11a92c11862a11602a11402811293511092d10e92c10c62a10a03410802a10601c104c401029411009350fe92d0fc92c0fa62a0f801c0f6f4c0f4c4d0f2c410f0c390eec380ec94c0ea9360e86360e66340e43400e23360e00400de0360dc0280da9350d892d0d692c0d462a0d20340d002a0ce9350cc92d0ca92c0c86400c662a0c40340c202a0c0c400be9410bc9350ba92d0b892c0b66400b462a0b26340b03280ae3280ac3280aa31c0a8f4d0a6f440a4c4c0a2c420a094c09e94209c64209a62809834209633409404209203409002808ec3908cc3808a936088636086036084028082c39080c3807e93607c64007a63607831c076036074028072c41070c3906ec3806c93606a640068636066328064028062f4406064c05e64205c64005a628058328056c41054c39052c3805093604e64004c63604ac41048c39046c3804493604263604063403e32803cf4503af44038c420369420346420326280300ff02e0fe02c0fd02a0fb0280f70260f60240f50220f30200ef01e0ee01c0ed01a0eb0180df0160de0140dd0120db0100bf00e0be00c0bd00a0bb00807f00607700406f00205f00003f,52,0x30500614008502c12030480212000482c0f0403c0c0f0183c020f0801c06070081c00070b0142205080140605008142002040080c020b05c10170185c2c15080540c15008542c1400050221208048101201848220f0803c000f0b01c22070401c0c07040140c05000142c02088080602008080002,0xe00000ff800001e0000e078000000f070000f1f0000001e00000e1f0f801870e01ff000007f000000ff80000fe0000007000001f,0x110080910081040a41260182841100c09144c18ac5a2d0e221420201000081021000864086640888c00344103c06637182289027⟩
def c109 : List (Nat × List Nat × Nat × Nat) := [cutFact d81,cutFact d83,cutFact d91,cutFact d74,cutFact d86,cutFact d52,cutFact d50,cutFact d60,cutFact d53,cutFact d36,cutFact d33,cutFact d16,cutFact d6,cutFact d39,cutFact d56,cutFact d61,cutFact d42,cutFact d9,cutFact d26,cutFact d22,cutFact d10,cutFact d15,cutFact d2,cutFact d25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r109At0 : treeBlock 0 256 (checkRoot d109 c109) = true := by decide +kernel
theorem r109 : treeBlock 0 256 (checkRoot d109 c109) = true := r109At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At0 : treeBlock 0 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At32 : treeBlock 32 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At64 : treeBlock 64 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At96 : treeBlock 96 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At128 : treeBlock 128 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At160 : treeBlock 160 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At192 : treeBlock 192 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At224 : treeBlock 224 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At256 : treeBlock 256 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At288 : treeBlock 288 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At320 : treeBlock 320 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At352 : treeBlock 352 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At384 : treeBlock 384 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At416 : treeBlock 416 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At448 : treeBlock 448 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At480 : treeBlock 480 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At512 : treeBlock 512 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At544 : treeBlock 544 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At576 : treeBlock 576 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At608 : treeBlock 608 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At640 : treeBlock 640 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At672 : treeBlock 672 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At704 : treeBlock 704 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At736 : treeBlock 736 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At768 : treeBlock 768 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At800 : treeBlock 800 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At832 : treeBlock 832 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At864 : treeBlock 864 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At896 : treeBlock 896 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At928 : treeBlock 928 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At960 : treeBlock 960 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At992 : treeBlock 992 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At1024 : treeBlock 1024 32 (checkNode d109 c109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n109At1056 : treeBlock 1056 25 (checkNode d109 c109) = true := by decide +kernel
theorem n109 : treeBlock 0 1081 (checkNode d109 c109) = true := (@treeBlock_merge 0 512 569 (checkNode d109 c109) (@treeBlock_merge 0 256 256 (checkNode d109 c109) (@treeBlock_merge 0 128 128 (checkNode d109 c109) (@treeBlock_merge 0 64 64 (checkNode d109 c109) (@treeBlock_merge 0 32 32 (checkNode d109 c109) n109At0 n109At32) (@treeBlock_merge 64 32 32 (checkNode d109 c109) n109At64 n109At96)) (@treeBlock_merge 128 64 64 (checkNode d109 c109) (@treeBlock_merge 128 32 32 (checkNode d109 c109) n109At128 n109At160) (@treeBlock_merge 192 32 32 (checkNode d109 c109) n109At192 n109At224))) (@treeBlock_merge 256 128 128 (checkNode d109 c109) (@treeBlock_merge 256 64 64 (checkNode d109 c109) (@treeBlock_merge 256 32 32 (checkNode d109 c109) n109At256 n109At288) (@treeBlock_merge 320 32 32 (checkNode d109 c109) n109At320 n109At352)) (@treeBlock_merge 384 64 64 (checkNode d109 c109) (@treeBlock_merge 384 32 32 (checkNode d109 c109) n109At384 n109At416) (@treeBlock_merge 448 32 32 (checkNode d109 c109) n109At448 n109At480)))) (@treeBlock_merge 512 256 313 (checkNode d109 c109) (@treeBlock_merge 512 128 128 (checkNode d109 c109) (@treeBlock_merge 512 64 64 (checkNode d109 c109) (@treeBlock_merge 512 32 32 (checkNode d109 c109) n109At512 n109At544) (@treeBlock_merge 576 32 32 (checkNode d109 c109) n109At576 n109At608)) (@treeBlock_merge 640 64 64 (checkNode d109 c109) (@treeBlock_merge 640 32 32 (checkNode d109 c109) n109At640 n109At672) (@treeBlock_merge 704 32 32 (checkNode d109 c109) n109At704 n109At736))) (@treeBlock_merge 768 128 185 (checkNode d109 c109) (@treeBlock_merge 768 64 64 (checkNode d109 c109) (@treeBlock_merge 768 32 32 (checkNode d109 c109) n109At768 n109At800) (@treeBlock_merge 832 32 32 (checkNode d109 c109) n109At832 n109At864)) (@treeBlock_merge 896 64 121 (checkNode d109 c109) (@treeBlock_merge 896 32 32 (checkNode d109 c109) n109At896 n109At928) (@treeBlock_merge 960 32 89 (checkNode d109 c109) n109At960 (@treeBlock_merge 992 32 57 (checkNode d109 c109) n109At992 (@treeBlock_merge 1024 32 25 (checkNode d109 c109) n109At1024 n109At1056)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b109 : Lower d109.mask d109.roots (resultWord d109) (d109.fuel+1) :=
  certificateLower d109 c109 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b25) b2) b15) b10) b22) b26) b9) b42) b61) b56) b39) b6) b16) b33) b36) b53) b60) b50) b52) b86) b74) b91) b83) b81) (by decide +kernel) r109 n109

def d110 : SearchCertificate := ⟨16235535,[15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640],8,289,9,12,13,4,0x6311e0288b0084458a21a021093288019a3e5891ee668e36296a310350c65a8628d40086a31433e4d172660b362058c982be4d15a638ad62a563102b0c5158660ab3345380829e4f12788092c3c48e2023cc711d8708d93146b1b234cd91b2808cc4045c9aa2a4b114c4a8a6204518f22b1011206889935414962098d504c40823354118ea08c5104c80816403d98e1ecc70f3258786353c3101e0cd4f063a783143c00f1e3100e8680740343a01a1ce4d4db2586d63536b101b4c50dac806c034353101a4ca4d262869028348091a4c50cb2686462a3198a18a4b0bf8705dc382e31015e4b0ab8705262929310148cd8a4c685192c26e1c1330e096c80453352198e90cc50872583c6401b31a8d71005ec502f936173148b98805d25a2d92c16b158b58845ac402d32b1698f8b4c745a62a2d31416c9a8b24b058c6a2c620161928b0c5059e882b94215b210af13051e8827c4213c9a89e4b04e68427f4c134a009b1044b8702594112c960958a84be982494c123260918a049e982364c11b1408cd00478802292c11315088cd0440542294110c9a8864b042c822162910b10084cd04265421c38104a08824b040c6c2062a101950800d8400542001c107a607d9303e6801f0280f80e07e5043d26a1e92c0f31a8798803c6681e32a0f18f0780a83c0501e6340dc96068ca8346381a6210cb10064c783387216c380b49b0598dc2cc52166200b31a0564b4292581462b0a310050ca82863c1493509c9604cd002665413c390961c04a4dc24c6c1294007e200398d01cc6a0d62906b10034ca41a63e0d3150698a0365041328009c390461c0224dc1125a0892c043150231040f8700794103c9601d8a80ec50079350349681a4b00cc5606629033108198800c6680632a037a60171340b88205c3802ca60164d80ac80056360299b014cd00a650050400281b0140a00b26a0492c023150100a8080500493501c9600d90006c54030340181500f1000528202935014960098a80403802c4100e1c8070e00326c0164000b1b004ca0021ee000f60007a8003cc000ee00,0x3dc1ee0f707b47da1ed0f60fb03d81ec0f607ac7d61eb0f587ac3d43ea0f507a47d03e80f407a03ce3e70f3879c3ce1e70f3879c3ce1e61f307983cc1e60f28f907c45e11f00f803c01e00f007803c01e00f007803be3de1ef07783bc1dd1ee87743ba1dd0ee0f703b81dc0ee076c7b43da0ed07647b21d90ec0f603ae3d25e907483a23d10e80f403a01d00e807403a01d00e807403a01d00e807403a01d00e8074039e3cf0e787387985cc0e6072c7961c92e40f2038c5c60e28f107845bf3df0ef837c1be0de16f03763ba1dc8ee43721b90dc86e43721b72db86d0f627af2d696b07563a83d38e94b447a11cf1e6cf28f913c79621f0c5833c18604afe57d2bd95ce2e25701b715b46da16b2b41da02ce3607af8d786b85593ac0d58aac1551aa0d48a96f4a1a48d20686b430a10d0828233f29f0cf467833939c0cdc66c33519a84d42665330990cc826232f2970ca9252328193149824a3241918c8c24252018f8c7c23c31e08d9c6863411918b945862a3132898444a2030e2868c306163092839414a0830227f9be95e14ea670cb715b08d266543119754b37563a999394939472a1290628304091f8cf667923b91c1cdc46863221798ba25b22c915c8a0e4c424991c884a3b71a38ae43bc18509303180ae005,0x2406311f0108f8144780423a6391d6288e00846cca22e021160108d19a45407228021196248c01446004230039183348b80e458072260211401c8980e45d8a62cc41153198a18a44c02224639126288798e4458a2232690c3288498e43d882146291033087b10424c521d2610c31486c9a430c7216c550a6208498a420cc20e66906010801a03f8ca1fa65104628811943e8ca1e6638dd01c7c9943c8c71b8038f131c6d80e3c0c71b40390131c823143b0c71d6068d801c82c9e413101d406903c3c813143840a1c003902c408099a3a40d202638df01c6b8084030e1ff262fc92c7f31b3ed8a9fa66cf502a7e4a03dcca1ac038fbc407b19a3ea4d5f3258f86257bb103d8c79e803cd30107ae203d00d1e2668ec3287381a3c0ca1cc050ef3347281a3b8cd1c8068ed328718143ce4d5e5258f1635783103bccd5dc63aed3146f00f3b1901c4068e801c7599439c071cc038ea31c7480e3ad901d4638e20107498e3a24b1cec6ae66207299ab90c75c6628e201e70814380071be038de01070e20380d01be068de0346d99a360ca1b4650d50286c994350071bb26adc92c6db1ab69881b2628d701e6980e361901a4050d70346b310354ca5a8628d302869009344c71a2628d09346718e33d8a99c628cdc406649ab2e4b190054cd92c6280e3330e197870ca6206498f32988193258c734062194318d0191870c762963310314cd988c68c39406161c3064d987258c2c3860e1c300c757e628be3145e98a3019017e66abe31d5e98a2ed8a168638bc92c5998e2c8c7162638bc92c5818e2e98a154638a931c5db142a0c714e638bb6405d31aad988150654b1334539942d588160650ae3405c3102b4cd173880b86285619a2de4d96cc52b562055994294c796925ab392c59315ac588560c40af32b5718fab4c755862aab3145549aaa64b150c6aa762053192a94c5149e88a1c3851ca126e4d944c84946364819b230cd0ec06c9764049b1a21cca0fc080710284f4a626a4d10c6507002850e262765312cc68853283e81a1bc0a141e889fc424f49aa764b124c549c342479951d40a937e989a9404ab202458a11c6507b0404ce20a630e12f2829692c4ab15234ca9126508131c3a0151b007129e989394c493262458a1006387a0403580e243d311ec988e628469a01e0100e60506901c4662022e4b114c5489334440151a00710f2828693542c9621190506c52826204099a200ca8ee0687202a3fe1c1fa504fb2587c6363db151e8ca8f206c7802a3b80e1dbd30eac9874340398141c8070e32827093537c961b98d4dac406c334359951a8c78d20546802833b1419d8d0c80386692c32995190c70c6c42626203098f171900b4c505b6402b0141830e4bf8705e9362eb1b9718a4b6c405101e2d31a1500d0b325a5892c2bb15959880aa6545431e29c9a94a4b0a26805032a27e1c93b0e09b26e4b92c2631b1298a890038496282380e12e5008c0384ac4024b1a1218d48ec524662022994910c7c8662a4231420c9b1024d06ec6c333281e3200d98d0646503b63418994106504812803a6401ab150d18a07f8723ec381ec9b8f24b4772583a62a1618e0e710471870379411b4960d58a868c502b31c19c9a8ca4b4632583062b17b148b98845ac402c334159950abd305389a28c4113e1c09a5304b26c2464011b1b088cd842668203280f8200780d83a0501c9350dc960698a832054180280bc9a85a4b02ac801462a0981a0480a8238801094107c9a83a4b01ac540c01c05e2082b0e4138700893603b200198d80a650040f70187b0083d4021e600077,52,0x185002140b0480212000482c0f0683c060f0083c200c01830020c000302c0b0882c060b0002c2c0a08828200a01828020a080081a020b05c1a170185c2c150805402150b05000140884820120684806120883c200f0003c2c0c088301a0c0802c1a0b0082c1a0a000282c02088080602008080002,0xc00000ff00000380000e0f00000078030001c1f0007801c00380c7807c030e0603f800000fe000007ffc0001fe0000003000001f,0x24044092010108321096030544240660928981850d0160c44282080880010202100423208cca080200014020540d9b98c25120a7⟩
def c110 : List (Nat × List Nat × Nat × Nat) := [cutFact d75,cutFact d84,cutFact d92,cutFact d82,cutFact d54,cutFact d52,cutFact d87,cutFact d37,cutFact d41,cutFact d17,cutFact d34,cutFact d21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r110At0 : treeBlock 0 256 (checkRoot d110 c110) = true := by decide +kernel
theorem r110 : treeBlock 0 256 (checkRoot d110 c110) = true := r110At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At0 : treeBlock 0 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At32 : treeBlock 32 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At64 : treeBlock 64 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At96 : treeBlock 96 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At128 : treeBlock 128 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At160 : treeBlock 160 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At192 : treeBlock 192 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At224 : treeBlock 224 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At256 : treeBlock 256 32 (checkNode d110 c110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n110At288 : treeBlock 288 1 (checkNode d110 c110) = true := by decide +kernel
theorem n110 : treeBlock 0 289 (checkNode d110 c110) = true := (@treeBlock_merge 0 128 161 (checkNode d110 c110) (@treeBlock_merge 0 64 64 (checkNode d110 c110) (@treeBlock_merge 0 32 32 (checkNode d110 c110) n110At0 n110At32) (@treeBlock_merge 64 32 32 (checkNode d110 c110) n110At64 n110At96)) (@treeBlock_merge 128 64 97 (checkNode d110 c110) (@treeBlock_merge 128 32 32 (checkNode d110 c110) n110At128 n110At160) (@treeBlock_merge 192 32 65 (checkNode d110 c110) n110At192 (@treeBlock_merge 224 32 33 (checkNode d110 c110) n110At224 (@treeBlock_merge 256 32 1 (checkNode d110 c110) n110At256 n110At288)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b110 : Lower d110.mask d110.roots (resultWord d110) (d110.fuel+1) :=
  certificateLower d110 c110 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b21) b34) b17) b41) b37) b87) b52) b54) b82) b92) b84) b75) (by decide +kernel) r110 n110

def d111 : SearchCertificate := ⟨16236000,[480, 15360, 491520, 1082400, 2164800, 4329600, 8659200, 15728640],8,582,10,12,16,5,0x6308a98c21d9307e9891f80347d24d1ef92c71a4b1c331470d88195620644c51916286264f172c4059f10165c40584c7160c385798d95e33657a5015c0345725015a6405671015894055e501569355564b155620554cd55531e554c5155c405531015303454f1015034053cca14f9405164d54492c5118d544620510cd54431d510c514464050cd01403284ff1013a3404e80d13a0344e70e1376364dccd9379404d70e1339364ce4b1336204cc0d9339404c9901319404c25012f3404be4d52e92c4b98812e3354b8c512ec404b4d012cc404ae4c12b3404ac0d12bc404a8d012a0344ab10126c40494cd12503449404125028448ca10c334424cd10831441d881013143fd880fe3143f1880fb3143ee4b0fa6203e80a8fac383cb0e0efc383bb0e0ed6203b70e0dc92c371880dc32a370c78dc31d370c50dc31c36cc78d9c383524b0d4336350ca8d434034d880ce92c335880cd92c3318accc62a331884cc620330caccc31f330c50cc34032ccd0c9340321880c731431e4b0c0c382e70e0b56402d30e0af9402bb0e0ab9402ab0e0a76402930e0a294027f1009e940274c749bc402699009a92c22e4b0866202199007f6351f4cd076c381d64b0753361d4ca8753281d64b06e92c1a98a86a6291a98806a6291a5880693291a4c506992c1a18ac686211a18806832b1a0c7c6831d1a0c5068c3819e4d46792c19d8d86763519d8806731419fd10659421959086564019313060040183d105ec4217b0e05e93617a4d45e92c178d085ec4c1764d05d94c173d305b94016fd305a94016b13059c4c16193058c4115f0e05794115e4b05764115d8a85762915d88057f4c15a5305664c1598a056f4c1558d05564c153d305364c14d8a05334014f10452c4014b0e05292c149904526361498d45262a14988052336148cd05231e1480a852f4c14593051634144d0051c411430e0509411424d8509351424b0506411418a450620140cd850334140ca85064c13d8d04f03413c0a04f01c13fd304e64c138d004e0281380704ec411371004dc381364b04d6411359004d6361358d44d620134cd84d334134c784d0361340a84d01e137d304c640130d004c31c1300d04c92c1198a444628111900426351058d0416341024b03f6200ff0e03e92c0f8cd83e32a0f8ca03e6290f58803d3290f4c503d0120f70e03c92c0f18d83c6350f18803c3360f0cd43c32a0f0c783c31d0f0c703c3140f00483c92c0ed8ac3b6210ed8803b32b0ecca83b3290ecc7c3b31e0ecc503b0120ee4b035c380d24b034c380ce4dc339360ce4b43392c0cd8dc3362b0cd8a8336290cd8803364c0c98a8316280c59003064c0bd8d02e6340b64b02c6200b30e02b92c0ad8d82b62a0ad8a42b6200acd042b3400acca82b3290acca02b3140af0e02a6360a8d042a3400a8c742a3140aa4b42992c0a58ac296200a4cd4293340a4cac2932a0a4ca42931f0a4c5029f440a190828c3909f0e02793709d8dc2763609fd3026c380931302394c08e504229410825002092c0831301f94107a5001e62a0798a01ef4c0725301cc4106f1001b63606d8d01bc4106b1001a6360698d01a9410665001992c0659041962006710418c400630e0189410624b01862906188018336060cd01832a0630e0129340425040d9400365000cc3802e4b00b93502a4b00a6350298800ac380264dc0992d0264b0096370258ac0962a0258a409620027d1008c410230e0089420225040892c0218a8086290218a008620023d1007c3801d9080763601d8d00734201cd000733601f0e00693701a4d80693501a4b40692c0198dc0662b0198a406620018cd806334018ca806f4d017d3005f4401713405c4201710405c380165340594c016508059410164d8059350164b005642015900056360158a805342014cd805334014ca805328014108050360140d00502a0170e0049370124d8049350124b40492c0118dc046360118d40462b0118a8046290118800431e0100d80402a0100a004c3900f0e00393700e4d80393500e4b00364100d9000363700d8d80363500d8ac0362a00d8a40362000c0d80302a00c0a003c4100b10002c3900b0e00294100a4dc0293600a4d40292c0098dc026360098d40262b0098a8026290098800201e00bd1001c4300710801c410070e401c3800650c01942006504019370064d8019350064b00164200590001636004ca8013280043dc000f60003d4000f30001dc00,0x890089008900890089008900890089008900890089008900890088e188e088e088e088e088e088e088e088e088e088e088e088e088e088e088c188c088c088c088c088c088a188a088a088a0888188808880886188608860886088608860886088608860886088608860886088608860886088608860886088608860886088608860886088608860886088608860886088418840884088408821880187e187e087e087c187a18781876187608760874187408740874087408740874087408740874087408740874087408740872187208720872087208720872087208720872087208720872087208720872087208720872087018700870086c286c086c086c0868286808680864286408640864086408640864086408640864086408640864086408640864086408640864086408640864086408621862086208620862086208620862086208620862086208620862086208601860086008600860085c285c085c085828580858085808542854085408540854085408540854084e384a2846284608460846084418421840184008400840083e183a283a083628322832082e282e082a28243822181a481438121810180a380818061802280017fe17fe07fc17f447f217ee27ea27e817e427e027dc27ca97ca07c437c027bc27b827b427b027ae179e879a27962792278e278a278437821782077e277e077e077c177a177817761774176487621760175e175c175a175a075817561752274c374a174627368734172e37283718871617141710270c26fe76fc16fa16f246ec36e826e616e416e026d846d806d616d606d416d216d206d206d016d006ce16ce06ca26ca06ca06ca06ca06c816c806c616c606c416c216c016c006be16bc16bc06ba16b816b616b606b606b036b006ae16a456a216a0169e169e069c169826923690168e168e0680767e167c16782670466e166a26662664165e365c165a165a06581656165606560654165406521650164c2648264616441644063676341634063216320630162e162c162446221622062016184616160e460455f485f215f205f015ee15ea25e815e805e615dc55dc05dc05da15da05da05d815d805d615d605d035d005ce15cc15ca15c815c805c615c415c215c015be15be05bc15ba15b815b805b805b425b405b405b215b205a855a805a615a415a0259e159e059c159825961596059415940594059405921590158e158c158c05844582158015784576157415740572156e256c1568256615641560255e155c155c055a155a055a05581556155415521550154655460540353c253a15362532252a4528152615241516750e44fe84f074e654c8f4be54b834b234ac34a25498547ce4725468545e5454544c44425424f41a5410540a340053e2f3d853bce3b253a8538af38053765370336e13683366135e4358335043484342333a4336232c531c831252f8d2e2b2dc32d062ca32c242be22b452a4828ad284327a52743270226e126c1262524ac23e6228b20ed1f8b1f611ee41e451de31d831d611cc51c631be41ba21b431ac41a4419a5186a17c51763172216a41643158615421521150114a3140513a31305124610eb0f6c0e680ccd097b0751051202f100b20005,0x910c72456309000424101c9118c24101090e4c242634909892410289040d240028900042409348fc0a23d3348fe4b23e6208fe4b23d3148fa4b23d3148f0c723a31c8f18823b3148f18823a3148ed8823a3148e58a233340838102323288340a2313288300a20a0348240a2080288180722e3288140a22d3288100a2376288d4ca236628880ca22b32880c0a22a328874c72020288040723893c8a4ca21c31c8000a22832886cc71ff028868c721931c898ca21f31c7f40a23431c878c722431c7f007237628854c7237c408d98d2233347ec0d1f201c8db102140287e8072356288480a21101c8d7102343348d0c721001c8b98d22a3348cf0e23092c8c98da2c62a8ad8823133688cc7a2202a7c407a3094089cca22f0348b58d2263348ba502130288b5901f001c8b3102253348ae502243288aa502299358a24b227620898cd62531e890c522101e7bc04a23c407b804222c408840d2206347d40d21f3347d00a220c40878cd21f340878ca1f3028874cd21a334854ca219328860cd217334858ca21d9408724d61b92c8698d619620860cd61731d858c520f01e8559021402884c0721434084cca2120288440721001c83c04212c40844d021003483c0d205634808cd20ec3882e4b20d63680d8820c3367ecc79f902a7d407a0864082e502076407f8ca2046347f4cd1f401c82b0e2099368224b207620804caa060367e80a9f701e8165020464080e501fc32880a502013408024d5ff92c7f9881fd3357f0c51f601e7cc049fbc407e8d01f9c407e24c1f73407d80d1f5c407d0d01f30347c8c71f10347c00a1ef0287cb101ee0287c7101f03347bc0d1ee0107b0071ea01c7ac071e401c7880a1ed028780071ed0107b40a1e931c7b0ca1eb31c7b0ca1ea31c7accd1ea3347a4c51e8620790c51e2012794c71e862079cc79e631d78cc51e1012780041e7314799881e5314791881e331478a4b1e16207800a9db64072c0a1dfc3877a4d9dd9357724b1da0367440a9c9028720071c701c7600d1c601c77f0e1db620740079c501c73c071d5028738071dec38758079ddc387730e1db620750079c101c74c071c001c734071be01c764d01d834075cd01d231c758d01d331c754d01d434076b0e1d992c761881d732a758c79d531d750c51d331c748c79d0340738d01cd31c7470e1d092c73ccd9ce32a734d01c6340731881cb335714cd1be31470cd01cc620728cd5c23346f4c51cb92c729881c132a700ca1bf31e7264b1c862b71d8a9c6621715881c432b70cc7dc2314704d01c03346fcd01be6206f4c51ba9406f2501bbc386e24d9b69356d24b1b202a6f24b1b76286e58a1bbc386cd881b101e6d58a1b96286eb0e1b96406b4071ac01c6dd8d1b8c386de501b56346db0e1b59406d30e1b36206cd901b2c386c64b1b06296bd881ad32a6b0ca1b19406c3101ae3346be501ae31d6b7101ac640680ca1a86286a58a19b31c668c71a631c6ae4b1aa620694c799731c658c719531c6ae4b1a9620690c799431c68cc71a231c684c71aa92c6a58818f31c69d8a18e31c634c718c31c6a18a18b31c628c71a864069d8d5a4334698cd1a2340684cd1a63346970e1a492c68ccd9a232a684ca1a092c67d8818f32a66ccd18c3286798819d62062cca995334628ca1a092c6718819a32a650ca199334648d019133467e4b19e62a6758a59c620660ca990328624c799b62966988199329660c519792c6598ad956216518819332b648c7d9131d640c518fc3863a4d58d92c6318d98b635629881893145ee50173640578cd14d3284dc0d188f446130e1879425e24d9769355d24b1866425a58d96562a588cd95d334544ca93c0364d80d12802a60253185640570cd14c3284d40d16f6405a18d14b3285fe5317a934528ca17e94c5de4d1493286131317d94c5b98d14832860c101799405b59015a334540ca13303460bd1181c426030e17f9365fa4d57d92c5c98d96762a5f0d0963336584ca9410364ec0a9320285ef1317a934564ca1400344c40a17994c5d64d1583344c00d1270285e3d31779405b190166628580ca176f4c5d65016b6405918a14f3285d31316a634558ca12f0285cf1317264c554ca14431c4b80a171c415c30e16f9415ba4b16d6415b18a96b6295a98815f32a550ca14e31e50cc713a02a4b40a12601e5a7d316894c59d93166628508c7165f4c5918d1533344b00d12501c58d9313f0344ac0a162f4c5859316062857cd013902857b1055dc405730e15b92c569905596365618d55762a55988155336550cd15331e4f80d95202a49007951f4c5419314f634538d01290345371054cc3852e5054a9365264d54892c51d905466295158814433650ccd14232a4f40d93802a505931406344fc0d13e0284f40713cf4c4ed9313a3404e40a13801c4df10536c404d70e13492c4cd905326404c58d9306354bd8812e3364b4cd12c31e4ac0d92a02a4a407928f4c49d90126340494c712403448e4b11c620468c791002a40c0a1226344540d10e0284858a11f62a4798a10d02a4300a12392c46d8811931e4500a91831c44c0d0ff0284898a52162842c078fe01c4818a91d6284280a8fd0284819011731c41c0a11f6354798d10801e4180711d634458c711c92c46d8811202a414078fa01c46b0e11992c460cd91732a458ca1110364100a8f90284558a51462044cca51231444404910c3843e4b10e6364358d50c62042ccd90a335424ca90831e41cc750631c414c510401240e4b10262b405885006203fccacfe32a3f4ca4fc31f3ecc78fa3143e4048f264c384100d00283e24b0f76413c5900e46203580a8cf0283bd930de0343540a0ee6403a98a8e962837c0a8ed6403998a0f892c3d9904ec64038d880dd02a3df0e0f692c3ad8d8e863439d8a8dc0363500a8cc0283d70e0f49373ce4d8f292d3c64b0f06373bd8acee62a3b58a4ec62036c0a8d301e32c070eb64c3640d0ca0283a98a8e96283680a8d8028324070e86403958a0c802839d930d20283998d0e56343924b0e362035c0a8d101e318070e2c383864b0e063637d8a8de629375880dc34136cd00da32a364ca4d832835cc50d6c383558d8d434134cd00d231d344c50d092d33e4b0ce62b335880cc33532ccd0ca32b324ca8c832931cc7cc6314317d10bec382ea4d8bc9352e64b0c46422d58d8b66352d18d0af62a2ad8a4a7620288078c3c3930b0e0c19372e24b0c06372fd8d8b162b2b98a8aa629299880a101e2fbd30bd9412de4b0a5620280078bdc382ee4d8b06292918809f01e2f3130bb94c2b58a0ba9412cd8a8b26282b18a0b99412e2500b792c28d8809e01e2db130a962826c070b59412d2500b362a2c98a0a8628268070b1f4c2c25309901c2bf104aec402b58d8ac6342af104aac402a58d8a863429e504a69402964b0a464128d880a2c41287100a0c3827e5049e92c2758a49c62026ccd89a334264ca898c3824e4b0846361e8ca872328245900816341c4ca0979341c0ca0969362564d0806361bcca08b6401fd8d06e3282630e09292c2418d88a6341e4ca86d32823d9007832825e4d0949342219307d6341dcca096941256500876401f98a87c628252500866401d8ca093c3824a4b08e6362158d07b62a2464d49092c23d8d48e6201d4c786831c2370e08c93722e4b48a92c2258dc8862b21d8a8866292158807431e19cc7084f4420f10482c38206508809411fe4b07e62a1f58a47c6281ed8807331e198c707af441e70e0786421dd8d8766341d4d08743401cccd872c381c64dc709361be4d46e92d1b64b06c6371ad8ac6a6291a58806833619ccd06632a197d3464f4c18fd1062c4d18710860c4117f0e05e94d1765305c94216e5045a9361664d45892c15d908566401558d85462a14cd0852336144cd05032a13cca04e0421340d84c03412c0a84ac381264dc4893611e4d44692d1164b04463710d8d8426351058ac4062a0fd8a43e6200f4c783c0360ec0a83a0280e70e438c380de4dc369360d64d43492c0cd904326400c58dc306360bd8d42e62b0b58a82c6290ad8802a0360a40a82802809f10426c400970e424c3808e504229370864d82093507e4b01e6370758d81c63506d8ac1a62a0658a41862005c07816f4405710c14c4204f10412c390470e01094303e5080e9410364dc0c93602e4d40a92c0259080864001d8d80632a014ca0040f700c3d8020f50043cc00077,52,0x68501014030502c12030482c0f0683c100f0303c200c040300c0c0b02c220b0402c2c0a08828200a040280c0a0801c1a070b0142205080141a050b05c1a170405c2c15080540c150b0502212080481a1204048220f0803c2c0c088301a0c0802c1a0b0302c1a0a0b01c22070401c0c07040140c05,0xe000003f80000180000387800000700c0001c3c000e000700380e781f3c0860431f8000007e000007ff00001fc000000fc00003f,0x1409022481020c32224581854a140d8324c583028d058832228500000000000000044c98266a10820004501054069b230090808f⟩
def c111 : List (Nat × List Nat × Nat × Nat) := [cutFact d89,cutFact d92,cutFact d76,cutFact d91,cutFact d88,cutFact d38,cutFact d85,cutFact d18,cutFact d21,cutFact d5,cutFact d20,cutFact d44,cutFact d56,cutFact d55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r111At0 : treeBlock 0 256 (checkRoot d111 c111) = true := by decide +kernel
theorem r111 : treeBlock 0 256 (checkRoot d111 c111) = true := r111At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At0 : treeBlock 0 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At32 : treeBlock 32 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At64 : treeBlock 64 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At96 : treeBlock 96 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At128 : treeBlock 128 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At160 : treeBlock 160 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At192 : treeBlock 192 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At224 : treeBlock 224 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At256 : treeBlock 256 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At288 : treeBlock 288 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At320 : treeBlock 320 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At352 : treeBlock 352 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At384 : treeBlock 384 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At416 : treeBlock 416 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At448 : treeBlock 448 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At480 : treeBlock 480 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At512 : treeBlock 512 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At544 : treeBlock 544 32 (checkNode d111 c111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n111At576 : treeBlock 576 6 (checkNode d111 c111) = true := by decide +kernel
theorem n111 : treeBlock 0 582 (checkNode d111 c111) = true := (@treeBlock_merge 0 288 294 (checkNode d111 c111) (@treeBlock_merge 0 128 160 (checkNode d111 c111) (@treeBlock_merge 0 64 64 (checkNode d111 c111) (@treeBlock_merge 0 32 32 (checkNode d111 c111) n111At0 n111At32) (@treeBlock_merge 64 32 32 (checkNode d111 c111) n111At64 n111At96)) (@treeBlock_merge 128 64 96 (checkNode d111 c111) (@treeBlock_merge 128 32 32 (checkNode d111 c111) n111At128 n111At160) (@treeBlock_merge 192 32 64 (checkNode d111 c111) n111At192 (@treeBlock_merge 224 32 32 (checkNode d111 c111) n111At224 n111At256)))) (@treeBlock_merge 288 128 166 (checkNode d111 c111) (@treeBlock_merge 288 64 64 (checkNode d111 c111) (@treeBlock_merge 288 32 32 (checkNode d111 c111) n111At288 n111At320) (@treeBlock_merge 352 32 32 (checkNode d111 c111) n111At352 n111At384)) (@treeBlock_merge 416 64 102 (checkNode d111 c111) (@treeBlock_merge 416 32 32 (checkNode d111 c111) n111At416 n111At448) (@treeBlock_merge 480 32 70 (checkNode d111 c111) n111At480 (@treeBlock_merge 512 32 38 (checkNode d111 c111) n111At512 (@treeBlock_merge 544 32 6 (checkNode d111 c111) n111At544 n111At576))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b111 : Lower d111.mask d111.roots (resultWord d111) (d111.fuel+1) :=
  certificateLower d111 c111 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b55) b56) b44) b20) b5) b21) b18) b85) b38) b88) b91) b76) b92) b89) (by decide +kernel) r111 n111

def d112 : SearchCertificate := ⟨24141559,[23, 736, 23552, 1049633, 2099266, 4198532, 16794128, 24117248],7,43,6,12,11,5,0x18f199345d8d17c4058cd1262841900e63439900d63434ca0a34024cd09034200a060281010030280fd101c42070f41c38065041936064d4192c059041636058d4162a058a4162004d08133604c781042041041036040a4101d040441008042ec0,0xe01c0380700e01c0380700e01c0380700e01c0380700e01c0370ee0d45a0730e41c43806e1582a8540a614c094318a114017c2f05c1361644c801c001,0xa98f29934a18d27c40918a256288d8a26334898a1f31c958a20328858a1e31c919023634899021634740d20328700a1f34078cd1d03468041c0286c07190106c0a1a040640a18f445f1096c3d570e149414e4d92935464b106413d8d8e635358a8c6292d880a34224cd8831e1c1086041140d840290c07420110402000bb,52,0x2030020c00030300b0b02c120b0202c000b0c0282c0a048280c0a02028020a0c01c1c070201c02070001c30050b0141c050201402050c0081c02048080c020c0542c150305402150c0502c14000502c0c070301c0b0302c020b07028000a0b01c12070301c12050301400050b0080802008080002,0xfe00000000000000000e003e0f01838f1f00000f0700000fc1f00e0c70fffc00001fc000003ff00003f0000000f00000f,0x18c2188cd020896ab96e88c944084008045020840144113030a22100200020411000104400c80004300032021e0e30ce30121417⟩
def c112 : List (Nat × List Nat × Nat × Nat) := [cutFact d80,cutFact d93,cutFact d94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r112At0 : treeBlock 0 256 (checkRoot d112 c112) = true := by decide +kernel
theorem r112 : treeBlock 0 256 (checkRoot d112 c112) = true := r112At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n112At0 : treeBlock 0 32 (checkNode d112 c112) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n112At32 : treeBlock 32 11 (checkNode d112 c112) = true := by decide +kernel
theorem n112 : treeBlock 0 43 (checkNode d112 c112) = true := (@treeBlock_merge 0 32 11 (checkNode d112 c112) n112At0 n112At32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b112 : Lower d112.mask d112.roots (resultWord d112) (d112.fuel+1) :=
  certificateLower d112 c112 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b94) b93) b80) (by decide +kernel) r112 n112

def d113 : SearchCertificate := ⟨24894487,[23, 23552, 753664, 1082369, 2164738, 4329476, 17317904, 24117248],7,161,8,12,13,4,0x9348a6348ac407bc407a3347a3287ac407933479328793367594074c4071334713366fc406e9406d31d6c9345c92c59c405794057634569345431454634539345203452934509344c9344b9344a31c403343d64236c4c35f4c326403263432034320283201032f4c3164031c4130c403033630f4c2f6402f0342fc412ec402e6292e3362e3342e92c2b6292b6202b6282a01c2ac4029028240402302823c3820c401c6401c9401bc401a3401a3281ac4018935179341792c1762117620173351731e173141701217c401602816c401504015c40140281401c1401014934139400e9340dc380c9360c92c0c62a0c9400b6280b3400b6400a6400903409034086400733c0701c0733406f4d05f4c0564205640056340503e0503505034050290502805c3804936043280403604c38039360304103036030290301d030110300803c4102c4002c38029360264102629026200231e0204102029020280201d02011020090200802f4401c4201c4101c380193601642016400133601035010290101d0101101008010bf000be000bd000bb0003f00,0x21810c086043021810c086043021810c086043021810c086043021810c086042c61430a0848c1ca0e107083841c20e107083841c20e1052819400dfc4fc27d8be0dea6f41798bc85e22f01778bb85d84eb174939c9cc2e517283941ca0e507283941ca0e507283905c62e30710b809be2de16e13701accd60699b485a22cf2670b309944c91640b2018a6c41618b085840c206103081840c20608b041802bf15f0af45782bc05e02f01780bc05c22c995c8aa4548a8d94069d34d1a55528293147a23491828c0458a2c112488143121810a27ba3d09e80ee67433911b90da26a330c978cb665742b09580aa253229093cc9c24592118fcc7a43b21c18dc45b429410c04bc0ba005,0xa031c9f31c9f314a09349f634970289301c960289101c9e0349d0289a0109c01c990109b01c980109ec409dc409c3349b3289ac409933498328950289401c963349733696940950349402895c409433491334926299333692c4090334919409031d8e0348f31c8801c8f328870288601c8f9348501c840088e92c8c6218b6208a31e88314870128dc408c9408931c8b634860108a9348931488634879348603485028830088593482008840288301c820108493483934829348131c813348131c8001c80028803347e6407d03c750346f0287f6427d03e7703574034720296e0287ec4c7c030730286c01c7c032760297101d6b01c7b0327df4c7c6407b6347a034790287801077f4c766407002875c4174c407333672f4c71640700346fc416ec406d6296c3366b3346a328670286a92c69629686206602a676286601c65c40630106401c620106402863040620285902861c38606295e6205d31e5a029580285001d4e0114c00948008570285f6285c31c5402860c405f6405b31c5e9405201c5dc405c3405b328510284d0105ac404f01c4b00859935589345792c5662155620543355331e523145101250c404f0284a0084ec404d040490084cc404b0284a01c4901048934466344793441334436344794042640403284693445c38449364392c4262a3f32a3e0293d01d3a0113700841940406283f3403e6403c0283b01c3d6403c0343b034380103a6403933c3801c3733436f4d35f4c3464233640326343103e300352f0342e0292d0282cc382b9362a3282903628c38279362604125036240292301d220112100820c411fc401ec381d9361c6411b6291a6201931e1804117029160281501d14011130091200811f4410c420fc410ec380d9360c6420b6400a33609035080290701d0601105008040bf030be020bd010bb0003f,52,0xc03c2c0f0703c080f0083c300c09830200c02030020c00030300b0b02c260b0882c080b0002c300a0b028260a08828200a02028020a0c0082602080081c020c0542c150805402150c0502c1400050260f0883c200f0003c2c0c088301c0c0802c1c0b0082c1c0a000282c02088080802008080002,0xfe0000000000000000007e000f001c1f001f800f00380f8007f00fe060f80000001e00007ffff0001fe0000000f00001f,0xc418608cc1010b69552d890544400a2804498180940052304282002080002202103061c621ca08200000100054018e18301220a7⟩
def c113 : List (Nat × List Nat × Nat × Nat) := [cutFact d95,cutFact d77,cutFact d94,cutFact d65,cutFact d82,cutFact d48,cutFact d34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r113At0 : treeBlock 0 256 (checkRoot d113 c113) = true := by decide +kernel
theorem r113 : treeBlock 0 256 (checkRoot d113 c113) = true := r113At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At0 : treeBlock 0 32 (checkNode d113 c113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At32 : treeBlock 32 32 (checkNode d113 c113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At64 : treeBlock 64 32 (checkNode d113 c113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At96 : treeBlock 96 32 (checkNode d113 c113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At128 : treeBlock 128 32 (checkNode d113 c113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n113At160 : treeBlock 160 1 (checkNode d113 c113) = true := by decide +kernel
theorem n113 : treeBlock 0 161 (checkNode d113 c113) = true := (@treeBlock_merge 0 64 97 (checkNode d113 c113) (@treeBlock_merge 0 32 32 (checkNode d113 c113) n113At0 n113At32) (@treeBlock_merge 64 32 65 (checkNode d113 c113) n113At64 (@treeBlock_merge 96 32 33 (checkNode d113 c113) n113At96 (@treeBlock_merge 128 32 1 (checkNode d113 c113) n113At128 n113At160))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b113 : Lower d113.mask d113.roots (resultWord d113) (d113.fuel+1) :=
  certificateLower d113 c113 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b34) b48) b82) b65) b94) b77) b95) (by decide +kernel) r113 n113

def d114 : SearchCertificate := ⟨31359933,[29, 928, 950272, 1081377, 4325508, 8651016, 17302032, 30408704],7,148,8,12,13,5,0x32873328703286d32864328633285c334570084d3344792c3d6203d3143d0193d3283732a3601936640306342cc382992c2963629635296202964028628286402793c26634253342431c2432821634206341f0401f0101e6341c0401c01c1c6341b0401b01c1b3281ac381192c1162011340106340f3400f3280f0100f9400e3400e6350d6200d3360d3340c9320b92c0b6200b3350b32a0b3290b3140b6340a636093140904008636073350731407036070340702a076400663006340060400602806c380592c05636056350562005335053250503605035050340502a0500805636043350432504036040340402a0432a030290300803f4402c3802942029410292c02642026360263502634026320262a02620023410232a0231e0231d0231402041020290201e0201d02012020110200802c380192d0192c0163701636016350162001337013350132b013270131f0131e013150131401037010350102b0101d010130101201011010080103f0003b00,0x1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783b83dc0ee07703b05d61ea0f503a43d01e807387983cc0e607287903c61e30708b841c01df0ef837c1be0df06f837c1bc1de06f03743ba0dc0ee036c3b41d90ec83641b01d70eb83545aa0d40ea03501a80d30e983483a40d206887441a01d006803309980cc065872c1941c90e38b1c18e0c7063831838a1c31608b0037e1bf05f82c9b602ae15686ac5522a80d386983463a1150067c3383991cc065852c0931c90630d123861c285e1aea37123789b06d426052e1154ea434b3a314e986863118ce00ae002,0x920109301c910109303493328920349232891034913288a01089010880109031c8f010903288f3288e3288d3288d33486010850108c0108b0348c0288b0298c0088b01c8b3348902888028873348a92c8962088314870198602884034863288532a840198163483640826347f6287e6347a6287d6288263481c388092c7f6367e6357d620783357731e75314740357301d700126d0116a0087c6407b6287a6407631c7993c786346f010773347631c710106e0107532874634720286c0107363472040710106b010706346f0406e01c6d6346c0406b01c6a3285a314450126832959314440125d31c5731450035540294301239011330086133556314420126732955314410123e01069c386892c61635676206632a6031e5c3144a0354f01d3d012480113c0103200866340653243b0106563464340633286201061940603405f6355e6205d3365c3343a0105b9325a92c59620583355732a5632955314520294e0113100850640546344d01c36010536364a335523145102a4c01c4701235010510404b01c34010506364f3354e3144d0364c0344b02a460124a6404963048340470404602845c384492c436364263541620403353f3253e0363d0353c0343b02a3a00839636383353732536036350343402a3332a320293100830f442fc382e9422d9412c92c2b6422a6362963528634276322662a25620243412332a2231e2131d203141f0411e0291d01e1c01d1b0121a0111900818c381792d1692c1563714636136351262011337103350f32b0e3270d31f0c31e0b3150a31409037080350702b0601d050130401203011020080103f0003b,52,0xc0482c1204848081200048300f0b03c120f0403c080f0183c30070981c08070181c00070c0142c050981422050201406050c00826020480810020c05c2c170405c06170c0502c1400050261208848101201848260f0883c000f0b01c22070481c1007048141005000142c02088080802018080002,0x3f800000000000000000f800003c78000001f03c000f1f07e0fc03870e0ffe000007f000001ffc0000fe0000003c00001f,0xc610c23300810b55caba24428400a2044c181424200501122c1808010000810210008310066408218000c8103c018670c0489027⟩
def c114 : List (Nat × List Nat × Nat × Nat) := [cutFact d36,cutFact d83,cutFact d33,cutFact d68,cutFact d78,cutFact d26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r114At0 : treeBlock 0 256 (checkRoot d114 c114) = true := by decide +kernel
theorem r114 : treeBlock 0 256 (checkRoot d114 c114) = true := r114At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n114At0 : treeBlock 0 32 (checkNode d114 c114) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n114At32 : treeBlock 32 32 (checkNode d114 c114) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n114At64 : treeBlock 64 32 (checkNode d114 c114) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n114At96 : treeBlock 96 32 (checkNode d114 c114) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n114At128 : treeBlock 128 20 (checkNode d114 c114) = true := by decide +kernel
theorem n114 : treeBlock 0 148 (checkNode d114 c114) = true := (@treeBlock_merge 0 64 84 (checkNode d114 c114) (@treeBlock_merge 0 32 32 (checkNode d114 c114) n114At0 n114At32) (@treeBlock_merge 64 32 52 (checkNode d114 c114) n114At64 (@treeBlock_merge 96 32 20 (checkNode d114 c114) n114At96 n114At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b114 : Lower d114.mask d114.roots (resultWord d114) (d114.fuel+1) :=
  certificateLower d114 c114 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b26) b78) b68) b33) b83) b36) (by decide +kernel) r114 n114

def d115 : SearchCertificate := ⟨31388701,[29, 29696, 950272, 1082369, 4329476, 8658952, 17317904, 30408704],7,148,8,12,13,5,0x32873328703286d32864328633285c334570084d3344792c3d6203d3143d0193d3283732a3601936640306342cc382992c2963629635296202964028628286402793c26634253342431c2432821634206341f0401f0101e6341c0401c01c1c6341b0401b01c1b3281ac381192c1162011340106340f3400f3280f0100f9400e3400e6350d6200d3360d3340c9320b92c0b6200b3350b32a0b3290b3140b6340a636093140904008636073350731407036070340702a076400663006340060400602806c380592c05636056350562005335053250503605035050340502a0500805636043350432504036040340402a0432a030290300803f4402c3802942029410292c02642026360263502634026320262a02620023410232a0231e0231d0231402041020290201e0201d02012020110200802c380192d0192c0163701636016350162001337013350132b013270131f0131e013150131401037010350102b0101d010130101201011010080103f0003b00,0x1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783bc1de0ef07783b83dc0ee07703b05d61ea0f503a43d01e807387983cc0e607287903c61e30708b841c01df0ef837c1be0df06f837c1bc1de06f03743ba0dc0ee036c3b41d90ec83641b01d70eb83545aa0d40ea03501a80d30e983483a40d206887441a01d006803309980cc065872c1941c90e38b1c18e0c7063831838a1c31608b0037e1bf05f82c9b602ae15686ac5522a80d386983463a1150067c3383991cc065852c0931c90630d123861c285e1aea37123789b06d426052e1154ea434b3a314e986863118ce00ae002,0x920109301c910109303493328920349232891034913288a01089010880109031c8f010903288f3288e3288d3288d33486010850108c0108b0348c0288b0298c0088b01c8b3348902888028873348a92c8962088314870198602884034863288532a840198163483640826347f6287e6347a6287d6288263481c388092c7f6367e6357d620783357731e75314740357301d700126d0116a0087c6407b6287a6407631c7993c786346f010773347631c710106e0107532874634720286c0107363472040710106b010706346f0406e01c6d6346c0406b01c6a3285a314450126832959314440125d31c5731450035540294301239011330086133556314420126732955314410123e01069c386892c61635676206632a6031e5c3144a0354f01d3d012480113c0103200866340653243b0106563464340633286201061940603405f6355e6205d3365c3343a0105b9325a92c59620583355732a5632955314520294e0113100850640546344d01c36010536364a335523145102a4c01c4701235010510404b01c34010506364f3354e3144d0364c0344b02a460124a6404963048340470404602845c384492c436364263541620403353f3253e0363d0353c0343b02a3a00839636383353732536036350343402a3332a320293100830f442fc382e9422d9412c92c2b6422a6362963528634276322662a25620243412332a2231e2131d203141f0411e0291d01e1c01d1b0121a0111900818c381792d1692c1563714636136351262011337103350f32b0e3270d31f0c31e0b3150a31409037080350702b0601d050130401203011020080103f0003b,52,0xc0482c1207048081200048300f0b03c1c0f0683c080f0183c300c09830080c01830000c0c0282c0a09828220a02028060a0c0082602070081a020c05c2c170685c06170c0502c14000502612088481a1201848260f0883c000f0b030220c070301a0c070281a0a000282c02088080802018080002,0x3f800000000000000000f800003c78000001f03c000f1f07e0fc03870e0ffe000007f000001ffc0000fe0000003c00001f,0xc610c23300810b55caba24428400a2044c181424200501122c1808010000810210008310066408218000c8103c018670c0489027⟩
def c115 : List (Nat × List Nat × Nat × Nat) := [cutFact d37,cutFact d84,cutFact d34,cutFact d69,cutFact d79,cutFact d27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r115At0 : treeBlock 0 256 (checkRoot d115 c115) = true := by decide +kernel
theorem r115 : treeBlock 0 256 (checkRoot d115 c115) = true := r115At0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n115At0 : treeBlock 0 32 (checkNode d115 c115) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n115At32 : treeBlock 32 32 (checkNode d115 c115) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n115At64 : treeBlock 64 32 (checkNode d115 c115) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n115At96 : treeBlock 96 32 (checkNode d115 c115) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n115At128 : treeBlock 128 20 (checkNode d115 c115) = true := by decide +kernel
theorem n115 : treeBlock 0 148 (checkNode d115 c115) = true := (@treeBlock_merge 0 64 84 (checkNode d115 c115) (@treeBlock_merge 0 32 32 (checkNode d115 c115) n115At0 n115At32) (@treeBlock_merge 64 32 52 (checkNode d115 c115) n115At64 (@treeBlock_merge 96 32 20 (checkNode d115 c115) n115At96 n115At128)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b115 : Lower d115.mask d115.roots (resultWord d115) (d115.fuel+1) :=
  certificateLower d115 c115 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b27) b79) b69) b34) b84) b37) (by decide +kernel) r115 n115

def d116 : SearchCertificate := ⟨32471070,[30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280],7,0,1,1,1,1,0x0,0x0,0x0,52,0x70541a150205406150c0482c1207048081200848300c09830200c02030060c00830300b0b02c260b0882c080b0182c3002098082002070081a020c05c2c170685c06170c0542c15080540215098482212080481a12018482c0c088301c0c06830200b0702c1a0b0082c2c02088080802018080202,0xf000003fc000000000000000000f80003c3e000007e07c001e1ff001f803c01e00f8000003e000007ff80001fe0000007c00001f,0xc41843301010ab6956a2204845004084c062420400a0111181800920100c812100306300b8908c20000c8046c0318e180442027⟩
def c116 : List (Nat × List Nat × Nat × Nat) := [cutFact d87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r116At0 : treeBlock 0 256 (checkRoot d116 c116) = true := by decide +kernel
theorem r116 : treeBlock 0 256 (checkRoot d116 c116) = true := r116At0
theorem n116 : treeBlock 0 0 (checkNode d116 c116) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b116 : Lower d116.mask d116.roots (resultWord d116) (d116.fuel+1) :=
  certificateLower d116 c116 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b87) (by decide +kernel) r116 n116

def d117 : SearchCertificate := ⟨32472000,[960, 30720, 983040, 2164800, 4329600, 8659200, 17318400, 31457280],7,0,1,1,1,1,0x0,0x0,0x0,52,0x70541a150485410150c0482c1207048121203048300c09830200c04830100c03030300b0b02c260b0882c120b0402c30070981c20070701c1a070c05c2c170685c10170c0542c15080540c15098482212080481a12040482c0c088301c0c06830200b0702c1a0b0302c2c070881c12070401c0c07,0xf000003fc000000000000000000f80003c3e000007e07c001e1ff001f803c01e00f8000003e000007ff80001fe0000007c00001f,0xc41843301010ab6956a2204845004084c062420400a0111181800920100c812100306300b8908c20000c8046c0318e180442027⟩
def c117 : List (Nat × List Nat × Nat × Nat) := [cutFact d88]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r117At0 : treeBlock 0 256 (checkRoot d117 c117) = true := by decide +kernel
theorem r117 : treeBlock 0 256 (checkRoot d117 c117) = true := r117At0
theorem n117 : treeBlock 0 0 (checkNode d117 c117) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b117 : Lower d117.mask d117.roots (resultWord d117) (d117.fuel+1) :=
  certificateLower d117 c117 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b88) (by decide +kernel) r117 n117

def d118 : SearchCertificate := ⟨1048575,[31, 992, 31744, 33825, 67650, 135300, 270600, 541200, 1015808],8,0,1,1,1,1,0x0,0x0,0x0,52,0x181c02070001c2605088142005070141a05020140605008142602080081c02068081202040080c02098482212080481a120404806120983c220f0803c000f088301c0c06830200b0702c1a0b0302c020b070281a0a0002822070481c10070301c1205040140c05000142202020080602008080002,0x3ff000000000000000000000003f0000000e01fc00e01e1f00000001f00001fe000f00e1e00000000ffe000ffe0000001fe0001fc0000001f,0x1c1838e9010101295208488908814287024448408001048010104428482130242200000100202103060406cc0000001c20020fc0e0e001101202f⟩
def c118 : List (Nat × List Nat × Nat × Nat) := [cutFact d100,cutFact d107,cutFact d78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r118At0 : treeBlock 0 256 (checkRoot d118 c118) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r118At256 : treeBlock 256 256 (checkRoot d118 c118) = true := by decide +kernel
theorem r118 : treeBlock 0 512 (checkRoot d118 c118) = true := (@treeBlock_merge 0 256 256 (checkRoot d118 c118) r118At0 r118At256)
theorem n118 : treeBlock 0 0 (checkNode d118 c118) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b118 : Lower d118.mask d118.roots (resultWord d118) (d118.fuel+1) :=
  certificateLower d118 c118 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b78) b107) b100) (by decide +kernel) r118 n118

def d119 : SearchCertificate := ⟨16236015,[15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640],9,0,1,1,1,1,0x0,0x0,0x0,52,0x181c02070001c2c05088142005068140605008142002068081002030082c170685c10170185c2c15080540c15008542c14000502212080481a120404806120883c200f0003c2c0c088301a0c0802c1a0b0302c020b06828000a0b01c22070401c0c07040140c05000142c02088080602008080002,0x7fe0000000000781f000000e0780001c0f1f000078003c0001f80060e030e0000001fe0000000000001ff000ff80000000fe0007800000001f,0x100444010081083338070522841804450980c1844c838842c14220000202010210c40218ca0408022200405200000191020083c0e1808a1205027⟩
def c119 : List (Nat × List Nat × Nat × Nat) := [cutFact d110,cutFact d111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r119At0 : treeBlock 0 256 (checkRoot d119 c119) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r119At256 : treeBlock 256 256 (checkRoot d119 c119) = true := by decide +kernel
theorem r119 : treeBlock 0 512 (checkRoot d119 c119) = true := (@treeBlock_merge 0 256 256 (checkRoot d119 c119) r119At0 r119At256)
theorem n119 : treeBlock 0 0 (checkNode d119 c119) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b119 : Lower d119.mask d119.roots (resultWord d119) (d119.fuel+1) :=
  certificateLower d119 c119 (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b111) b110) (by decide +kernel) r119 n119

def d120 : SearchCertificate := ⟨24895223,[23, 736, 23552, 753664, 1082401, 2164802, 4329604, 17318416, 24117248],8,0,1,1,1,1,0x0,0x0,0x0,52,0x801c1c070201c02070001c30050b01426050881420050701408050081430020980820020700812020300830150b05420150305402150c0502c1400050260f0883c200f0003c2c0c088301c0c0802c1c0b0302c020b07028000a0b01c22070481c0c07048140c05000142c02088080802008080002,0x1fe0000000000000000000f807e001c0f1f00001f003c00007f800fe030e00000001e0000000000001ff000fff8000000fe00007e0000001f,0x60418c1008106536d090522840280084980c18904927042c142080000220102181c3041ca0408402080005200000006200083c03818012205027⟩
def c120 : List (Nat × List Nat × Nat × Nat) := [cutFact d101,cutFact d112,cutFact d113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r120At0 : treeBlock 0 256 (checkRoot d120 c120) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r120At256 : treeBlock 256 256 (checkRoot d120 c120) = true := by decide +kernel
theorem r120 : treeBlock 0 512 (checkRoot d120 c120) = true := (@treeBlock_merge 0 256 256 (checkRoot d120 c120) r120At0 r120At256)
theorem n120 : treeBlock 0 0 (checkNode d120 c120) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b120 : Lower d120.mask d120.roots (resultWord d120) (d120.fuel+1) :=
  certificateLower d120 c120 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b113) b112) b101) (by decide +kernel) r120 n120

def d121 : SearchCertificate := ⟨29224827,[27, 864, 27648, 884736, 1082401, 2164802, 8659208, 17318416, 28311552],7,119,7,12,13,5,0x39a0073200e62030ba03d38072680e4a0349203924072381a4301c82068f4ca1d1943903472650e00d1b994360346c650d40d1a814323285e678b0cf1580e2b63452068981012ca0226353c05478d00e9941d32838c686d8a4d1a11a32a3465268ca0d01b1a3403265064100c81a1932830068618a4b1a1163292c08458ca0a8201504028c6a4cd0898211303526c6848d00902612040240684807090081263422668441008b1a103402008040ca073240b328160682e50033260634c0c680181303020060340d282164d42b27056360ac6a158d029a7053420a68214d002827050420a08214100281b050350a06814098280f050120ac6810d002020040340801010d0018200333404068085fc00bf0017d002f6005dc003f80,0xd106883441a20d106883441a20d106883441a20d10670f343981cb0e507243901c70e3071818c0c50e2070c3860c3061830c1860c20e00afc37c1bd0de82f03761ba0db12d43681b215886bc55c1ad0d682b03580ab0d506a43520a9054069c34e0a22ce966c53229714a8a4c5260920c8864032008f0c70630514288143861830a1840c1860830407f1be0ddcaea271233a988ac025c229293889824b0a3151048613e29b9cd066232f11688b405a02a19500a805402a0119c3e81450810308180006,0x76034e8051d4073b0147601ce8051d4073a8147501ce8051d007398147301ce6061c80d360146a01ce0069b40a2f8086f034d603980043701b7102ae403da403b880e6f028e0069b80a3800e6f034dc039b40a3680e6c034d8069ac0d3580e6a034d4069a4cd3402066034c805188043499467040c2069940a3180868328ce06998ca3081a64328ca06990ca3181a62328c2069800d300145f034be65170022f1945d034bc679700a2e99e5c01cb6c816d8d2c81a5a040b406964102c49a576347c0696250289a045040aa68140cd25820440347a0513cd0208144e34086080cc0d1900e57635a86854ccda919acd334940851c0dab0153a01a6002554d02a1944904084068f00a2999446034a4c68bc101d81a2e010a2c5340d0a79954e3299a6512010a601b4002a72034c404a59a04a32892081200d23994460347e069158a621a14332984084bc0d60994400407e080f98d5e9a13332978084ec0d5d31a3934070098dc101b01a3501c68020cd8d1919a3104060c68bcd0170202d33456010b4ca150042c64856650a80d14ca02864c4e69898d01282624040460688a5050c9aa064e3ec6c798d4eb1a1c34e3668468d04c9a01804e2e08458104a820140362606a480d088131001e1e024398d069a00c040160682802049a0080400e668180d028bf8417e062fa085ec08bb8007f,52,0x482c100b0202c060b0002c300a09828200a04828100a03028080a01828020a0c0142605080141c050681408050181402050c05c1a170405c06170c05420150305402150c050001409848201206848101201848260f0803c000f0802c1c0b0682c0c0b0082c1c0a06828000a048141005030140005,0x3ff000000000000000000000003c0f8000f800003c00f8007fffc030707f00000000ff000fffc000000ff00003fc000000f0000000000000,0x402022200000a693522284448504829c0382240124841c42982080000010101103018010c68000000610020660c0e000881010e381c1c4509091⟩
def c121 : List (Nat × List Nat × Nat × Nat) := [cutFact d102]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r121At0 : treeBlock 0 256 (checkRoot d121 c121) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r121At256 : treeBlock 256 256 (checkRoot d121 c121) = true := by decide +kernel
theorem r121 : treeBlock 0 512 (checkRoot d121 c121) = true := (@treeBlock_merge 0 256 256 (checkRoot d121 c121) r121At0 r121At256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n121At0 : treeBlock 0 32 (checkNode d121 c121) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n121At32 : treeBlock 32 32 (checkNode d121 c121) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n121At64 : treeBlock 64 32 (checkNode d121 c121) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n121At96 : treeBlock 96 23 (checkNode d121 c121) = true := by decide +kernel
theorem n121 : treeBlock 0 119 (checkNode d121 c121) = true := (@treeBlock_merge 0 32 87 (checkNode d121 c121) n121At0 (@treeBlock_merge 32 32 55 (checkNode d121 c121) n121At32 (@treeBlock_merge 64 32 23 (checkNode d121 c121) n121At64 n121At96)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b121 : Lower d121.mask d121.roots (resultWord d121) (d121.fuel+1) :=
  certificateLower d121 c121 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b102) (by decide +kernel) r121 n121

def d122 : SearchCertificate := ⟨32538623,[31, 992, 31744, 1049633, 2099266, 4198532, 8397064, 16794128, 32505856],8,0,1,1,1,1,0x0,0x0,0x0,52,0x201c06070081c00070c0142c05070141a05020140605008143002070081a020480810020300830170b05c1a170405c06170c0542c150305402150c0502c14000502c0c070301a0c0702c1a0b0302c020b070281a0a000282c070481c10070301c1205040140c05000142c02020080602008080002,0x7ff800000000000000000000007c0000000f01f800701e1f000003c0f00000fe000380e1e000000007fe000ffe0000001fe0001f80000001f,0xc106334010108a9a42228890841451c01444840400211401010202080c0302421000000802021030c1003cc0000003888020fc0f0e004481202f⟩
def c122 : List (Nat × List Nat × Nat × Nat) := [cutFact d104,cutFact d108,cutFact d112]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r122At0 : treeBlock 0 256 (checkRoot d122 c122) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r122At256 : treeBlock 256 256 (checkRoot d122 c122) = true := by decide +kernel
theorem r122 : treeBlock 0 512 (checkRoot d122 c122) = true := (@treeBlock_merge 0 256 256 (checkRoot d122 c122) r122At0 r122At256)
theorem n122 : treeBlock 0 0 (checkNode d122 c122) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b122 : Lower d122.mask d122.roots (resultWord d122) (d122.fuel+1) :=
  certificateLower d122 c122 (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b112) b108) b104) (by decide +kernel) r122 n122

def d123 : SearchCertificate := ⟨33522687,[31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856],8,0,1,1,1,1,0x0,0x0,0x0,52,0x81c00070c0142c050981422050801408050181402050c0082602080081202040080c020c05c2c170405c06170c0542c15080540c150085430140b050001409848221208048101201848260f0883c200f0003c2c070881c12070401c0c070481410050301400050b0082202020080602008080002,0xfff00000000000000000000000f00f80000c03f000007c3f00000f80000003fc00070783c00000000ff8000ffc0000007fc0003f00000003f,0x3020cc6004020293488484120800823001809041400442426030824903821048240000010080410e18020e720100007210101f80c1c010908804f⟩
def c123 : List (Nat × List Nat × Nat × Nat) := [cutFact d109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r123At0 : treeBlock 0 256 (checkRoot d123 c123) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r123At256 : treeBlock 256 256 (checkRoot d123 c123) = true := by decide +kernel
theorem r123 : treeBlock 0 512 (checkRoot d123 c123) = true := (@treeBlock_merge 0 256 256 (checkRoot d123 c123) r123At0 r123At256)
theorem n123 : treeBlock 0 0 (checkNode d123 c123) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b123 : Lower d123.mask d123.roots (resultWord d123) (d123.fuel+1) :=
  certificateLower d123 c123 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b109) (by decide +kernel) r123 n123

def d124 : SearchCertificate := ⟨33553439,[31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856],9,717,10,13,16,5,0x18d2bc00856c040ad06515700a2ae31a53431ca680394d00d29501a51c034a1c6513f0d025149ac9294c90008120250a3602146c04c8d40211aa532343264666348ccc631918a6323194626298c52691418d22819a4500348a127d12a4d6251a044892c880c810f8d321619442c31c8580210b25321549642232884587905a4b20b49641431c7f5280fd98a1fb1943f60287ecc62fd0d01f94a03e494c7c4684f68109ed4a63d894c7a4050f48d01df4a63b4342750084ea2531d30153a494c73c050e78d01c81a1384042709298e080a9c031a37a3406f4680de0d09b74a636c6346cc098d98071b319436494c6b8050d71881a019a32832964d258c298d18431a2f431c5e8038bd30e17461c2de3365bd280b699016c4a02d66345a8c80b499016819a2c8c3858806cb11901604a02be640571278ada5015a0082b292c55c668aa98d15461c29404051d2589c80713831426064c4b98b0938131277a624c94047cc9c8d8d391b62c23433646469c8b3d15157a222ac434558708a8d091562c22862844529888250910314220c3843d28287a4dd0f496a1e92c43cc5487b0e10e4a0a1c9374392588718a90e19521c94d43529886a4f90d49aa1a02a4340508680710d62c212334424650848ca1061a71fcf453f5e887eb10cfd61f9fac393f58707e8d08fd0219fac583f12987d30e0f84a61f06343e0c507ba530f64a11ec6283d98727ab0e0f54a09ea9373d52667aa4b4f54961ea6363d4c547a8cd8f50159ea3343d18b0798cd0f361c1e494c3c8050793160f119a1e26283c0650783130ef0261de9403b8050770070ec00e1d634e3a9e8a74bd10e94a19d293f3a468474810ce96261ccc583958b0722530e34a01c4c4c384c80709880e14a61c0c4c37d89a6eb130dd19b1bac583706686e0130dc1941b6f583698986c8130d94a01b034e35de8a6b3d10d61a11ac04335928069a530d23141a494134525a68a4b0d13151a202b344668683134cf62619e33633c66867b160ce19a19c04c338c5066b130cc02619894032c050659938c9027192c5832006c63bd60c532018ac4d311898620cd8c419a18894030cc98618160c3014186634308668608ca0c1626980c4c30066c600cd0c0194180031300060603160bf19a17e3282fc0985fb130be3201700322d0c6a5998d0b349616292c2bd258558c78a918e15292c2a0c56541884a831015001e2a0038531900a131a94064027c6384f98d49e49a93a92c274c6a4e98809d00f13a01c2752584d988099496124c3824187047a4b08f31491e62023c66c478ca88f19411e31e23d870470c708e62410af4420c68441a5307d3140fac381ede883c30e47761c0ee6371dcc663b80dc774a00e894c1cd298391904713200e26201c4c68380c50704a08de9401bd2583798d46f3100de3351bc668378ca86f18a0de92c1b8c6a3718806e18f0dc9411b528036a4b06d3100da31e1b58983625306c0200d8c4c1ac6383581306b31a8d46341a8c40350c506a0090d4f441a0084343130650260c892c18cc543180d4630128c69411892803124b0623150c402518989830a530613140c2c3815066c2a0cd05249609ac3812806c25190049014090c3811c66c238cd04701888e334119870228cd84502088a031114cb42249444392808664e10c69e21b1304062607e9340fd8b01f24d03e62687ac390f58701ea4d83d19b87ac4d0f18821e30e03c49b0786360f0c801d98d03b7ac874f580e8c841d19003a31a074f440e589a1cb13039621872c380e526c1c98d83919b0723340e46501c8108397b20706400e0c681c0d603849a06e6340dc6501bbd60361ac06cc4c0d46681a8ca0357a2868f440d189a1a313034621868c380d12841a24d8343210686360d066c1a0cd0340268680430d00841a00dc3401b0680110d00101a0ca0330260660340cd89a19313032620864c380c92821924dc3249686492c0c8c6c1918a83219b06432a0c809a1901043201b8640360c805619004432004064c4d0c589818b1043161c0629360c466c188cd0310268620410c406e1880d8310088620080c5eb2183d60303210606400c0c68180d34301a606033d0c0678180160300260600420c00381800f82d4a08589400b128215a5002b3150566280ad26a1524b42a49605432a0a9870148ca02961c0503280a187013a4dc2749684e92c09cc54138ca82700e04e3280980981331042561c04a9410952581298a82531404a32a0946501280702561c04804c091258118070234a004094007cc500fb0e41e61c03c9370792580f18d81e31503c3360786540f49401c7a2836f4406c6860da500184a002e62805d8700b24d81662682ac4c0558700aa4d8157ac028c580512680a0d30144a082694004d2580998a8134a082494004926a0924b01231a82462b048c420918801219502431e0480820900d41201582401f04801009313411626022c3804526c088d041119882204c0440800880d81162601cc4c03526806bd100c4a101893403187205b0e00b49b01633702de880519080a3200146400246b004bd1008321010c3801c66c038cd0077a200c642018c80030d340619e80c04c018084030070067ac80af58015e9a02bd100562100a942014c840299000531a00a35901469a028d30051a180a34201463a028c500502600a0420140680280a00500900ac410118720230e00449b0086360106500201340402080804001006e0200d80400880800801188201b0e00349b00663600c0800180d803626804c4c0098820130e00249b00463600869a010d040219b804314008050010048027a6802f4400588400a5080132100264000469a008d0c0118e8023140040240085fc000bf00017d0002f60001fc00,0xb9a0b9a0b9a0b9a0b9a0b9a0b9a0b9a0b9a0b9a0b9a0b9a0b943b921b920b920b901b8e1b8c1b8c0b8c0b8c0b8c0b8a1b8a0b881b880b880b880b880b880b842b840b821b820b820b820b820b820b820b820b820b820b820b820b820b820b801b7e1b7e0b7c1b763b741b740b740b721b701b700b700b700b6e1b6e0b6c1b6a1b6a0b6a0b6a0b6a0b681b661b641b640b640b621b620b620b620b620b601b5e1b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5e0b5c1b525b4c3b4a1b4a0b4a0b405b384b304b2c2b2c0b2c0b2c0b282b280b242b221b220b201b1e1b1e0b1e0b1c1b1a1b162b160b160b160b160b141b140b140b140b102b0c2b063b003afc2af82af23aec3ae63ae60ae60ae60ae60ae60ae41adc4ad82ad80ad04acc2acc0aca1ac62ac22abe2abe0abc1abc0abc0ab82ab80ab61ab60aae4aac1aac0aaa1aaa0aa62aa41aa40aa40aa40aa02a9c2a9a1a981a961a960a960a960a960a960a960a960a960a960a960a941a940a8a5a843a802a7e1a7e0a7c1a7c0a7c0a782a761a741a721a720a6e2a6a2a662a641a621a5e2a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5a2a562a560a541a540a521a501a500a500a4e1a4e0a4a2a462a422a401a3e1a3c1a382a380a380a380a380a380a323a2e2a2a2a281a280a280a242a202a1c2a1a1a162a122a0c3a082a061a060a060a041a021a001a0009fc29f639f419f219f019f009ec29ec09ec09ec09ea19ea09ea09ea09e819e809e809e619e609e609e419e409e409e409e409e219e209e019de19de09dc19dc09da19d819d809d809d809d619d609d609d609d609d609d609d609d609d419d219d019cc29ca19c819c809c619c609c609be49bc19b639b419b029ae19ac19ac09a639a609a609a609a41990a990098e198c198a198629841982198209801980097c297a197249720970196e196e096c196a1966296229601960095a395a09581956195419540954095219520952095209520952095019500950094e194e094e094e094c194c094c094c094a194a094a0948194809480946194419440944094409440944093c4934492a591c7910690e190a290628fa68f438ec48e258da48d438cc48ca18c818c618c418be38b838b618aa689e6892688a488628803876586a68624860185a3856284c583e782e881e8814580a580627fa67f627f037ec27e447de37d837d427d407cc47c827be57a0f79c279c0796379037884784277a575b07562752274c37463742273e273a2736273417321728570af70817080704270216fe26fc16f826f236ec36ea16e816e046da36d816d616d226d016c846ba76b816b806b236aa469a8696268c568636841680267c2674466866604656564c5646363a6630562c2628261a76124610160e160a260a0604360215fc35fa15f435f025e655dc55d825d615d415d025cc25ca15c815c425c025ba35b055ae15ac15a635a4159e359c159825961590358c2580657e157c157a15781578057805761574156e356c15682564255e354e854a25481546153e45383538053615360532252e25283520451c25182514250e350a2504350214fe24fc14fc04ec84d4c4d214c854c044bc24b824aa74a6248cd4806474646e3468345e54583450444c24463442243c3432542854223422042204220422042204220422041c341c041824161412240c340824061404140214020402040013fc23f633ee43ea23e433dc43d823d043bca3a4c39a539053808372735ea346c32cd31e730aa2f2c2e282d472c862bc6295428e3269324ed234d22862223214720671f681e2a1dc31d631c871c421b291ae21aa21a621a4119e319831888188017a716c7166315c514e7148313e51307124611a50fcf0ea90e620de40d830d420c480b670ac50a4409e30983088805f5044d0386020c00ab0005,0x584028b10039618042cc014598034b30c69650072cb008594040b246516400a2c201458e340b18681628102c731a58c31cb140396200a2c401a588034b0c0516180d2c301a584028b080696100d2c101a582040b046514f00d2c019a556034a600514800728800857c334a90069478072bd01a580340a1c0694a80a28e00e500010b006814300d29401451a01ca140814980a28c00e4fe010a10081458042bf1a0578034afd26b5d80aab801a56e036ad80695f24b2b401a57c94caf40815900d2b849a56e028af12855d810ab319457404cae40215c2532b601456401cadcc995b18d2b5318d68629accc653d98c2b2314cf4040a480514500727902052201ca24021560d02b149a560634abc6695700d2aa31a540034ab527d5624d6ab01ad0e029aac6814300d2a931455494ca8c6515524b2a9314552640a886394280d6a319a53e034a91259540d32a719454c31ca94021522532a219454692ca88651420102a04a653e028a858795024b29f4964f40409e40814f0c729d4a0538628a646994d8ca29a014532631a6006b4a80a6981a0528034a5cc514b18a29731a52c620a5d2814b25329301ad26334a480694a8d0a9402152694ca440514901029102052494ca440514800d68e014d20340a340694600d68f49651e94ca2c081460cd28a01a51c342a340854625328901451602aa280814481028a4a6512028a1c6694401028001a510340a18069428d027f020508040a146693d00d2871a150c042a152993c80a2840154fc340a0c0994101328100e506634a086813e8102811a04f80409ec6693f8cd2801a14fe94c9f804b3d80927e31a4fa04c9f00393d8ca27a0204f20409e92993c80a27700e4f001c9e0c413c1882770084ec0109d80393b80727719a4ec3299d46393a8c72754964e86349980692d80426500e4c401c9780513824b26f3154cc035978011370c727331a4e431c9c40393280a26b18f4d431c9a4639340c727061c4c801d974011348ca26f61c4da6299b0c41370cda6b194cd43289a06293180a660008cb80089b52813619026b4a04d463499c06b349902683204ce31c99c6692f8042620144ccc38990c41318c7a6501b4c864098d2813100d2623204c293c9806393025025f0204be0109792592e8c525c0094ba334970c692d81025a01a4b6c389680812c80425901a4b00409652592c00724d1a04560407f8050f100724c1a645404c7f4080f080d25731449634c8a4098fe0101e001a4ac34194466b240cd22401a3f202877c038e4004a563264a034088c080fc00d1de01438e0107740512918a1f301448c340874081278d06451a04380407bc050ee0071c6009486340868080ed80725561c48234085c080ed00725562c47e3409500990a0101d900e4a6f4c8f86690980d1d800e47a340844080eb80724e1a641e04c758038e280423b1a04a46348e46691c0d02524a046e3408b0651070101d500e3720106e00212799022f1a038404c7b4068ea00a1b70084a264e94069ce08101ec01a3a60286d802127b1622e19a38004c7ac050e90071b500849c3366fc080e88071b400845a3366cc02124b1324219a47832891d885268d3a4519a4763288d8085263d164b7a2494c43925871240d0a3501b48ec589106691d0ca233020472328918c511c0cd24319448c6288dc63922a532444a147063490cc5119010a4261c48294190126f1fa4b63e49647a62a8c406d1e30e23b4a0c749378e52591c18aa371954600368000551b2536354a646893e6c527919a4d6320154620288c0039178d32080263d4034740050d800422e1a640e04c7a4050e78071af00845a34c6b802117b1622e19a45a3286b4098f400a1ce00e40c040734039160c72050203ce01c8b0650ff80a2040203ca034730050d60042030203c802872c0390100d1e301439401c804068e480422662c44064086466905810225626430334889885158d3a1c19a38404182006b153d16297a2450c4389d87f1330e62561c44293687cc6d120d0a23021c1a03782806ce080d604008c040088898b10d8cd2214a643c6348486510e98a21a19440c0288818710fa5321e31a420328874c510280a21c4a6436942868c50e0010607014c32c398618710ba5061649bc2a93385125b09a4b21231b42262a84066d0701060c01bc120366fc06b0780ae0100441c33480c02106b1620c19a416c388292990480a20862c40e3346b40990318a205194408c4c80c099012502010144000407fc051000071ff00e3ec9357f869cf78cd1ed020bd40357f5e8afe3d11fb4a1bf493f7dd26afaa4b5f44963e462a7e4684f70ca9f8021bd8035798056f28045e30043e66347dd898f898a1f662c3eac587c0c50fa2531f34a03ce0287c9898f89901f03103de94c7ac082f480a5ee6263c80107b589af63131eb19b3d00367a98b0f48cd1e80263ce328799eb0f2b131e40263c694078869cee0cd1d4020ba0035785e8af03d11df1a13bc04374c06ae60045ca0043ba934775280ed8ca1cd0143b894c76cc50e90105cf014bb494176525aec24b1d73153aa04174406aeb00adc90043aa33472c020ea3135d36263a4336744668e700d9d062c39e334738098e698a1cc62639604c729280e480a1c632038434c6dc098d80101c8327388341704680e38139b602035801c7198b0e00d31b502635e03470c682df8d01b902636804071406cdf0cc5ba19837004c6cc080d700d9c47ac3866406f4678e13135c162637ac3e70066cdf8cd1ad01b37c9406f4c98d90d31bc02c3760286e8c68d88d01b919a3703286dd89adb3131b519b3683346cc650d900c5b1018360c586bc668d70ca1ad026358c4c6a8650d598a19c0143566286a4638cd00a1a818e356640690080cc8071a301a35232a6a0650ca80a9a001a32802869c082d500c9a6014b3e028640010d498d5a831a33c03464c03cc90071a719432201069d258d30ca1a649633a02a695258d10071a100e34001c695258cf8071a418f34631c69063cd18c719e00834492c684c56d018859f31033c01e674080ce80719b31433032865c038cb00719c314334328654038ca00719c32033231c66cc6acd19019918e326010660c6ac900419749ab2c92c654c6aca18819300f32401c644098c8a4b19000e320620610068c60cd18f49631c62a614654c58cd18f49631432a620654c38ca18e61c30c336610638c6b0e18c496316629628c40c48cd98819530e32861863cc2b0e18418e2fa0345f0068c10d057e18a2f6034548024c08cd1780142a20105c4038b300a14e008306c48534020c00cd162014294010609e88c08d0961014292010580050a400417f19428e010574050a28041801a02b8028510020bf8d014300830094c5fcc50ad80715700e2fcc38558038aa80717d7a22ec6295d0c40b78c795d020ac4035570052ab80217c61caf6c385e8c6ebc98cd77314aea6215ccc40b70c797801bac202956803eab0021711942e46205b463cb3010560014aaa0085dd280b50c796918e2ca0415d9298b40c71754a62ce31c5d0c82b99901723102e031e590082af80a5540042e26345c0628b7a5056e4a02da92c5b0c6ab598816a19aad23345a0654b38c5163020abc035564022a980215d4a0acc92c594c6ab218816318f2b001e589282b0a501604962be62057863cad80a95d6262b894c56c080ad31315918e2b004c55cc6aab18d1553102a831454c024a281314a020288034549e88a80cd551021292034538098a400d14d02628e04050c050a831314c02629634c518680a78131454a0a9c92c534c54a600d54b012a94941525280a424b14731528c025515898a22531433142843354fc6289f0049411a627a0104e8020a00cd139008284c3850466c9c0041401a626c0105006689a80413400827e92c4e80809a8071390262680404d80689f30e13c1a0a700404f406c9e19013300e26e34c4c86509d80a13a61c2723364e06689b80c5341a026c3344d58709a0cd933020a640314c4cb49499012231a23634d454698858d04fd0261d203435805064804930928a5f2504b8c9c968d3d1a1a0a2834041063a810c50fc0201d00343540506400492c620256940484c687380d0d40142406344486807d0100e601a1a60284b18989524d11f320250634444698838cd0f80261a40284ad8989524d11e31422034c4186687b0130e1014252c5847d2809424d1191a6a1e34c42866a7a8130df0141a201c31c02493b1352661ca4ac3849126c8e8d35181a0a1c34048c66e808c50f40201a001c31802491313521620a40c3847d26c8f18d91c1a6a2e341434680848cdd0519b2003143b006c6280491d32023863440c638798130dd01a19e0283000208dbd651a7ac232642460c808b98d1081a118604c3700686700a0bf00822cf4445589a8a313113621a24c3844526c8818d90f19b21c334434650860108eb01b216f64428c808498d1081ac1e005836c0686680a0be00820e934418c68828ca0ef0261d4034368050660071047ac2063583b80986c00d0cb01417a010409898808cd1001941da04035c050650070ff7a29fcf443f589a7e3130fb6219f4c383e52847c24d8f73211ec6363d466c7a0cd0f30269e40433c4084618104f001b9de0363b8022768020ec1941d604c3a806874b134e86261cec4139987072a504e449b9c692d3892587098d8e03151be3363786546e8134dc0209b603736806c6c80acd80089ae00835989a6ab130d46209a6c3834926c688cd8d019a19e04d3380826680dccc01b19601132801064bd64c87ac18e642318c806298d0c41a698634c30867a608cf0c002c17e04c2f80845e8070bb49b1749342e4c6c5c18d0b51941440362d0650558100a101a1663282c409a5e00f8af01a95403426c0224c8020bb4a09749402dcc545b18a0a902014002a27c0505ca504b84a016e62a2d8c50590c70a802013c02a2740505aa4d4b449696692c2c8654580104ae01a94e0342980564e00a898004162c382c06504d0040af61c15c32829406c56b0e0ac49b95692d2a92585498a8a819514e01c298650528130a4620946c3828928250a4b0a031513e6282786544e8ca09c00e136c382680984ca4b09800e12e934258c684880d0974a012a62823c0804b25009531411a04025187249b0e09249b92292c240c6c4798a88e19b11a32a2324a03f8d34831a08fc3351ec6283b80a068009116f45229e88448d0c8219a8f43141d80503380488849a10e6341d4050428d348119a8f23141d0050330048884a010c62821069a400d047d1948f031419402443a500863140de01c1fd89a42b0e08449b0da02818802041b13482626102c3820126c3e0cd86c0140c20101fdeb03f31607d49a0f834c1ac0503000407b4a08f49401e52583c18a86900e0ee9411d92803aa4d4744960e66351c8c56389884703100de32a1b863c3681046c01a8d602b1a803e348020686268cec4c19987032a4d8641a08c63311880983081006001b0bec401792802a8d045018e89c31412c0242fb1305d49a0b46341798982ea4d05c7a20b69421692682a0d344f1a08a43351346282500485961c8b0c3815d26c298d045619b8983141240242abd10543210a66401446842300404f3260a46401446b0228040507a209e6421100202730e04d19b09833412de882519084932009034d11c67a2301304502108801c10deb2213d60417a6880f440fd8841f25083d3210786400ecc681d0d64391a687034c0dc6861b0d083518e8683140cc0981901083101a0600280bc0241731042d61c858c380ad26c1518d82919405004d09c0821301002501b84803608c02211002021620840c3807d26c0f18d81d02003803606d89a0d313019620830c3805d26c0b18d8151a682834104c66e090c501101402001203de9a073d100d62101894202cc84051900091a681034301c63a030c500500900817f00c2fc0105f4010bd80007f,52,0x182c000b0c0282c0a09828220a08028080a01828020a0c0082602080081c020680830170b05c1a170185c30150b05420150085430140b0500014098482212080481a1201848260f0883c200f0003c2c0c088301c0c06830200b0702c1a0b0082c1c0a06828000a0b0082202020080602008080002,0x1ffc00000000000000000000001e03e00000003e00001e03fc0001e0001e003fc001c1e01c00000003fe0000ffc000001ffc0003e00000003f,0x3021998010020293511210490880826006024841400889098030024806084120240000040200410e180439c90100006400406d80c1c022422024f⟩
def c124 : List (Nat × List Nat × Nat × Nat) := [cutFact d116,cutFact d100,cutFact d115,cutFact d106,cutFact d113,cutFact d97,cutFact d105,cutFact d67,cutFact d15,cutFact d37,cutFact d87,cutFact d110,cutFact d84,cutFact d99,cutFact d95,cutFact d1,cutFact d25,cutFact d82,cutFact d21,cutFact d0,cutFact d49,cutFact d27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r124At0 : treeBlock 0 256 (checkRoot d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r124At256 : treeBlock 256 256 (checkRoot d124 c124) = true := by decide +kernel
theorem r124 : treeBlock 0 512 (checkRoot d124 c124) = true := (@treeBlock_merge 0 256 256 (checkRoot d124 c124) r124At0 r124At256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At0 : treeBlock 0 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At32 : treeBlock 32 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At64 : treeBlock 64 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At96 : treeBlock 96 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At128 : treeBlock 128 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At160 : treeBlock 160 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At192 : treeBlock 192 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At224 : treeBlock 224 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At256 : treeBlock 256 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At288 : treeBlock 288 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At320 : treeBlock 320 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At352 : treeBlock 352 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At384 : treeBlock 384 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At416 : treeBlock 416 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At448 : treeBlock 448 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At480 : treeBlock 480 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At512 : treeBlock 512 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At544 : treeBlock 544 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At576 : treeBlock 576 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At608 : treeBlock 608 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At640 : treeBlock 640 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At672 : treeBlock 672 32 (checkNode d124 c124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n124At704 : treeBlock 704 13 (checkNode d124 c124) = true := by decide +kernel
theorem n124 : treeBlock 0 717 (checkNode d124 c124) = true := (@treeBlock_merge 0 352 365 (checkNode d124 c124) (@treeBlock_merge 0 160 192 (checkNode d124 c124) (@treeBlock_merge 0 64 96 (checkNode d124 c124) (@treeBlock_merge 0 32 32 (checkNode d124 c124) n124At0 n124At32) (@treeBlock_merge 64 32 64 (checkNode d124 c124) n124At64 (@treeBlock_merge 96 32 32 (checkNode d124 c124) n124At96 n124At128))) (@treeBlock_merge 160 96 96 (checkNode d124 c124) (@treeBlock_merge 160 32 64 (checkNode d124 c124) n124At160 (@treeBlock_merge 192 32 32 (checkNode d124 c124) n124At192 n124At224)) (@treeBlock_merge 256 32 64 (checkNode d124 c124) n124At256 (@treeBlock_merge 288 32 32 (checkNode d124 c124) n124At288 n124At320)))) (@treeBlock_merge 352 160 205 (checkNode d124 c124) (@treeBlock_merge 352 64 96 (checkNode d124 c124) (@treeBlock_merge 352 32 32 (checkNode d124 c124) n124At352 n124At384) (@treeBlock_merge 416 32 64 (checkNode d124 c124) n124At416 (@treeBlock_merge 448 32 32 (checkNode d124 c124) n124At448 n124At480))) (@treeBlock_merge 512 96 109 (checkNode d124 c124) (@treeBlock_merge 512 32 64 (checkNode d124 c124) n124At512 (@treeBlock_merge 544 32 32 (checkNode d124 c124) n124At544 n124At576)) (@treeBlock_merge 608 32 77 (checkNode d124 c124) n124At608 (@treeBlock_merge 640 32 45 (checkNode d124 c124) n124At640 (@treeBlock_merge 672 32 13 (checkNode d124 c124) n124At672 n124At704))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b124 : Lower d124.mask d124.roots (resultWord d124) (d124.fuel+1) :=
  certificateLower d124 c124 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b27) b49) b0) b21) b82) b25) b1) b95) b99) b84) b110) b87) b37) b15) b67) b105) b97) b113) b106) b115) b100) b116) (by decide +kernel) r124 n124

def d125 : SearchCertificate := ⟨33554400,[992, 31744, 1015808, 1082400, 2164800, 4329600, 8659200, 17318400, 32505856],8,0,1,1,1,1,0x0,0x0,0x0,52,0x8028120a040280c0a0c01c26070801c1c070681c30050b0142605088142005070141a050c05c2c170685c10170c0542c15080540c150c0502c14098482212080481a1204048260f0883c200f0b030220c070301a0c0802c1c0b0682c0c0b070281a0a0b01c22070481c10070301c1205040140c05,0xffc00000000000000000000000f03e000000f8000003c0f800000f0003c00f07f00c1c03070000003fc0000f00000003ff000fff0000000ff,0x860ccc0200804d5288a109224208130060491200284450b00c092040308424090000000000000861c0239d2040018320040db00700011020043f⟩
def c125 : List (Nat × List Nat × Nat × Nat) := [cutFact d111]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r125At0 : treeBlock 0 256 (checkRoot d125 c125) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r125At256 : treeBlock 256 256 (checkRoot d125 c125) = true := by decide +kernel
theorem r125 : treeBlock 0 512 (checkRoot d125 c125) = true := (@treeBlock_merge 0 256 256 (checkRoot d125 c125) r125At0 r125At256)
theorem n125 : treeBlock 0 0 (checkNode d125 c125) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b125 : Lower d125.mask d125.roots (resultWord d125) (d125.fuel+1) :=
  certificateLower d125 c125 (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b111) (by decide +kernel) r125 n125

def d126 : SearchCertificate := ⟨33554431,[31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856],10,171,8,12,13,4,0x334a5334946357e6407c6407b9407a01c7a6206933468c386733667940613285e92c5d02a5d9405b640566405531c559355492c54635546205401e54620486404534045040433403f6403b635393353931439340383283802837940316282e92c2d32a2d9412a92c2a94129c4128c382832828c4c27628273282701c27c382493523642239352192c2163421f44206422062820f441f9351f92c1f32a1ff441ec381e6421e6281e3421e3281ec4c1bc4c1a6341ac4119c381933619c3818636183361801c18c4c1701c17c4116c38169411692c1662a1632a1601c166421394c129401192c109400f6410f6200fc380e9410e92c0e6410e6400e6360e6200e32a0ec380d92c0d6410d6200d3360d31e0dc410cc380c6410c6290c6200c3280c31e0c01e0cc4c09c4c0893408c4107c380763607c3806936066360632806f4d05f440593405634053280504205f4404c4304c3804942049360464204636040420403604f4d03f440394203642033280304c030420303403c4102c3802941029370292d0292c026360262a0232a0203602f4d01f4401c4201942016340134c013420104c0104201034012fd00,0xaf05782ba35d0ae0d6c6b435a0ad05682b41591ac85642b21590ac85606b01580ac055c6ae1561ab05582ac1560ab05582ac1560ab05582ac1560ab05582ac1560aa8d506a274e3a68d2ca907471a2950ca861430a1850c2861421a08d006801400a0050028013f19f0cf0a7633a19c14dc66a5332981cb8a5672a1948c9ca4a5241918c8864231e38e8c6ca30713589844862411208904446203100878c3861a30a3848c2420e5070830c1460a1041818c086040ff37e93f05f08f627a8bd41e64f12780bbc5d86eb1750ba09ca6df66d2b591a2acc5642314d846bf35d2ae09688af555a295940a9d34ca25151cc8a4441205d0027d33ac1c8cde66c333a9768ace4e8252119082a3a71a30bd44d21d90ac02e8034001,0xaa01caa010aa01caa334a901ca9010a901ca9334a7028a3034a831ca60288c01ca8328a50349702896028a8635a401ea7628a6328a501ca7640a6640a4010a5940a401ca201ea1028a001ca1328a3628a2334a031ca3620a2334a1c38a03369a0289f31c990289e0409801c9f3349b034950289d034940289f9409c0409301c9d01c9e3289e3289c0109d92c9c02a9b01c9b9409701c9601c9a628993289501c9401c9a6409831c996409831c93010979359692c95635946209301e8d0288b0288a01c91328926348e31c926209031e8902a8802891640903408f0408e31c870288e3408c3288d6288b3288931c8d6408831c8a31c8c6358b3358a31487012893408832887028866284e0288534070040866348433486940833407d3288432885628856288331c8492c8332a5c02a82934806347f3287c040590343d028819347e3286a040580343c028829418192c680407b02a809417d31c660407a02a3801c7fc417ec387d32879036530287cc4c7b6287a3287901c78c38726366b03677940756406e04078c38746366d0367793576642736347162a6902a7062868028759357492c736346702a72f4471642706286c042660286ff446e9356d92c6c32a6bf446ac38696426862867342663286594064640623285b04057034613285f0405603465c4c636345e04c5502864c4c636346031c5d04c5402862c4161c38603365c0405a036530285fc385e6365d3365c01c5bc4c5a01c59c4158c38579415692c5562a5432a5301c4e6344f92c4b62a4332a519365092c526424d6364862a476284132a3b0365194c466283a0345094045628403284f92c4c62a3902a4e9404d6414c6203f31e380284bc384a9414992c486414764046636456204432a3e31e3703643c384292c41641406203f3363e31e360363dc413cc383b6413a62939620383283731e3601e35c40349403263414034316342f340230401303435c4c339342e34c293342104c34c4c33934306282d34c283341f04c0e02832c4131c38306362c34027336180362fc382e9362d6362c328170362bf4d2af442993428634273281d04c26042150340b02825f4424c4323c382294221936206421f6361e0421d0361cf4d1bf441a94219642183281704c160421503414c4113c3812941119371092d0f92c0e6360d62a0c32a0b0360af4d09f4408c4207942066340534c043420304c0204201034002fd,52,0x40080c020c05c2c170685c10170185c30150b05420150305402150c0502c1400050261208848201206848101201848260f0883c200f0003c2c0c088301c0c06830200b0702c1a0b0302c020b070281a0a000282c070881c12070401c0c070481410050301400050b0082202020080602008080002,0x3ffe00000000000000000000003e01f80000000c000007807c3f01f00007c0000000e0780383c00001ff80000000000007ff80000000000007fc0c00000000003f,0x318c00400402021090412212088e00380910904108482600603040704104c048200020080080410041c724020100800201b30000c420100081f80021208804804f⟩
def c126 : List (Nat × List Nat × Nat × Nat) := [cutFact d118,cutFact d122,cutFact d123,cutFact d125,cutFact d117,cutFact d120,cutFact d114,cutFact d121,cutFact d101,cutFact d119,cutFact d96,cutFact d103,cutFact d93,cutFact d88,cutFact d72,cutFact d66,cutFact d83,cutFact d38,cutFact d70,cutFact d71,cutFact d124,cutFact d36,cutFact d33,cutFact d35,cutFact d18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r126At0 : treeBlock 0 256 (checkRoot d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r126At256 : treeBlock 256 256 (checkRoot d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r126At512 : treeBlock 512 256 (checkRoot d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r126At768 : treeBlock 768 256 (checkRoot d126 c126) = true := by decide +kernel
theorem r126 : treeBlock 0 1024 (checkRoot d126 c126) = true := (@treeBlock_merge 0 512 512 (checkRoot d126 c126) (@treeBlock_merge 0 256 256 (checkRoot d126 c126) r126At0 r126At256) (@treeBlock_merge 512 256 256 (checkRoot d126 c126) r126At512 r126At768))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At0 : treeBlock 0 32 (checkNode d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At32 : treeBlock 32 32 (checkNode d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At64 : treeBlock 64 32 (checkNode d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At96 : treeBlock 96 32 (checkNode d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At128 : treeBlock 128 32 (checkNode d126 c126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem n126At160 : treeBlock 160 11 (checkNode d126 c126) = true := by decide +kernel
theorem n126 : treeBlock 0 171 (checkNode d126 c126) = true := (@treeBlock_merge 0 64 107 (checkNode d126 c126) (@treeBlock_merge 0 32 32 (checkNode d126 c126) n126At0 n126At32) (@treeBlock_merge 64 32 75 (checkNode d126 c126) n126At64 (@treeBlock_merge 96 32 43 (checkNode d126 c126) n126At96 (@treeBlock_merge 128 32 11 (checkNode d126 c126) n126At128 n126At160))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b126 : Lower d126.mask d126.roots (resultWord d126) (d126.fuel+1) :=
  certificateLower d126 c126 (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b18) b35) b33) b36) b124) b71) b70) b38) b83) b66) b72) b88) b93) b103) b96) b119) b101) b121) b114) b120) b117) b125) b123) b122) b118) (by decide +kernel) r126 n126

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def target (r c : Fin 5) : Bool := (11836580 : Nat).testBit (5*r.val+c.val)

def witness : Circuit := ⟨[
  ⟨.or,[3,4]⟩, ⟨.or,[2,4]⟩, ⟨.not,[0]⟩, ⟨.not,[10]⟩,
  ⟨.and,[5,12]⟩, ⟨.and,[6,11]⟩, ⟨.and,[7,13]⟩, ⟨.and,[8,10]⟩,
  ⟨.or,[14,15]⟩, ⟨.or,[16,17]⟩, ⟨.or,[18,19]⟩], 20⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧ Represents target C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel


theorem noTen : ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 10 ∧ Represents target C := by
  let raw : List (BitVec (5*5)) := [0x1f,0x3e0,0x7c00,0xf8000,0x1f00000,0x108421,0x210842,0x421084,0x842108,0x1084210]
  let goal : BitVec (5*5) := 11836580
  have cert : Lower (fullMask 25) d126.roots goal.toNat 11 := b126
  have rawBound := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) cert
  exact promiseLower raw goal target (by decide +kernel) (by decide +kernel) rawBound (by decide)

end PEqualNP.Outside.V_meta_123746__k11.Certificate

open PEqualNP.Outside.V_meta_123746__k11.Certificate in
theorem PEqualNP.Outside.V_meta_123746__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836580 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836580 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨upper, ?_⟩
  intro C fan _ rep
  by_contra! small
  exact noTen ⟨C,fan,by omega,rep⟩
