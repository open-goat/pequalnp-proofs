import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127490__k12_aux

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

theorem dagMask64Bit (i : Nat) : (fullMask 64).testBit i = decide (i < 64) := by
  rw [fullMask, Nat.testBit_two_pow_sub_one]

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 64) ||| (tail <<< 64)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 64)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (64*a)) ||| (if right then 0 else 1 <<< (64*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 64 && Nat.blt n 64 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 64) :
    (dagPackWords ws).testBit (64*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords ws <<< 64)).testBit (64*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [dagMask64Bit, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64*i.succ+row := by omega
      have offset : 64*i.succ+row-64 = 64*i+row := by omega
      have past : ¬ 64*i.succ+row < 64 := by omega
      simp [crossed, offset, dagMask64Bit, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (64*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 64)).testBit (64*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 64 ≤ 64*i.succ := by omega
      have offset : 64*i.succ-64 = 64*i := by omega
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
  have omitted : (dagOmitted a b left right).testBit (64*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (64*j)).testBit (64*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 64*j ≠ 64*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (64*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 64) :
      ((signal >>> j) &&& marks).testBit (64*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (64*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (64*i)) = false at h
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

abbrev GuidedState := Nat × List Nat × List (Nat × Nat × Nat)
abbrev GuidedBounds := List (Nat × List Nat × Nat × Nat)
abbrev GuidedLinks := Nat → Nat → Option (Nat × Nat)
abbrev GuidedChart := Option ({ rows : List Nat // rows.length = 24 })

def dagLookupFast (index data iw sb tb db kb trials : Nat) : GuidedLinks := fun i token =>
  dagForceWord (unpack index iw i) (fun entry =>
    dagForceWord (entry >>> sb) (fun start =>
      let size := unpack entry sb 0
      let width := tb + db + kb
      (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
        (fun _ next lo hi =>
          if Nat.blt lo hi then
            dagForceWord ((lo+hi)/2) (fun mid =>
              dagForceWord (unpack data width mid) (fun word =>
                dagForceWord (unpack word tb 0) (fun key =>
                  if Nat.beq token key then some (unpack (word >>> tb) db 0, word >>> (tb+db))
                  else if Nat.blt token key then next lo mid else next (mid+1) hi)))
          else none) trials) start (start+size)))

def dagGateSlot (token : Nat) : Nat :=
  let a := token / (12*64)
  let b := token / 12 % 64
  let op := token / 4 % 3
  4*b*(b-1) + 2*b + 8*a + (if Nat.beq op 2 then 0 else 4*op) + token % 4

def dagUnpackGuides (isolated falls both iw fw : Nat) (links : GuidedLinks) : GuidedLinks := fun i token =>
  match links i (if Nat.beq i 0 then token else dagGateSlot token) with
  | some (idx, 1) => some (unpack isolated 28 idx, 1)
  | some (idx, 2) => some (unpack falls 24 idx, 2)
  | some (idx, 3) =>
    let c := unpack both (iw + fw) idx
    some (unpack isolated 28 (unpack c iw 0) ||| (unpack falls 24 (c >>> iw) <<< 28), 3)
  | other => other

def dagSignAt (w p n : Nat) (sign : Bool) : Prop :=
  w.testBit p = sign ∧ w.testBit n = !sign

theorem dagBinPositive {a b p n : Nat} {d : Bool} (h : dagSignAt (binWord d a b) p n true) :
    dagSignAt a p n true ∨ dagSignAt b p n true := by
  cases d
  · by_cases ha : a.testBit n = false
    · exact Or.inl (and_cu a b p n h.1 h.2 (by simp [ha]))
    · exact Or.inr (and_cv a b p n h.1 h.2 (by cases e : a.testBit n <;> simp_all))
  · by_cases ha : a.testBit p = true
    · exact Or.inl (or_cu a b p n h.1 h.2 ha)
    · exact Or.inr (or_cv a b p n h.1 h.2 (by cases e : a.testBit p <;> simp_all))

theorem dagBinSigned {a b p n : Nat} {d sign : Bool} (h : dagSignAt (binWord d a b) p n sign) :
    dagSignAt a p n sign ∨ dagSignAt b p n sign := by
  cases sign
  · have swapped : dagSignAt (binWord d a b) n p true := ⟨h.2, h.1⟩
    rcases dagBinPositive swapped with ha | hb
    · exact Or.inl ⟨ha.2, ha.1⟩
    · exact Or.inr ⟨hb.2, hb.1⟩
  · exact dagBinPositive h

theorem dagNotSigned {mask a p n : Nat} {sign : Bool}
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (h : dagSignAt (mask ^^^ a) p n sign) : dagSignAt a p n (!sign) := by
  cases sign <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    simp_all [dagSignAt, Nat.testBit_xor]

theorem dagReadOnce {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, ∀ p n,
      mask.testBit p = true → mask.testBit n = true →
      goal.testBit p = true → goal.testBit n = false →
      ∃ w ∈ S, dagSignAt w p n (sign w) := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    exact ⟨fun _ => true, fun p n _ _ hp hn => ⟨goal, by simp, hp, hn⟩⟩
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,hf,tail⟩ | ⟨U,a,b,d,rfl,_,_,ab,hf,tail⟩
    · let z := mask ^^^ a
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem h)
      have size := (liveWordSize tail).2
      change (insert z U).card + u ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noA : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem noA] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + u = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a then !sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · exact ⟨a, Finset.mem_insert_self .., by simpa using dagNotSigned mp mn hit⟩
      · exact ⟨w, Finset.mem_insert_of_mem other, by
          simpa [show w ≠ a from fun h => noA (h ▸ other)] using hit⟩
    · let z := binWord d a b
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have size := (liveWordSize tail).2
      change (insert z U).card + t ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noB : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have noA : a ∉ insert b U := by
        intro h
        rw [Finset.insert_eq_of_mem h, Finset.card_insert_of_notMem noB] at tight
        omega
      rw [Finset.card_insert_of_notMem noA, Finset.card_insert_of_notMem noB] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + t = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a ∨ w = b then sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · rcases dagBinSigned hit with ha | hb
        · exact ⟨a, Finset.mem_insert_self .., by simpa using ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using hb⟩
      · have na : w ≠ a := fun h => noA (Finset.mem_insert_of_mem (h ▸ other))
        have nb : w ≠ b := fun h => noB (h ▸ other)
        exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other), by simpa [na, nb] using hit⟩

def dagRises (w p n : Nat) : Bool := !w.testBit p || w.testBit n

theorem dagRisesSpec {w p n : Nat} : dagRises w p n = true ↔ (w.testBit p = true → w.testBit n = true) := by
  cases e : w.testBit p <;> simp [dagRises, e]

theorem dagBinRises {a b p n : Nat} {d : Bool} (ha : dagRises a p n = true)
    (hb : dagRises b p n = true) : dagRises (binWord d a b) p n = true := by
  apply dagRisesSpec.mpr
  cases d
  · simp only [binWord, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨dagRisesSpec.mp ha h.1, dagRisesSpec.mp hb h.2⟩
  · simp only [binWord, ite_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (dagRisesSpec.mp ha h)) (fun h => Or.inr (dagRisesSpec.mp hb h))

theorem dagOneNotChain {mask goal p n q m k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (one : t ≤ 1)
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (mq : mask.testBit q = true) (mm : mask.testBit m = true)
    (hp : goal.testBit p = true) (hn : goal.testBit n = false)
    (hq : goal.testBit q = true) (hm : goal.testBit m = false)
    (rise : ∀ w ∈ S, dagRises w p n = true ∧ dagRises w n q = true ∧ dagRises w q m = true) : False := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    have h := (rise goal (by simp)).1
    simp [dagRises, hp, hn] at h
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,_,tail⟩ | ⟨U,a,b,d,rfl,_,_,_,_,tail⟩
    · have eq : u = 0 := by omega
      subst u
      have fall (i j : Nat) (hi : goal.testBit i = true) (hj : goal.testBit j = false)
          (other : ∀ w ∈ U, dagRises w i j = true) :
          dagSignAt (mask ^^^ a) i j true := by
        obtain ⟨w, mem, hi', hj'⟩ := liveDirected tail hi hj
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact ⟨hi', hj'⟩
        · have e := other w mem
          simp [dagRises, hi', hj'] at e
      have f₁ := dagNotSigned (sign := true) mp mn (fall p n hp hn (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).1))
      have f₂ := dagNotSigned (sign := true) mq mm (fall q m hq hm (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).2.2))
      have e := (rise a (Finset.mem_insert_self ..)).2.1
      have an : a.testBit n = true := f₁.2
      have aq : a.testBit q = false := f₂.1
      simp [dagRises, an, aq] at e
    · apply ih tail one
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl | other
      · have ha := rise a (Finset.mem_insert_self ..)
        have hb := rise b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        exact ⟨dagBinRises ha.1 hb.1, dagBinRises ha.2.1 hb.2.1, dagBinRises ha.2.2 hb.2.2⟩
      · exact rise w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other))

def dagRowsOK (mask goal p n q m : Nat) : Bool :=
  (mask.testBit p && mask.testBit n && mask.testBit q && mask.testBit m) &&
    (goal.testBit p && (goal.testBit n == false) && goal.testBit q && (goal.testBit m == false))

def dagIsolated (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))

def dagChain (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)

theorem dagIsolatedSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (noShare : t ≠ 0 → ws.toFinset.card + t = k + 1) :
    dagIsolated mask goal code ws = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  change (dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,
    ⟨⟨⟨wp,wn⟩,wq⟩,wm⟩⟩,same⟩ := checked
  have eqs (v : Nat) (hv : v ∈ ws.toFinset) (ne : v ≠ w) :
      v.testBit p = v.testBit n ∧ v.testBit q = v.testBit m := by
    have h := List.all_eq_true.mp same v (List.mem_toFinset.mp hv)
    simpa [ne] using h
  have posNot : t ≠ 0 := by
    intro zero
    subst t
    obtain ⟨v,hv,vq,vm⟩ := liveDirected live hq hm
    by_cases h : v = w
    · rw [h, wq] at vq
      contradiction
    · have e := (eqs v hv h).2
      simp [vq, vm] at e
  obtain ⟨sign, choose⟩ := dagReadOnce live (noShare posNot)
  obtain ⟨a,ha,sa⟩ := choose p n mp mn hp hn
  obtain ⟨b,hb,sb⟩ := choose q m mq mm hq hm
  have wa : a = w := by
    by_contra ne
    have e := (eqs a ha ne).1
    cases h : sign a <;> simp [dagSignAt, h, e] at sa
  have wb : b = w := by
    by_contra ne
    have e := (eqs b hb ne).2
    cases h : sign b <;> simp [dagSignAt, h, e] at sb
  rw [wa] at sa
  rw [wb] at sb
  have clash := sa.1.trans sb.1.symm
  simp [wp,wq] at clash

theorem dagChainSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (checked : dagChain mask goal code ws = true) : ¬ t ≤ 1 := by
  intro one
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  change (dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,rise⟩ := checked
  apply dagOneNotChain live one mp mn mq mm hp hn hq hm
  intro w mem
  obtain ⟨⟨a,b⟩,c⟩ := by simpa only [Bool.and_eq_true] using
    (List.all_eq_true.mp rise w (List.mem_toFinset.mp mem))
  exact ⟨a,b,c⟩

def dagSignCloses (mask goal kind code : Nat) (state : GuidedState) : Bool :=
  let fuel := state.1
  let ws := state.2.1
  if Nat.beq kind 1 then (ws.length == fuel) && dagIsolated mask goal code ws
  else if Nat.beq kind 2 then (ws.length == fuel) && dagChain mask goal code ws
  else if Nat.beq kind 3 then (ws.length + 1 == fuel) && dagChain mask goal (code >>> 28) ws &&
    dagIsolated mask goal (unpack code 28 0) ws
  else false

theorem dagSignClosesSound {mask goal kind code : Nat} {state : GuidedState}
    (viable : WordViable mask goal state) : dagSignCloses mask goal kind code state = false := by
  obtain ⟨fuel,ws,path⟩ := state
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at live
  have size := (liveWordSize live).2
  have card := List.toFinset_card_of_nodup nd
  rw [card] at size
  change k ≤ fuel at cap
  apply Bool.eq_false_iff.mpr
  intro checked
  simp only [dagSignCloses] at checked
  split at checked
  · obtain ⟨width, isolated⟩ := Bool.and_eq_true_iff.mp checked
    have wide := beq_iff_eq.mp width
    have sound := dagIsolatedSound (code := code) live (fun pos => by rw [card]; omega)
    rw [sound] at isolated
    contradiction
  · split at checked
    · obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp checked
      have wide := beq_iff_eq.mp width
      exact dagChainSound live chain (by omega)
    · split at checked
      · obtain ⟨w, isolated⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp w
        have wide := beq_iff_eq.mp width
        have two := dagChainSound live chain
        have sound := dagIsolatedSound (code := unpack code 28 0) live (fun _ => by rw [card]; omega)
        rw [sound] at isolated
        contradiction
      · contradiction

def dagActualLinks (entries : GuidedLinks) : GuidedLinks := fun i token =>
  match entries i token with
  | some (dst, 0) => some (dst, 0)
  | _ => none

def dagUsedBounds (bounds : GuidedBounds) (bits : Nat) : GuidedBounds :=
  List.rec (motive := fun _ => Nat → GuidedBounds) (fun _ => [])
    (fun b _ next bits => if Nat.beq (bits &&& 1) 0 then next (bits >>> 1)
                          else b :: next (bits >>> 1)) bounds bits

theorem dagUsedBoundsSub (bounds : GuidedBounds) (bits : Nat) : dagUsedBounds bounds bits ⊆ bounds := by
  induction bounds generalizing bits with
  | nil => simp [dagUsedBounds]
  | cons b tail ih =>
    intro x h
    change x ∈ (if Nat.beq (bits &&& 1) 0 then dagUsedBounds tail (bits >>> 1)
                else b :: dagUsedBounds tail (bits >>> 1)) at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem dagUsedBoundsSound {mask goal bits : Nat} {bounds : GuidedBounds} {state : GuidedState}
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask goal state) :
    dagKnownCloses goal (dagUsedBounds bounds bits) state = false := by
  rw [dagKnownClosesEq]
  exact knownClosesSound (fun b h => known b (dagUsedBoundsSub bounds bits h))
    (fun b h => submasks b (dagUsedBoundsSub bounds bits h)) viable

def dagGuidedRef (mask goal count : Nat) (states : Nat → Option GuidedState)
    (entries : GuidedLinks) (i token : Nat) (state : GuidedState) : Bool :=
  match entries i token with
  | some (dst, 0) => dagRef count states #[] (fun _ _ => some (dst, 0)) i token state
  | some (code, kind) => dagForceWord code (fun concrete => dagSignCloses mask goal kind concrete state)
  | _ => false

theorem dagGuidedLink {mask goal count i token : Nat}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {state : GuidedState}
    (viable : WordViable mask goal state)
    (ok : dagGuidedRef mask goal count states entries i token state = true) :
    dagRef count states #[] (dagActualLinks entries) i token state = true := by
  cases e : entries i token with
  | none => simp [dagGuidedRef, e] at ok
  | some entry =>
    obtain ⟨code, kind⟩ := entry
    cases kind with
    | zero => simpa [dagGuidedRef, dagRef, dagActualLinks, e] using ok
    | succ kind => simp [dagGuidedRef, e, dagForceWordEq, dagSignClosesSound viable] at ok

def dagForceHistory (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun step _ next k =>
      dagForceWord step.1 (fun z => dagForceWord step.2.1 (fun x => dagForceWord step.2.2 (fun y =>
        next (fun tail => k ((z,x,y)::tail)))))) history) use

theorem dagForceHistoryEq (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : dagForceHistory history use = use history := by
  induction history generalizing use with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨z,x,y⟩ := step
    change dagForceWord z (fun a => dagForceWord x (fun b => dagForceWord y (fun c =>
      dagForceHistory tail (fun rest => use ((a,b,c)::rest))))) = _
    simp only [dagForceWordEq, ih]

def dagGuidedNode (mask goal count : Nat) (chart : GuidedChart) (bounds : GuidedBounds)
    (states : Nat → Option GuidedState) (entries : GuidedLinks) (active : Nat → Nat)
    (sample : Nat × Nat) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagForceHistory history (fun recipes =>
        dagStateOK mask forced && dagCheckChildren mask goal chart (dagKnownCloses goal (dagUsedBounds bounds (active i)))
          (dagGuidedRef mask goal count states entries (i+1)) (fuel, forced, recipes) sample (tags i)))

theorem dagGuidedAll {mask goal width count : Nat} {chart : GuidedChart} {bounds : GuidedBounds}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (verified : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining,words,history⟩
    let s : GuidedState := (remaining,words,history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagGuidedNode mask goal count chart bounds states entries active sample tags i = true at checked
    simp only [dagGuidedNode, stateEq, dagForceWordsEq, dagForceHistoryEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := checked.2
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases wordProgress scanned.1.1 viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using scanned.1.2
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have accepted := dagChildAt checked.2 ha legal eval goalMask cv nd
      (dagLocalOpen goalMask chartOK cv (dagUsedBoundsSound known submasks cv))
    have r := dagGuidedLink cv accepted
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ := dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerGuided {mask goal width fuel count : Nat} {stock : List Nat} {chart : GuidedChart}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat}
    {sample : Nat × Nat} {tags : Nat → List (Nat × Nat)}
    {bounds : GuidedBounds} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count states #[] (dagActualLinks entries) 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd,k,t,fits,still⟩
  have closed : dagKnownCloses goal bounds state = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks v
  have openRoot := dagLocalOpen goalMask chartOK v closed
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count states #[] (dagActualLinks entries) 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact dagGuidedAll maskBounds goalMask chartOK known submasks nodeCheck fuel i s hi restore cap k t fits plan

theorem dagCutsSubset {mask : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => mask &&& b.1 == b.1) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xf222aaaafe0e0000

def s0Mask : Nat := 0xa000a000a000a
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 4, 5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [25139, 270849, 534067]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x4603188cc42010980c2201118cc2633, 7)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x61cd31ce30d32cd3061 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ae452110007 4 3 5 2 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 7 (dagTagBases s0StockWords 0x1c96cb 0x8d1eb 7) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 1 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0x88008800880088
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 4, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [9751, 271875, 534067]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x4e331385c46070980c46331381c26330985c4e37, 9)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xe3cd30ce30d32cd30e3 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b2452110007 4 3 5 2 2 3) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 9 (dagTagBases s1StockWords 0x7644d89 0x4572ecb 9) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 1 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0xaa000000aa0000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [25139, 270869, 534067]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x6a331a85c62151a8dc6233088546a15098cc2617, 9)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x575cd32cd3575 0xdf1551df5553 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cba8e4a4007 4 3 5 1 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x7d34803 0x4c9dbb3 9) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2Active : Nat → Nat := fun i => unpack 0x0 1 i
def s2Check := dagGuidedNode s2Mask s2Goal 1 s2Chart s2Cuts s2States s2Links s2Active s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States #[] (dagActualLinks s2Links) 0) s2StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s3Mask : Nat := 0xaa00aa00aa00aa
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 7, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [25139, 270869, 532993, 796211]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x1a8cc6a17138cc4e171181c2603088546a15188cc4633098cc22011a8dc4e371381c2617, 16)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3ce30d30061cd31ce30d32ce30d3 0x5d1061df1551df5553 0xa50 2 2 (fun i t =>
  (dagLookupFast 0xc1 0x1f7edb6cc800f 4 3 6 2 2 3) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s3Tags := dagTraceTags s3Mask 16 (dagTagBases s3StockWords 0xf9cec7b9f10e3c67 0xa0ecf3ed5b0ffcef 16) 6 s3Data
def s3States := dagTrace s3Mask s3StockWords 6 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x7 3 i
def s3Check := dagGuidedNode s3Mask s3Goal 1 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0xf0000000f0000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [8720, 271376, 533554]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x6232188c02410098c82432188cc2633, 7)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0x188eeb 0x1be783 7) 3 s4Data
def s4States := dagTrace s4Mask s4StockWords 3 s4Data
def s4Active : Nat → Nat := fun i => unpack 0x0 1 i
def s4Check := dagGuidedNode s4Mask s4Goal 1 s4Chart s4Cuts s4States s4Links s4Active s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States #[] (dagActualLinks s4Links) 0) s4StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s5Mask : Nat := 0xff000000ff0000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 7, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [8720, 271376, 533013, 795698]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x6a361a8cc6a17188dc62321885426160905c26320885422101a8dc24161a8d06a15188c02432090402617188cc2633, 21)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3cf14121412cf12cf14121cf14124cd35750412cf1 0x5d3cf1df1551df5551551412 0x6e40 3 2 (fun i t =>
  (dagLookupFast 0xb21a01 0x376638bdf5b2b5ce91b63485c4b692f0500f 8 4 6 3 2 4) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4101e (i - 0)
def s5Tags := dagTraceTags s5Mask 21 (dagTagBases s5StockWords 0xfc171700b000e23bfdee7 0xd8959dbaf13ee62eeaa47 21) 6 s5Data
def s5States := dagTrace s5Mask s5StockWords 6 s5Data
def s5Active : Nat → Nat := fun i => unpack 0xf 2 i
def s5Check := dagGuidedNode s5Mask s5Goal 2 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 2 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 2 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 2 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xc000c000c000c
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 4, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 5, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [17954, 271362, 533554]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x46321180c2632090082603118882432118cc2633, 9)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xe3cd31ce30d32cd30e3 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ae452210007 4 3 5 2 2 3) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s6Tags := dagTraceTags s6Mask 9 (dagTagBases s6StockWords 0x628ebdb 0x53e8e93 9) 4 s6Data
def s6States := dagTrace s6Mask s6StockWords 4 s6Data
def s6Active : Nat → Nat := fun i => unpack 0x0 1 i
def s6Check := dagGuidedNode s6Mask s6Goal 1 s6Chart s6Cuts s6States s6Links s6Active s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States #[] (dagActualLinks s6Links) 0) s6StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 1 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s7Mask : Nat := 0xf000f000f000f
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 4, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 7, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [8720, 271376, 532993, 795698]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s6Fact, s4Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x4632108c042221080c24330900c2203108cc2632088cc6232108802402088406230118cc4201090c82410088044622188cc26031180c2633, 25)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x61cd33cd30613ce30d31cf1412 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0x4a82c8681 0x1f67c1f67d98a5dcf64c49c1580f 7 3 6 2 2 3) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 13 0x92cb104c6a01e (i - 0)
def s7Tags := dagTraceTags s7Mask 25 (dagTagBases s7StockWords 0xf1338d07773b63225afe7ef3f 0xe9f34ce4f3b26ffa53e3e832f 25) 6 s7Data
def s7States := dagTrace s7Mask s7StockWords 6 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x6ef 3 i
def s7Check := dagGuidedNode s7Mask s7Goal 4 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 4 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 4 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 4 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s6Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0xff00ff00ff00ff
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2, 4, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 9, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [8720, 271376, 533013, 795137, 1057842]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s5Fact, s7Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x6a331a85c6237138d84e33138904e17118c846050905c2217188d06217138184e05128dc4a34128544617118184201088146a36188c826150981c4a241281424030880c2616090c86230098cc62150900846221a8d046071381c24161a8dc6a15188cc4e37138982201090402603088404633088542617, 53)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xe3cd35ce30d30061cd32ce30d33ce30d35cd30e34cd30e34ce30d3 0x551063551412df5551 0xab020 3 2 (fun i t =>
  (dagLookupFast 0x2377d1e17453a3588505c01 0x16f04767b7b9ad038a124073477638f13707ac71638b592ac311d686b3721b30b5652b0bd0536096f09704362d814b8859dac693967ea3b3ac996069d947c21882c21401f 10 4 8 3 2 4) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0xc39387070e24964636262a4c5080f8 (i - 0)
def s8Tags := dagTraceTags s8Mask 53 (dagTagBases s8StockWords 0x1ff3ff6615ef84e07807cff4f3def03e11802b6007f18c32d6e36bff7fffeddefdf 0x17a23064398b84fb79e383e4f97bb7ffb7913f60fedb4cd3d6f72bd5d6d9b8c6f57 53) 8 s8Data
def s8States := dagTrace s8Mask s8StockWords 8 s8Data
def s8Active : Nat → Nat := fun i => unpack 0xfff7ff 3 i
def s8Check := dagGuidedNode s8Mask s8Goal 8 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 8 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 8 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s5Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s9Mask : Nat := 0x55550000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 3]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 4, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [9232, 271382, 538644]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x38180e05838140d05824100f05824140d0602416, 9)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s9Tags := dagTraceTags s9Mask 9 (dagTagBases s9StockWords 0x7ab903f 0x409daa9 9) 3 s9Data
def s9States := dagTrace s9Mask s9StockWords 3 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x0 1 i
def s9Check := dagGuidedNode s9Mask s9Goal 1 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0x8080808080808080
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 4, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [15895, 278031, 544263]
def s10Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x8080, 9)], [(0x8080000000000000, 33), (0x808000000000, 21), (0x80800000, 3)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 :=
  dagShiftLower (width := 64) s10Move s9Stock (by decide +kernel)

def s11Mask : Nat := 0x8888888888888888
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 7, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [9751, 278039, 534019, 796211]
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s10Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s11Sample : Nat × Nat := (0x5e3b178dc560b1385c4e07098cc46330f8ec3e370d82c5e0f138dc3e170f83c7e3b158ec26171f8dc363b, 19)
def s11Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3ce33df00e3edb05d3eff4edb0e33edb0e3 0x5d30e33df5d3effde7 0x4d00 3 2 (fun i t =>
  (dagLookupFast 0xb41a01 0xbd911a1c400cdf5b2b55629852ee5c49e13b0000f 8 4 6 3 2 4) (i - 0) t)
def s11Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 6 0xd5e (i - 0)
def s11Tags := dagTraceTags s11Mask 19 (dagTagBases s11StockWords 0xfa3340b9df87bdecdf2 0xc7937af37e859cac5e6 19) 6 s11Data
def s11States := dagTrace s11Mask s11StockWords 6 s11Data
def s11Active : Nat → Nat := fun i => unpack 0x7 2 i
def s11Check := dagGuidedNode s11Mask s11Goal 2 s11Chart s11Cuts s11States s11Links s11Active s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 2 s11States #[] (dagActualLinks s11Links) 0) s11StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 2 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Blocks : treeBlock 0 2 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s12Mask : Nat := 0x4444000044440000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 4, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [9238, 277526, 533554]
def s12Cuts : List (Nat × List Nat × Nat × Nat) := []
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : Nat × Nat := (0x3c3a0f0d87c3a0f0587c3609058343a, 7)
def s12Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s12Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s12Tags := dagTraceTags s12Mask 7 (dagTagBases s12StockWords 0x53efc 0x1d68ae 7) 3 s12Data
def s12States := dagTrace s12Mask s12StockWords 3 s12Data
def s12Active : Nat → Nat := fun i => unpack 0x0 1 i
def s12Check := dagGuidedNode s12Mask s12Goal 1 s12Chart s12Cuts s12States s12Links s12Active s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 1 s12States #[] (dagActualLinks s12Links) 0) s12StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 1 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 1 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s13Mask : Nat := 0x8888000088880000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 3, 5]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 4, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [9751, 278039, 534067]
def s13Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x8888000088880000, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 :=
  dagShiftLower (width := 64) s13Move s12Stock (by decide +kernel)

def s14Mask : Nat := 0xaaaa0000aaaa0000
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 3, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 7, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [25139, 270869, 539157, 796211]
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s13Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : Nat × Nat := (0x1e8ec7a371a85c6237188543e3b0c8ec3215098cc3e370f85c26171f8ec7e371c8ec3a151a8546a370d8ec2215, 20)
def s14Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x575edb3edb57525d3eff15d3eff4edb575 0x5d3cf1df5551effdf5df5553 0x7161 3 2 (fun i t =>
  (dagLookupFast 0xb21a01 0x336594adf5b4ad952a871020bc948142000f 8 4 6 3 2 4) (i - 0) t)
def s14Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x23e (i - 0)
def s14Tags := dagTraceTags s14Mask 20 (dagTagBases s14StockWords 0xf80ecc76f2e46dc04fc2 0xd6ce6860a27975df6fe6 20) 6 s14Data
def s14States := dagTrace s14Mask s14StockWords 6 s14Data
def s14Active : Nat → Nat := fun i => unpack 0xf 2 i
def s14Check := dagGuidedNode s14Mask s14Goal 2 s14Chart s14Cuts s14States s14Links s14Active s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 2 s14States #[] (dagActualLinks s14Links) 0) s14StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 2 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Blocks : treeBlock 0 2 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s15Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 4, 5]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 9, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [25139, 270869, 539157, 795137, 1058355]
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s11Fact, s14Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s15Sample : Nat × Nat := (0x7e171e8cc5e33148344a37128544a0d0f8ec3e330f82c32150c8347a3b1c8cc6237178ec5e0d1782c5a0f158cc560b1385c3e370e85c36330d85c360f0985422011e8dc5e371381c6a150e83c26031f8cc46330c824623314824360b1683426330e8545e0f0f85c3a0d1f8ec723b158ec3e0f1f8dc6a37088544e370d8ec2617, 57)
def s15Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x5ce33df1061edb4edf0610061edb4edb0614ce33df3ce33df5edb061 0x5d1061effdf5df5551 0x18b92420 3 2 (fun i t =>
  (dagLookupFast 0x28791213661364848a05c01 0x29bd8d6a64db1287142480e60ef471e26e0f62c3509274c824b821b14c8b6052e208ca44a59eac690967ea3be08a4294b3b584a3a90d417a0a504a8154022003ac996328f84309d102c61401f 10 4 8 3 2 4) (i - 0) t)
def s15Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0xc39387040a298a9314201080c880f8 (i - 0)
def s15Tags := dagTraceTags s15Mask 57 (dagTagBases s15StockWords 0x1fc1ff80f3693b4c1fe03fcf6b7bdf8fefdf32aeff8bbf279c1f417ce94383bde6715ae7 0xd31e250c3443b6edaf17d69a35df89acf41022e5f0a78ca9ddf0178fbd39effcef55bf7 57) 8 s15Data
def s15States := dagTrace s15Mask s15StockWords 8 s15Data
def s15Active : Nat → Nat := fun i => unpack 0xffffef 3 i
def s15Check := dagGuidedNode s15Mask s15Goal 8 s15Chart s15Cuts s15States s15Links s15Active s15Sample s15Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 8 s15States #[] (dagActualLinks s15Links) 0) s15StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Blocks : treeBlock 0 8 s15Check = true := s15Block0
theorem s15Known : Known s15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s11Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s16Mask : Nat := 0x33330000
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 3]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 4, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [8720, 270869, 538644]
def s16Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x11110000, 0), (0x22220000, 1)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 :=
  dagShiftLower (width := 64) s16Move s9Stock (by decide +kernel)

def s17Mask : Nat := 0xffff0000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 3]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 5, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [8720, 271376, 533013, 800788]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s16Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s16StockWords) (by decide +kernel)
  · exact s16Stock
  · decide +kernel

def s18Mask : Nat := 0xffff0000ffff0000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 5]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 9, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [8720, 271376, 533013, 800788, 1057842]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s14Fact, s17Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s18Sample : Nat × Nat := (0x7e3a1f85c7c3b1f0cc7a331e0e878361e060623b0f8ec3e330f0d838100d0ec34380c8e026321f0dc7c321e8ec7a371e0c0723a1c8cc6a17188dc3e370f05c3a170e0d038180d85c2616098546238188d062150e054363a0d8cc3215090c822100f058323b1f8cc6a360905824101e0d062301f0e862331f0d878380f85c343a1f8ec32181c8ec72381f8dc34180e8546a37098cc6a151a8d026170d8ec2215, 71)
def s18Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x575edb455161c3cf161a061c551161c55115d361c4edb57545d361c2cf161a161c5d3061c5d3061acf1255161c161acf11cf161a25d361c35d361c5edb575355161c 0xeffdf5ed141c551412551413df5551 0x896a42230403020100 5 3 (fun i t =>
  (dagLookupFast 0x129a144026b6aad321bb30636c0e001 0x54ee89bd49b2a204438883981be836646ac4c5810ab1dcc38ac3d52c270a6104a9e143a2460547a1cf1099af2f4a3890490072959d0b0a13d425aa3f52779c8d40e821c5426b83d12c2d465038b0695c1237044d88d8141b21344060989151022030804a561291a81544b399613a7a24b467e88ed28e821c4c26943f281895910b1913f125e347c486187428e611bc02e0c2c085001f 11 4 8 5 2 4) (i - 0) t)
def s18Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0x30e4e1c1034ec42588080643152c408c5080f8 (i - 0)
def s18Tags := dagTraceTags s18Mask 71 (dagTagBases s18StockWords 0x7fc03fe01c033f2e58ff7f7f3f079c57ff05fef0f97c082cae8b63c1db80c70d56571936470cdf4fdd714beff 0x5f7bffb219a73f6e6aa5c71202220812fa04842091fbb9268a0b77fbd3efe60d7c775333c722cfca6c604aaf7 71) 8 s18Data
def s18States := dagTrace s18Mask s18StockWords 8 s18Data
def s18Active : Nat → Nat := fun i => unpack 0x3f7dbedb 3 i
def s18Check := dagGuidedNode s18Mask s18Goal 10 s18Chart s18Cuts s18States s18Links s18Active s18Sample s18Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 10 s18States #[] (dagActualLinks s18Links) 0) s18StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 10 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Blocks : treeBlock 0 10 s18Check = true := s18Block0
theorem s18Known : Known s18Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s14Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s19Mask : Nat := 0xf000f000f000f00
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 4, 5]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 7, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [12824, 275480, 537097, 799802]
def s19Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xf000f000f000f00, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 7 :=
  dagShiftLower (width := 64) s19Move s7Stock (by decide +kernel)

def s20Mask : Nat := 0xa000a000a000a00
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 4, 5]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 5, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [29243, 274953, 538171]
def s20Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xa000a000a000a00, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 :=
  dagShiftLower (width := 64) s20Move s0Stock (by decide +kernel)

def s21Mask : Nat := 0xaa00aa00aa00aa00
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 2, 4, 5]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [29243, 294459, 537097, 800315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel

def s22Mask : Nat := 0xc000c000c000c00
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 4, 5]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 5, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [22058, 275466, 537658]
def s22Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xc000c000c000c00, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 :=
  dagShiftLower (width := 64) s22Move s6Stock (by decide +kernel)

def s23Mask : Nat := 0xcc00cc00cc00cc00
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 2, 4, 5]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23StockWords, 6, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [22058, 293946, 537610, 799802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 6 := by
  apply essentialLift (witnesses := s23Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel

def s24Mask : Nat := 0xff00ff00ff00ff00
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 4, 5]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24StockWords, 9, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [12824, 275480, 538648, 799241, 1061946]
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact, s21Fact, s23Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s24Sample : Nat × Nat := (0x7e3a1e0e85e0b148ec522a1482c3c0b0e82c7c2a1e8e8782e178b05e0d168305a090f0e8343b0c8ec562e1583c523a0e824360f0c8e85e0e158e852280e030340a0f8343e0b0f0b83438148345e3b148b03c0f0e83c320d1683c382c0d82c3e3b0f038363a1582c5a2e0e0347c3b1e8ec5209158a8723a1f0b832091e0b072380e06078380f83c7c3a1783c32180e8345a2c178b85a0d0d060343a1c8ec7e3b158ec363b, 73)
def s24Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3deeeb4eeb3de3eeb3de4eeb39e13dfeeb3ef961a4eebb1c3eeb35d061aef903dfeeb5eeb3df2ef961a3eeb39e4edb2eb5e9a2690269edb1ef961a4eeb3df5edb2694edb269 0x3edb3cbbee9a35961a619269ba9259e9a619e39eeb 0xc4a08064402000 5 3 (fun i t =>
  (dagLookupFast 0x19ccc265f12dcf50f9d5cc16220f6d7153805c00de1655309170ab805b0ac89548aa0540a9853c880f3e11aa4a9642919407a805c001 0x143fa87b52d6a58d7ac284a467ca0e910e220e4414881122ce65848964529221a83f5c76187120ba90fc614a41522c20364014800192c23516482ccd9194310a6200a2091b221633ac48d7182d9c5a50b08d491a8ad41506c8ca1585230051048e011bfa85b50b08d0941b13274a3eac2918024584050806900520004904a20143e236050b885290a490484282848cc91211c4222843908521045eb39961525aa43507eb8ef291e41c422f9445087e20a420aa6096bfa95b54b055290a313424414940d100201828149208ab62c6826c88561086a10a4210840d08024584838906920524584046807100d200a143024407052458406c80290018b021400916049d20364000a1648ac235746a63d1c6a1a83b426e40d9090a10b18142021082e10048b0907112c865856aead4d121a137c86c84a7005298250f6a5ad52c284a50848cf929d221c4a1c880124128644ec095710ac214a4238843908024824cc095710ac214a427c84e90802259c6b08d5d1a9a243426f88d9094e128c0147d64f2c1b5734a6590c21d98372e6c48a439403210a140814080001f 13 5 8 5 2 5) (i - 0) t)
def s24Data : Nat → Nat × Nat := fun i =>
  decodeNode 5 17 0xc390e1c04cf38079c9370c99840a3325a192c0999858fa6629433e9993870e112588337418a38ccd0628800c5804280c9202483260e1c18c5020661027080784020203e0 (i - 0)
def s24Tags := dagTraceTags s24Mask 73 (dagTagBases s24StockWords 0x1f9fc71c0e20dfb59cec3e1c71f8ef9cffb1ef1ff824b96d9e2bef128a66cb3ea1f250716f7abcffcceedcf52fcf 0x1b1e3d2c36155bb519fd041c940a028c8ea1f801e194aafc9828af03ff87ef2cb5fb70713e6e15ac0cdecbc42a4f 73) 8 s24Data
def s24States := dagTrace s24Mask s24StockWords 8 s24Data
def s24Active : Nat → Nat := fun i => unpack 0xfe9fcffd05cd01500377ffff 3 i
def s24Check := dagGuidedNode s24Mask s24Goal 32 s24Chart s24Cuts s24States s24Links s24Active s24Sample s24Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 32 s24States #[] (dagActualLinks s24Links) 0) s24StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 16 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block16 : treeBlock 16 16 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Blocks : treeBlock 0 32 s24Check = true := (@treeBlock_merge 0 16 16 s24Check s24Block0 s24Block16)
theorem s24Known : Known s24Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s21Stock) s19Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s25Mask : Nat := 0xcc00cc00cc00cc
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 2, 4, 5]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25StockWords, 6, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [17954, 271382, 533506, 795698]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 6 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel

def s26Mask : Nat := 0xffffffffffffffff
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 3, 4, 5]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26StockWords, 12, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [8720, 271376, 533013, 800788, 1057281, 1319986]
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s15Fact, s18Fact, s24Fact, s19Fact, s11Fact, s14Fact, s7Fact, s25Fact]
def s26Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 17, 19, 26, 28, 35, 39, 43, 53, 60, 62, 25, 59, 21, 24, 51, 55, 1, 3, 9, 11, 13, 15, 16], rfl⟩
def s26Sample : Nat × Nat := (0x108b03c320f018382c0d80c340e0c80426370983c22161e0606a32178a85e070f0303a160d82826021e03056221389042320f8383c2c0f0283a010d0407e321f0987a3a1e0907230148e84a360e038243a090287c0e118b8460f108883c3b0f034381609054240008814782818858463b1080c3e030d05826071e8d84e050d02026011f0d062361182c3a3b0e8e838380d82434321f0e07c16148a84a2c0f8586a16118c83e15090887c2a16824342a1381822301f0b06a14178cc3c2e088c8623b0e0d06234108342433128d0782e0e81424301f8e85633108c07c331185c3e33158e8520b108547e360c8e07a33138b83e070d0ec52380885078361c8cc263b10824260b138d8462a1e0e83a091782c3c36188e0562e148ec4233098c822330d8cc340b0f82c62170900c2218178b04e0f1a8cc24140880c4637088245a0c1181c2217178ec4e330c82c4a370f0e82418148b03e0d1289042201f85c5e370905c560f0d0e0320d188dc4a050d83c3215148345e0d0e040363a1e0c04a0d1385c36170e0505e0e1f0ec52281f0c87c370f8dc7a370e054323b1e8ec4a151a85c380c0f03c62151c8e862320f05c4603098583a170e0343a0f0f8ec5a0f0c8e85a2e1a8d8381810804560b0d02826150f0387e331f0b824021381c4e261188862301482424321e0d03c161e0e072381e0b07c3a158a8360b1a85462330980c6a341f0d846330c824723b088402201158ec24100d0e82633090585a0d1f8ec5e0f168b03e0f138dc3a0d0c8605e2e0d0603e170e8546a371f8dc363b088542617, 256)
def s26Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x7edb0e36ed90636edb06305d361c0063edb1063edb6edf1615edf161755161c759261c6ce3b9e5ce73df3ce73df0161619361c551361c59223dfce3361c5d36de33df061c59210e3edb00e3edb5edb0e36edb0e3161c5d16e1a0e12cf561a5eebbbe00e1edb45e3b9e3ce335d6edb0e14ce33dd15f5e1a5ce3b9e5ce335d5e1a0e15edb0e14edb0e1116561a0165edb4cf161a2de561a3de561a6edb61c25f161a3dd361c5e1a5f525f5e1a1cf561a2df561a35d161c2ce161a5eda0611df561a25d3e3c5edb1616edb165359361c4edb1654edb06113dfce1155161c355361c255361c5edb16535d3e3c5ce32596eebb3c7eebb3c3161e1c2161e1c6edb5754ce32590ebe5d35eebb3e255141225d3ebe75d361c4ce73df35e3b9e4ce3b9e4ce335d061c5d125d161c261acf1261c592161acf15e9b0616e9b0615ce13df3ce13df4ce13df2d9361c5de73df6ce3b9f6ce33db5ce3b9f0edb0615de33df45d261c25d261c6de73df161c5d27ce32db7ce33df35d3ebe6ce32d30165e9a061c5510061e9a0161e9a5e9a1616e9a1617e9a1656e9a1655e9a0614ce3b9f35d261c559261c359261c161c5927e9a0616e9a061259261c459261c4de73df555161c55d361c5ce32d365d361c4ce32db3ce33db5ce33db3cf161a13dfce33ce32db5ce32db261c551261c5d34de33df6ce32db6ce33df7edb0612cf161a161c55115d361c1cf161a455161c355161c255161c1061edb03dfce34ce32d345d361c4ce33db5ce33df0061edb061acf13ce33df161c5d3061c5d35edb06125d361c4ce33df35d361c6edb061 0x3dc5125d10675dd36d3dd571ef9e1c3dd5792d1575b9e5922d961c0d143ccf1c3c5dd26d2d143c5d30e75d30eb5d30e1dffeeb5d30e35dd36fde511cef1c3c5d3cf9edf5f55d3cf1eda61c55101255101ae1c31e551013efedb55d106bef155bef555bdf5553dfee9bde5161ef5559b9c512df551edf551aed3551de71e535d57555106555106935d55925961cdfee9a55106135d551ed1412dd141255106f61aebe25141a251412575def55d36f05141e612cbe25141eeffdef55141b551413575de7cd259edf5d3ced961ddf553ced963cedd551dbee9ae9a61c55141aeffde75d10635510633dd5755d10655d10693dd559ef1559effdf5cd141ced141ced961edf55125514123dd5515d1061df551cdf5559ed961cdf5551d9241159202d611065592439ba1059592029592419611069aa1059611061aa105129243541106d8a105d61c02561106daa105debc9255d2021d9241959202be92419c9241de9241d6110635d2023dd2419ed2419ed2411592411d35551592021ba1051e9241131c43155106b92105bd3555fe31ce761106bb2105be3155bd3555be31ceb611067a21053e3c92fc1155fe3c827e3c927d35553e31ce3 0x910943a37301900173a238484b26440c440f4201372834243816441f8f0a370e37123b0a3929372934138e268d054b0c34844301400b4309422042914257489a40571e9a36288c0f411f42168c1f4013409040553f283f0e8b0934523f1a381239128a2979063f18891b8895871b3f1b351b3502861b351a350085097d0a3d163f1c351c35393f50355035938301830c840183914190400736903d90348f421834733c8e82013682420a6d0a810c405680013681345536546d5734023b48460f4f0c37164b24730f36133f167f1b7e6a3d6a1c6a7d0935157a016d753470460934657905780c770c7704760553045214750152683a00730c7066730974063d0446016f01460c440939016e5f345d6d023f0938186c0e3b256b0a3b216a0a380937003f003b59345944274612691168116726650c65266226660c65096400630654054715610c620c45123a12364e61016001370136025f033811391137115e523410450f3a2848263a083a0e3a0d3a2445093a235d0c5d0948225c063a0b100f4809480e481e48085b0451095a0047025a1b5906581b571b56095504540447064700472d52015301534e4501480152031009484b5106500647043a4a45113a1148113a0348103a1034484f264d0a341d362134214802410e361d400a4c063d0a4e3f39264d2636184c053a0c480a4136403240364836390e3425370a4b013435360a3f0a34334b113a0a38014a0c4905341934184016450c480c48004705361634163412442f46293a2e45293a29392e342a3a2a34294426420c42263726430c4209410040023411342e3f0635063e063d003c15352d3b003a01390c362b342b380c370c36003505340334003401340a340c34173303140f14011228160c30262d0c2001160a130e120d2002122414091223320c32091e223106120b2e0f30092d022f0e2e091e1e2d0a1e022c092b042a0929001202281b2406271b261b250624092304220612061215130c1e0a120a2101140c200c1e00120517011f0c1f091e131e041d061c041b0102051a011901180417051714170415031601121312031201120015011412131212111210110c0c01100c0f0c07010e010d050c090b040a0709040804070606060505040603050204000101030102010101000000 8 8 (fun i t =>
  if Nat.blt i 336 then
    if Nat.blt i 144 then
      if Nat.blt i 48 then
        (dagLookupFast 0xf343a16e3a7807dd1b6c4d8975a4d2a336aca1f1c6c0b6f85b832ce9ad369ada2a28249c265e992aa2cf80d5fa477b9b5566b586a5c2d5ab50b136642d8ecf3818cab2ea0b24291c986222074a16b437200e8001 0x418b44059e41f824257c41d744166c40a5c40a5840a510235040a3d40a36403244052340a1c4110e40ab502eb4413a7c20a5c499e40a8fc198d40a83c5c824137dc586c40a65c5b58c5a52c564a81243c2042c5936c492f0222ec441cc030a40cb5c35b4401afc58a240c8fc398240c65c1e64c020a419b5c57b4c56a2c569a4198f02150c010ac5558c5451c523640125c131c40c0f40c83c558240c6dc121c42183c5482c537842165c0d0a40683c52824056dc111cc218302a82c5171c1e65029360282f0271c0050ac4f82c4c7c4096dc2f6c4205dc48584183fc5039c101c4180f41f83c4f8240e81c4d8040e6dc4758c0f1c40a8241f584164a4023a402234021c402830238241375c2e734026540259c4e584135340243c4d3681e29c2e28c0e0a41d83c4c82c4b7841d65c0d0ac4a8302582c2e7dc497902278c38650245802152c33430104201f360040a40a83c48824167d40a6dc47584004bc2d4ac2d3ac0c1c418b5c46b4416afc44a241897c1e86c45824176dc1d6cc1d5c01f50c001cc190ec4382c427c40675c0b7440965c3f6441b5dc4158c3e45c0b3641c2941b214180541b83c43824067541b65c4058c3d45c0a3641c2940683c42824056dc091c41b83c41824067d40675c405840653c2c52c2c42c083640683c3f824056d41a614065dc2c36c2b23c071c4150f40a83c3e824167d40a6dc3d58c2b524004bc2b4ac2b3ac061cc3c8301d82c327dc326dc3b5d01c5801b52c324b00f4ac1d3b0193a01a36018230031cc3a0f40cb5c35b4401af40aa340c9fc3982c1e7c41975c1e74c1e6c40c65c1e64c3458c385141837c32364182dc372c40c2940c0bc210a40182401364042f4051c40183c3682817714016d4036940165c2736c262f4001dc251c4031b400174010b0150a40cb5c35b4812a340c9fc1e9640193c1f9240c8fc1e8ec3458c335141737c3236c19304172dc1d2c4122940c0bc1c0ac310801406c3058c2f5140937c0b3640935412314012540f2140c1dc2a1cc281a40c1340c0f40c83c3082416794017140c6dc2c364003540c1dc121cc271a41683c2f8241379c2e7881e6981e65c2d364002d4000bc0d0ac260840683c0b82405714056d4065dc2c36c2b234051dc291cc251a4150f40183c2a82408714016d403614015dc1236c0d2f4001dc291c410134000f4018241468401364042f4051c4041a40183c2882817714016d403694016540361c24604015dc2736c262f4001dc251c4031b4001740013c23124110f4010b00d0a40101c2200c218301282c2071c1e6dc1f69c1e65011360102fc1d1d00f1cc1d1bc1917c1c0b00e0a00c08412b5c1bb4411afc1892c1a82c196cc1782c167c40975c137440c5dc1558c105140937c0b364012540f2140c83c178240e7940c75c1458c0f5140037c0a3640183c168240d71c091c40c83c15824017d40279c1458c1252c083640183c138240b71c1236c0d2fc111c40a83c10824087d40279c0e78c0f58c0d52c0c3640683c0b824057d4065dc0a58c09524003bc073ac0836c0623c058300982c047dc0371c026d0085800752c014b0054a006360042fc001d0031c03883037820367d02d7102c6d01665034580325202b4b0264a0134300b4202f360202f01e1d0171c00a170020a2b8832ad822a37d27a712746d1f1691d7650625d2a05829c5226b4b2594a19743104420523b296362342f2171d1fe1c0f11b0e8170490f0c50b0920a03905001000003f 14 5 8 10 2 5) (i - 0) t
      else
        if Nat.blt i 96 then
          (dagLookupFast 0xffa7eaaf817d46f02ba8ce52b867dda3532d0a31f2c0baecbb79ed45b122ba5ac16a65a2ba78994ce34f88a61858129f67782dd466fada0f5fc568b4fd52c942c4eb02d6c9501c485e9122c4040d18229059800b 0x49ad781b4482ad269fdb65b6d8eddd639236db4a120b5dfad116abe52aa3697e3e3b708617163911cdb03909b4482592b8e400d900284a6d1308e4aa2901864b8712e0e427b920dc483212cc0432e05c7a45cd91728448805b0241ad779b44167f6b96dae390687ddd63763de40db6b28454877403432d793b44228d0c9fdca5b728ee4963915145cdf903649a09207b41961013e430d90c204300d16a1432550c5b431611651414d9011c4040d0cb515ed116a3e3a850c9f4325f6695db5638f51480df6b36448c5162d430a7721c4305d0c0b158290c5b431612b51414d9032440471010e4040d0cb5dbad116a34327d0c97db56370514b0df6b36448c52c25dbc910c21dc8710c0fda0390c011500060b517ed38ea3d9a7f6697156385386179605d51168dc5936e34c4581c0e83929e74bf3d2ec412f092fb44a67929864a4d929204301f6806e32d12f9fe2e792f87e24d92f21db81d2fb5e32d12f9fe1e4b88364a6d78bb44ba6d2997e1a29291de287368124a6d789b44babf8592e220929824b9b12e5c4b8712e0e4bab529954a6092e6c4b8712eb5132d12aa7e1a952e8fdea352e8312e092a7d4b99787584b90f8642e142851b5142d37aafe125c4a8a13e0b846d139b04d1c4339d18db49b5d0cc0dbaf926b4432b90ca6432790c8e432192682461ed0658404f90c1fda0790c03da00b83b4e0ab909a7dfe9b6e9edba392687e060b7e7b425677958430fd0f3bdb87f6e0349ad783b443aad26a7dc63b8082df5ed1759de1610cb5e0ad125a3da21b6b3649ad781b4432bd0aabdb63b8082db5f36d74db5937758432d77fb44868f6886db5636c51dacd918b5dfad236af42aaf7caadc21b7d82db1f36c6cdb1704158426d12b8e40209007440191005c427b90adc4b3010cb845ed1179e45e391786105eb7b1ede80906b5de6d105afdae390687de20b6b7cdadd36b6445d776b5cddd63763ddd47f7403432d76eb48d28d0c9f4066f6a9a4325f6886db5636c5145cdf6b3645cd77334448c50c1ddc8710c82405f10174405b1015c431612b51414d90324404350103432d76eb4406bd0aa34327f7182da1f12c75da1d3686c43177685cdb56370514b0df6b364b0976f24430850c010f4010cb440e290186431610051414d92a244040c1502432d76eb48d28d0c9f4062f6a8a4321f6886db5636c5145cdf6b3645c9769244a4850c010ec0048b511ed368afd9e8f669f0f2184682115f3657510dd03e6c0e97044581094440370fcd901afd8ab50aa3d72850c9fcd6750c97cd6576082c85f11975c85d10c6dc85b10c5dc85735e58d29451837cf0d9123140497642446087051c4303f210e0d608337cd5dd42a74cd5b4126ccd5743158095474637074db1b31d8897632102473350f406d762b444e6d01974063d0159c8561134fd8535014b4050f1e41d74db2e2f45877321c4445f040ad7e0b4f7b42567435849d4d0c3f43cef17364988760830d60b5b79ce5d7396d0c1602451d14dc1c36c68c4081cd08d90125c58710c0fc860c3382d69c71e6506c70070ad7e0b557c499d73074499774158430ff1536498852683d7e090e81499d74058c50db5e830c60b5d7dd65e7346d0c1602952cd12c114a068d8061c 14 5 8 8 2 5) (i - 48) t
        else
          (dagLookupFast 0xb69f5f72b645492a429449e7b74c9794671dda324c45084a10429fa73bfb7516e4adb3b32fc62d8bad96b52a594eee963d1b8a2c5440c81b4ecb9bce326a611cb18950927d247c08360fe41d9236a45e7885c08fe0da00b8000b 0x126b4432b90ca6432790c8e432192682461ed1b5840519183e430d90c284308c8f22eb6d089ae4fa9c84a649a7c789e15e59268fdba3926872421bb982209ed3d59de56127534f51c75464990d0c3fda0f93d3bea4d92629db8a12621d98808e0d49a152682481ed0658404f90c36430810c0d4320c8c82459e7ba77431d50c6dd99af6d58e3d452037dacd91231458950c21dc8710c0f43007990049ad7adb443aafa3a949a9d269feb6778082ecded0e59de16127534391fa3464990fa936498a771284982f710a419613b46404f90c36430a10c20430350cb5226d125a3e8a850c97d9a576b364ec97a224dc8710c0fda0390c011b40126b5ee6d10cafdb6b50aabee2a5269feb2778082db5f12675db5d36d6c499976d64ddd611847e851b9236498a76d284982f980a47ed13bae46699209e48259188646209187b205e9185f46161013e414f5183644881470d4602944084241d18b521ad116afe3ab79ea64625f8d95e8e0ba27ceddd2346de39b38e6448177b858e79448050e74db9a1c4603d18011b0012682519ed065851919013e430d90c28430810c0d432d484b44868fb5a14325f6695db563b651dacd94625ed493721c4303f680e430046b0047ed119ae4827920964e23920864620918684619c736646181185b460d9382846081180d47e092074481b10a5c428f50a36514350a0a51021090742a0c8182459f7947b429b7b3589012f944ae5109203bed0710a0f428046a00462d482b445abf8fad42aaf7caae7aa480a84625fab95ece0bb27c8d9b78f6ce3d91205ddc1707e58460ff9e3eec4f4713cea071180fdc03918011a40118b4482b5189d43a092074481b12b6450d710a364aca10a0a50ad130ad50a55418a4c22542824c1b1305c4c0ad301c4c0293dee4839d0adce77693dcf432e366b643ad1209e482592c8e502187e7a461179d44460d92c28448807d0c460290c04da00906b5de6d105afdaeb5059feaa750687ec2177882dadf10575dadd36b6c415976b64501776b5cddd63af3de40d90529daca11521eb835050be5c290605de00d26b4432b90ca6432790c96432192682461ed0558404f90c1f43037adb4d9ab93ea7d9a9b669e49a5f6696d9a392687eb20bab7b4f567aa584f53f954e4992d3d3f498ed261d1e8712601db8012682481ed06584e919013e430d90c2c430a10c20430350cb51e2d116a3e3a850c9f4066d0c97d9a576d58e3d452037dacd93c35448c51625e70910c2143077721c4304f68124303f680e430046800432d7a9b4406bf72ad42a8f9aa14327fa982dc9f11975dc9d3726c431977264e4963a851460df9036460b79a2c430a50c0bdc8291fb44eeb938a64de793a9646209187b461cc7372461611249460d9122f4308d181c462d1059e43a09257c4d5d1336c4ad710a58429447250428f50a364e4bd03244148d0a1c4443937824e1f1376c4dd61371c4de0936584d929323a4d88d361c42a0c738244df50a65e9d613553e99493543e950935371c8d93529e902918b51d6d113afe8259188fe8e0ba27c4d1d76f74e7db13465e7193a158e79479e491c52118371d0d91829dec9f9d1ce6c579a0a406b50aa1432550c82405f10174405b1015c431610a51418d90a244047101114339d18db49b3d26b4432b90ca6432790c96432390c8649a09187b41561184643109013e430d90c28430810c0d1bc3125a143255053640c91011c404390103462d116ad42a991295402190f8543a09257c475d1166c459910a58429446a50428d90a1c4280d21a1432550c5848545053640c91011c40439010342a09167b411710f5b43961164a45909021c4080d16ad40aa90aa91aaa1189543a091d7c459b116644ad710a58428f90a39428712b0e4280d16a1432550c5b19d690c5845945053640c91011c40449010e4040d0c584c94505364047101ae431ac676a431612b51414d9032440471010e40ded316f40561035240d290342404d9022f4147101ad42a850c9543209017c405d1016c405710c5842945063642891011c404446510406bf99ad42a8c6ca14327d0c97dba5771821b5f119751add10c6d1a1b0566443174665ce61606951460df9736448c50125da8911821dc8710c0fda0386403246d48db4da2bc8badd9e8c85a1d9a7f66971e6548a82221f3967520dd3666d1ddb05564d9974535c21d607f511f0dc7b36e34c795251c09366211d873660f0f0386e0118c01018e431612b51418d92b244047101114043920db49b5d26cf4332057c6433036ebe49a09207b41961013e430d90c28430810c031840b8182df9ed0959de5612753430fd0f3be4cdb6e28498876e03 15 5 8 8 2 5) (i - 96) t
    else
      if Nat.blt i 240 then
        if Nat.blt i 192 then
          (dagLookupFast 0xf323b6be9a38cdda4b33bc72f08abe22ee5b89ad85b12aacca6a68c79b42606913a30a8a121698299ecf73bdbc96c959ea622d72b54c14094748f163918dc43494d013210be52ba0a45261873312d0215049c009 0xdca0cbf82fa1c77265ef584a41ceec4c070afae0be47c499d7156c49977d4584493d0c3fc54d926214984d2683fae090e81499d50c71f4d61124fc50db92832f60bc87ded1e7926df21a4bc582d54b924b26d08a336ef8b4061c462d1059e462551f82495f11d74531910a5c429610a512bd410a3d428d903244148d0a1c4b839110842ad4bab44229feaa5ed2790a8fe2a35028beee250a83e6a09087df9db10a65e698d0261fa563e852f95290843f04ebb436ed0bcae2ef5c710a13c0c290cb5e4ed101aff9e890c8f4062fa98243197725cef447020a466d7e6b4f968be59a4663d1d8b2b543bb23eec47010af9163e351f84d9112d40497131c4303d0c094320fe482431b50169c48712183f8e0be278485950b61c34290683f8609056d415a7111cdca0cb682f81c77265ef584b5362d0bcb31ceec4c050af7a0bc67c425b7c66454577d9584251d183ff7ce7101c4603d180947e0fde8243a07dd80439b50e69f69610047c3c710a82429ad1f5852909023a4088d021c40a0caf82421d7db7340995076140967b4584214d0243ed105073ff74d90829f14830e0a4760fc682f71e11d6548d870d0aea20cb182f6df7b4792b9e3a865ed184b0582b54b9143268e8ab36e4494040a42a0fd98253df50a6d409a7da584012c99422a8eb0c1c4260907604108d041c426d11aa240a2901862a941392b400712e0e4442129b44c2592a8a4061929824b97118b5f66d14faff5e89189742a4f7286f6209176d26190a95c2ad40942bc0070a80ef5a0bd57c419d7c46c42597c46446d77d458f49170b36540a51b214184d1805418051b83f5a090675419c51b65f4d63d145c28d9502941a0fd582415b50569c24711b83f5209067d419d50671f4d610653f0d2bc342c20d90683f1209056d415a51a6141977c336f088f071c4b43d390942a0fd28253df50a6d409a7d158f4149004bf090bc23ac1873cf8329a0b907de41b79069f3d74a5582914b904b25d0bce3b288e8a3362848c031cf343d0c82405f10174405710c584294506364289101074060fc98240df50271405b7cc58f1d494d4bf1d290143f2cdbca2f53477901c5346d01174042f220a406d49fb440e9fbda54426fbb9942a5fc78e27a310183f2609037d409c5016ddc963bd524752fbd4af20dbb42f42877901cc5563c651424dfc436404950f214320f1582529e7c3365320fc682529e7c578264d90982426d14aa240618995041a0fc48241977c336f088f72832720bc171dc9b49b36268bc981d25c7112b444229018644a09115c456d139a24167915824e5d1395c446d7c0b4442bd10a3eee89109fef6790a9befe0bbb7c441d7bb74eedb3be58ef1479149444dc953625070c48330e08c27d2e5c4b86d1d9949d6130160be522dd2cb24a1610c963a2ecd8ac2f29c74a01c1345c9313008290ce74636d26d749b3d26b4432b90ca6432790c96432390c8649a09187b419611846404f90c36430a10c20430346f0c49a09207b41961013e430d90c20430350c82405f10174405b1015c431610a51418d94924 14 5 8 8 2 5) (i - 144) t
        else
          (dagLookupFast 0x87ca8607830c80c97e897955764c73ca6e566a5066ce63cc62075f4b5e83599457c755c854c4540351c9510351004ec94dc44acc4946468b430e3d573c053bc139c83807360831d130852bd3259923881e941a1212200d53079704cb018d0006 0x70ab444f3fc267913c7a2787df46c89c873708e1b0a44e0a89ed7855a2279fde33489e3f7c9b61a0a4256bc26d108cda1297ddd2484a1f8419a121dd7e399ec490907e19004252a84a3509412116c422b88447108872110a45c08846b5094aa298d42504845b1088e2110e422148441108da8ebb44214fbba9508c7e7b8d4230f9ea1508c18ea82420fa8459783b1a115dcf6b7bc56108a1eee4242277aec2b0c000efb51dd699eebf46cb8e992d1b0e3b60b46b68ec6cd1aba32870050020c82402f8805d100b62015c418b082945029b203244021a8339d0c6da26d7419a1bf33900e26f7c244d68832b9065320c9e4190c89a090c3da0658424a484519009f20c1f13e3c8301c7383706b4e0b5c8269f81536939e44d0fc120b80bda0959d9eb1be94b792320c3f41e77a4c7f3703a0cee4039080ef1064124877402d99c9a901b066a5e418b036545029b211304204889ad7835a20eab44d4faa67b7b4970382e00f685d677fac6f952de28c832d782da225a3ce52d9aa2b7f1b6ee2444d6bc12d10657a0aabd253dbd64b81c16fb7cdf6e9b0d6378232116a420bc361410c770e0df415b082b235fe3202bcddd74862d12c4f20a964051483a0912be21d741a0d88296105288d7504146c828911377258dc41990806f1135a20c96cd444827b90eee21dd443390876f06b3d6ee3cddc44826d105d5221964171481ad102cf205924196bc0ad110d1e7296cd515bed606e288db36ddc4895dfa24354365e4156836295014b2078a41504809b103b020e5819e94826d111d521d9644714862d780da0d9af4155635eab544b6f48ae0104359f067360d458cd87c826d1054f2029240104801d1002e209ee415b886341056220cb842f6885e790bc30d47a18e8825479035aecfb440b5fa427b35c920687dff05bf9f3483a2175dd20b9b0d63671eefd1f4196bbf2d100d7a0aa34193fbce2b54c16727c432eb9c9d10636e726cd24b1aa1450c1be90364306ba68d10618eef244183b9c8737989202ca4238c842e92acc0cf504acdc826d067d52549a8912d0da29002c2004e4007c806d1014ca01824aade804d92a17a051c4136880a8901cf20058400a280125001b2001c4196ba4ed06851a0c9f4033633669064be7296cd515bed606728a1737d206c85cd4661a21231ddc4884ad77d5a211afd7735be60900c1ef782406fa809c500b6ef658cd4a49352f352566a4240277bd4db7c17a4d1dcd6389344d0087a0101c3e00806d7345a203a7cd54a8426f774ca0a97de71d9aa1864c220183def0480df50138a016dde6c9bd963352921d4bcd4959a90b7a9b6f42f4143b9ac710ada239a240b3c94e590ac123974472d88e57108daef2b44215e8428f77512109fcd53c82a6f77c76f182ddcf8841d7773a6ee6cddcc9bc1637728e6c494226e31c70735a8e5b41c95e37e8c6f4f8d1961911438e08713e0dd751b4e832db070ac0d5511a66e348d865180c6244035fb26b50551e9aa14193fa4e75064bea99540327b264754c16727c432eb9c9d10636e7264418bb9c973492c6a8514306fb3cd91498a112d4024baf4910c10e051c4181f9c8390604e7208183042fdf3733a8b674d26da2719349ae8bd58162a3b64dc531b68931d805bb249776908091cd261fa4c273900a01b5d93688226d00cba018fce51a80e2d00ace72584109fbb13500a5a0143ce48280cff5e9eec836db65e93c77480e22e17420278102b75c16de7b412b3b596117a9a124f4187e83cef0b9b2262144c27aa60c60c16e979d52ebaa5b739348bc58160a3b60dc529b68831d7e5a020736a9b2112d4024b858710607a0c09 16 6 8 9 2 6) (i - 192) t
      else
        if Nat.blt i 288 then
          (dagLookupFast 0xc00afe1be8af81be02f61ba9ad6aafb2a4da80a984a586922a2167e59f067829e027619d06686933a2ef862de79704daab61c970b5821584522134a4448fca3838d8431a4b4928a48301e1464a12b42ee072400e 0x8e9b11b0223428475408c8a11a1c2345c80d61019ca031c2362a4642d028520182406b88056d009ca013623c5e47075028e20303230048060f8f4147071402dbbd4d8909791f1dcd6391c04d0087a010122e00832d101c92018e4071480619062c2005140a6c800b10894210244021a03430874611250229689961086ad1112e218c444a08859c20982222f042971021b2040340d0481591031b2042340a2a43140874110b2e218b042dd900c110d6f4026c428bd028e2030040307b260889b8a016d406c28057484ae71d362205e80074878e210134001fb1c0c994193182258e39a1b73530e685d22cb84c0d892979231d244399a44f3d879150121000832d101cd2038a4030c831610028a0536400688a891008180d024196bc72d21a51a0c9f403379aa69064ba018bcd5148321f344366d58cd8a285cdf359b21735ce668848c50b92e69244524283077390e20c0120c0064e0cc94118c71316da5b5a4b1b28775d3206c60cbcbf0e9791c2c23657c5c27079400b2681441c20828280b004154282a590fc12257c442e8991b131ae20a58414a2828d9051223ce7403b1a67590c69a18c8e2b8c87ed11dd723ca648d3c8f259314321882430e6860e4819c2183643049c6ed33f5770fa6e1f3dc3e5930c3e7e82cfce7c54e78b1b23d2543f6bc6ed38d5320ea3e292dc3a0b3eb9f0d364776b9fad3354f7138e4316b9fad11e57ef5a6e252dc3a0b873e70e6c4c1428320900be20174402d880571062c20a5140c6c80c9100dae99b44075e82a6f8cccf1a82cd4f880dd7353a66a6ccd4c9bd5634f24a01371fa6c860d73399e6b1c413688f2592ec520186400b080145001ea0036420488e48d1e5af0fb44bd47c62892ccfe6a9e86937c323b872c66c51cd89285cdc7d9b70d1c48d6bc3ed3354f7118e4316b9fad21b57e9ea6e2f45c423b3ec166c7ccd8c8862d78b5a25cafcd73da765b86c170d74e1ad9c357107412257c4b2e8885b12dae20a58414928287d050e218b5e2b68966bd054df1482e26f9c31d388b623c65e18c9c49638824e9d1c430368602c7b05209824086c8109d020525a074136880e792cc320058400928007d000e21111400063d0091e5af0fb4cd53d0d26d2cc9a3c8fe191dc39633624f0d1ce102a85c2c7985102b520369c2ebc7e4f6679b1eb1c402087fbe0fa741f2d83c9907f2c0f8491ee38832550642a0c82402d880591008e2011640206804010973a27cf423983ab2913dfa27b44253c84a19091b21220418223c041090521204 14 5 8 9 2 5) (i - 240) t
        else
          (dagLookupFast 0xbfa1713aca65844a91f4f0e9c0d245a40348028e0cfc89b91244e031bc507298d835a82328a6308c115667298d4f8e8a54f091c47311e553496512032382440c6a78d01188630046000bc1148c1e2c36184c8041603140408002 0x832d0a950a039a4192a83160a7a8a05364b2689b491008d109184062480c450085201044020089ad100d120c9e403248323913412007b40ab0801590929211464008483054a58a20cb4407348063901c520186418b080145029b200344d85080091008b20c82418b081145029b20cb4407348065901c92018e418c652d89062c2005140a6c800d108982102c400508040135c8146662905c5151104c114878288d0810d902161451428a9880e0935b3a035828c8a850f5018e1441540a148260935b8204364085e8109d020e2040a4b40e8060f64c114971402da80da4a1b420165406c2805778e9b1472f4003bcb471000d9421a4222e8004d0087a01014196ba4ed0aed1a0c9f4033655669064be72964191e8062f354520c8729d0c5356f7dac15a5142e6e564d90b9a9543442463afcc11494a1125ddc4885c848a8d108184182f9c8570e0520c05298085280ca08172c63c2ab1b1945049bee13645262844b50494a012541e438a871060bec9154181e830250602a0c83c2b0493de50636a0169418cbcad07619b2112dc24388305f658aa4f83d8d04821e76dbc20865890c312177951c93c364004b834290002f28034130481105020e204154136893e8900c320063278a08e4ad000e2001545c1c8001104ac26a364d4389a85504c113a504088281071020aa0683dc304815b502b4a056540cbbca507619b13923c52388145c9b0aa2d0f4000a8320f964126979418ea805a50632f2b58e54a2800df949b2112d40053c985503412057040a92818d90211a040d40a148060f64c145271402da80da793b420165406c2805779320ecb36e505e800749b0e2101be4a348005d0009a010f4020388803394193f82dd4e39c9b73932ebd61ce4ba4dce49f1b13d2f2763a4e073450bebb13e481e0382b39029350325cde80d7100ada01362565e81471018012da14193a8064500c720c8de3d18831609528a063640648804290084201072660c8041391ac721514126fc80d90496a12294024a83c850605ec90a41813c781d0602a0c83e47050dde500b4a0c65deac99dcd90016a0c0be3a144a5408a05265062505c99e3093a812e0625f690da7932c4c70864230bc8a1096c12246c868bf1c1721b9b4362f24c5d1d07089801287624f511ce3095831120a2500c4a60a392e127588807b1c8e8888012a83e43050d9e4933c4366186cba48570921b20025400024400104c11206440814826d23a5111f8e4030c491410015a000a4220881a0f90412056940acb9ad91032ee7736e3e468142c8785215058e7051c9e0901b4712323c0047428902811c0a 15 6 8 9 2 6) (i - 288) t
  else
    if Nat.blt i 528 then
      if Nat.blt i 432 then
        if Nat.blt i 384 then
          (dagLookupFast 0xd6433edcaab0cfbdaed8fadc6b41ac86930a406900a402808993a640969621d7fc5fa27b1de447885de27325bc863dd51f4c40fda3a28ced320cb4a2c08a65214463117885c1160837105c0122030c0a10188003 0x4416a60ad39cd116e9b2d52e8823f344318050e1a6685c749d8e1231a42e2f9ec3b0e8517f04e70b1cd115031bee136e4068818c50e14a06254364382c71280ba1b0f4fa0a86e0f9c412067940cea819b5031bec336cee68818c7160e27b59e68b09f15d3e29c3d4f87a969ed0d021bf373640852810749d0e7361a4082fcd4291041f348287ae30f5b5103297b504003a4e4738f8d20017c56159e60cbec166b71cd6db9ad973c2e97c362f446564749c0e1221acd62fccc3c078567405419685da8500cb20c954071480625062c1745140c6c84091008e2011a4022a804490088a010a402085cd40b928177b44215b0da7a1a472118d2ed049e9b10b2dc373686c5e5c4ba3d8e1580a868110d00e0900172a82e70510190b92c279392ae15100222001c1e002e968996850b42c7c82880f10d9dcb8bb277644ecc65bcd8ab054360886c070780132e9211b68f7409e210b7a8201b52f1689be6f974ca11974030f9a21500c1f3282868e25d5bd00b6a0165cd4c99a18d00aeef5362e05e5b877358e2591b4222e8b83d00859550acd410804173501e1f008e769102a93bcd2769986d0a5ad623527270468da8bcc512240e43612242205a42a1b0422b0383c00480a8b40e16b7a4b8a89d1308f952731e2ce3880431392d1685823c309c4088e991687a238648320900b7a0c63418b09c945029b2011c402348042900c1214684026c9c4bd028e2711a4061480c01065a2039a403328323500c320c85418b659969062c169512ce6e814d92c9a2032440238804688b8c2010e4021a804290082201032ca04832d78e5a434a34193e8066f354d668994190f99a1736ac16c512d46f9acd91e1af0c34424630d0b7981620c294524283077390e6681222c208303d06059640acd010830173401e1e00413688f25937c520186400b080145001ea00364725e840911c91a001c40034800550005201044796bcbed136d1f2ea24b33f9aa7a1a4da59934791fc32391e43f0e58cd8a39b1250b9b9623642e439a07f868e7081542e165502b348421705ce6078740108c1ec082420d28459508aea110bd7615bb8210882e18004256bc26d108cda1297ddd24582410943f08334243bafc733d892120fc320054ef8ae3d114322bddc9972908e3210ba4db6c56260a94215b502263052408a8c6112322b96855db8a82d1111829004826d0add51569a8912d0da28a7c32005b400b080139001f2001a22030800550005200044000651c09035a205a240b3c8164902c72056340cb0800f5029a10f3240a5e8547d028e2051640a2bcb45100019572e28c0451408abbb14402403689966500c6a03864030a80608ac37a035f406b8804e5009b1562f40a3880c2901822030328604826d132d12039e4b30c8016d002c2005140092800d90093a001c422228002900022000328404545e88719153b42a0a04346086191518221630542a1371e10a18 14 5 8 9 2 5) (i - 336) t
        else
          (dagLookupFast 0xf60bca7f207c23e9bb8aedea3781dd0b740dc876e2d537429ca37261c9831c5c512f31ae76a2b9ed23df87420e77db1b9f65c580b59b54324f8920f3aecd2c3388b0f263088821847a616443ce0aa422403a8007 0xd3df1ac7a35ddc84719085d26db634d086ad40cf811a58c3596869168cf01209b435754a066a244b2548a3470c8016100272003e4002a8002900022000333a0481ad102d12059e40b2481639032c2003d40a5e8547d028e2051640a2bcb4510001a01854030480d71009b2812f40a3880c0cce011a57a34f6869140d2c11a4a84dc78832d0d350a039a4192a83160d1a8a05364b2689b4910188a010a4020880401065a2018e4071480619062c2005140a6c9b0a1001220cb4407348065901c92018e418b080145029b2003442260840b100142010033c5c82608cf3c280684086c810b101ac2031c5002a8142900c1ef78233ee2805b4ce3420165406c2805778e9b19d2f4003bcb4707a0d21117400268043d0080a0cb5df9686b68d064f9a89a4192f9ca590647a018bcd5148321cd1436fb58354a285cdcd49b0f33442463afcc11494a1125ddc4885c87390ae1c0a4180a68410d00199b02419688063901c520186418b080145029b2112842048804340a8620cb5cdd690d28d064fe688e403179aa290643e6886cdab19b1450b9be6b36cf65085c97349221221cf64083004cc801d5b53a96873e8f334f9c49accd2e6fa5b34499bc92ccd1e6ce3b33439d358390a2718dce29b0f234d1a623b0c332969b12cd1a53a1084658e03e0d35e1666828cc04666050740604c00c750a01964192a80e490646a0c58314a2814d9019a2592c40238804350085201082660c804013fb7a0163406b8804d90997a051c4061485a85064aa018e418b085945031b2332440238804490088995104021c85a8cc6d0a0c9fe393a8066f994ca0c97e392a8323c3c46f3e58312a2880df3c9b23c35424628a4a50092e6a244404283077390e1321a4182e8304ccb0920c0fcd01d88429060299404322b062144c11b97d36e5e6bc24c74594f1e25e7e43a4c749f8e1311ae382fc704f8e078120ae380bce16104aba0c3f44c6f854db919a2263144c4a89887180e2260fe7d066460b9ebcef571cdadb9b594be1b70e35df63a4f870980d66d1702214882d102cf177994411a881610b289875042c7a880d90192205232bc3a93c70978d26d124221c8582917021865025c0c882d10b5327e994252a8a635102c2165130aa0880d91211a4f1c25a34638490b052160442d6a63ed39d4f43493e5d230d23f3dc6a1687cf50a85a0cc6c173c6c868d25d59e1a32a165dd1cb7cf4db9d179842ee72390d06cae85eea0a258110d017100020cb5e3969cf28900c9a0c8f4190f9a8650605e720acd010830170f00186a82560c85aa90b54985a88f9331ce551046a20584267c880e5278e12a1a314250d8390b0521604302b08253d0b1ff3b394123bb1873908d209178e6271cc3f178522005441045cdbd1031a16232b83a93c70948d2160a2500c88209278e1271a30c24858290b022168330f05101a62032a165d42cb26156220239714588086858ef4a1c95b0bdb614498222002e2e00313066220b9d3c984782e0d25b19747ae98036cd85a5682c9e8512508cd80a04000c0bd2095540c7a824d9049a21228412388a4591001a093641268824711001a2083303045bdc4b5b6a20654003a4f070920d20017c5a148a6d1184722a8a4030c8b871008922e0e 14 5 8 9 2 5) (i - 384) t
      else
        if Nat.blt i 480 then
          (dagLookupFast 0xa511a347a0ca9cd098d0964a8d648521818e782670dd6b176986694168055fa25f415d485cc25cc05c8157d351d84f0b4996431a3f8e3bcf3bc03a853a4136112edd2b0f24d9214e21011f861f021f001ec11cc8181312180e4f08d605cc0017 0x218b440554a0a690c46a0e8243af8701b145ae20a584149c828f9051ca0a1c4141c82835050522b04402b080d4901a52033a4026ca08bd028e203a54030a7761100ac203524069480ce9009b2822f40a38832d100d72039a4191a831acb33520c58516a2814d92d9a2032440238804390086a010a40208832d1064aa0c82402f8805d100b22015c418b082945031b20a2440238804590088a010a406008063906412017c402e8805b100ae20c58456a2814d9159220cb5cdd68806bd0551a0c9f3b9348325d064787a8dce304781f10cba9df74418da6fdb10632a0c5d3b6b9d2160ef28a1837d206c3d8d10918a29294024b9a8910c10e721c4181f9a038ed06e210a4180a7641106009f0b53df699a2bf33d1e669f3cd3599a1c3cc29ee823daf9a59d4f5ba6666d37cd999994d9b26665d3d8b07a944f41b9e7361ea69a34c74a969e22cccc53a1084688e1e10b3b015998141e01816003a34280e69064aa018e4191a83160e728a05364b26880cb1008e2010a4020680400e86da26d7403a9d1b490668226cfcdd9c807310665f32ca4199089b1f3763226bf44d04735ed032c23c56424a490139009f20c364184e8308d061020c1fcd03c83071060d20c154182483044eb0820c0e4181b9a031060520c04d03059f9ed04ace7958e1eac89d4f84a92094fe1e9c89d2d17a1a0c3f41e77a4cdb3713f1c2344c43c707d130eefc1ccdc348985f370aa2613cdc228983f3706e350a44c0a89ad740da437abdeb4489a7f36cf20c9bdeb3489a5f36cb2268fceeb1c39590ba7f0e4edf66d9b49d130eefb1ccda348985f368ae340a50994731e9088f1ae1c4da2084430e5a8212ce4159484b18e53d1d1103a5dd0db621a66434c84258f9ef19016226dc3e83850d301095fe7bbe4536e742d12c4f4349a8692c9524a1a48f44908691d0d2161bac43651392a10fcda1a1a2482c1a0390d034d685434088680704800e5d41cae2515a510b3941e5442c686c3c738414186289983583872c40e65a4409a8812c81e4a20471ca82880e1101b1443444067e8ecd10192202d8cf1c8801a6ac2a20044400383c00736d73f5a436ab39355d166a1b4b9c39686d27d0e4a1b479bb8e86d0e71d63362721747cd88c338733606a170b354159b0210b82e6c03c6600826d140d11c29e4a9346ea59001b200274003880069000aa000a413dd0ff7143ea1c1d0507986e721065c1c77ae1aa885d3786a62173642e4e848833d8f2171c42e3485c55090767b0c42e148a411035ae79b4cd7448167f35cf2059bcd7348165f35cb2058f40d0f9dd633b1ee9036cd64e85487998fa051d352399ac69028be6b1542a1fccc37190522d0540307d1a0a1a38a016d402cb9a9937a9b7452f50e3b9ac71438da1117402166a02a215a440aa50d24a16461b429c2584e09d1b53798a624846380388ac3624054360883c00709e93a2a2484c4023c9cc31392d20cb440734806650646a0c5b2ccb483160e028a05364906880c91008e2011a4021c804350085201044196b9bad21a51a0c9f403279aa4b3448a0c87ccd0b9b560e1a89c137cd66d0d0d7981a20c314785bd00b10914a29214183a6fc710607e680d418179c82b340420c05c3c00832d14250a01964192a80e2900c4a0c58506a2818d908122011c4022a804450085201044036a6f6d12a4df41994232e8061f3442a0183e6504951c7a237a016d402cb9a9933431a015ddea6dd0cbd418ee6b1c4222e8b83c668566a03c3e0110ad220552829a86d0a6e9623527248468da8bd0912240e1b80a86c108ac0e0f001b71c374f49715124262731e36c3880430dbac2710236ef4806090a34201364e25e81471388d2030a40600832d101cd20c8d4030c83215062da0c58370a26d8dd029b25934406488047100872010d402148041100819b5024196b9bad21a51a0c9fcd5348321f3342e6d58376a26e4df359b70c34424630d0b75d1620c29452439c87106059b40acd010830173401e1e004136892259014520186400b080145001ea00364725e840911c91a001c4002a800290082240b5e1f689b68fa0d12409fcd53c9226d2047f408e4810fc39633628e6c4942e6e6c8d90b90e681fe1a39c2054660567303c3a00832d101cd201964072480639062c2005140a6c800d108982002c4225089bb900ea20cd0403988332100de20cb844d0485ded02ac21756424a485d3909252113e4184e83068cc8c20c15418148301106019b002 16 6 8 9 2 6) (i - 432) t
        else
          (dagLookupFast 0xc409c04fbdcab799b216ae8eab0ea78ea390a00e9dc998d4954e91508b5886d281567d11798e77c7744e720970c56e4a6c48698b6806658a620e5e10579a4f61499745903f983b12345b318b2c1624dd1fd41a95188813d30be00617034b000d 0x49583d698241b8141b7d41b7541b59cd35841b53c4036d688320f82c777dc7779c7775c776d20e58c775317c52c774b20842cc3370a336c773101a1c4058d40682405744056c4055c4052f40527405204051c4050a41bb5d67b4406af406a34069f40697cb095d668240675c78744066dc6b6441b5dc785c40637ccf36406314062541b21c7820c3b1c41b0fc780e4060120c00440b5d16b448fa34409f44097c6b8e4488bd658a44087c78862024441737cce3641731d33284172541721d3320c1d1cc74164170fc740ed6458d344540637cc436406314092d41c294062541b21c3f1c4501741b0f406094940541b83d648240679406754066d41a6941b6540637cc336406314002d41c29c2c1c4501744383d3482490714436d4436541a614435d4001dcc21c40017400134000fc2b0a40005c798320982c6b71c6b6dc6b65d6361c785d2083620723c901d0a21cc6b17d6213d330f0190ac7405d6182d347c40975d34744096dd346447d5d40937cd236409314912541821c3e1c4180f41f83d61824907940e7540e6d40037cd13640031c3d1c42083d3482d5f7c41679416754907183d6d42065d1f4917b48d1f4140037d1f364003540031400294001dcd01c40017c2b0a44883d3482490714486d44865428614485d4001dcc21c40017400134000fc2b0a40005d608320582d5f7dd5171caf6dcaf652045820352c764b17a4ac76432023acce1d0a11cc76170180a41cb5d5eb4415af4159fd4d9e415974158bd5c8a41c87c7886d5d8241575d33744156dd336441c5dd335ccfd36c752fc3a1c41c0fc740e415010c700450b5d5bb442daf42d9fcae9642d8bd598a45087c7886d5a8242d75c7474c74644505dc745cccd3645021c742021683215822147d1f2711e76d07b6520b5d21258210521c54b1794a0594320a3b2063a20d36201230d21d0a01c03f172000f0170a1ff05401df40cb7c68b6401ad40aa140c9d40196d4c9440c824017c401744016c4015c40c5840a514063640324c99adc6e85c7182d587c49175d5674d466c40c5dd5758d555149137c7936401254922140cb4401964038a40c58400514063641024401b5c99b48349b40197c6a8e401591fb584174fc694d4114bcf536c6c2f4171dc6b1c40c83c718240e7940c75d1a6cc6d58d545148f37c783640183d588240d71c6a64c6b1ccf5a540c83d57824017d40279cf56cc6d58cf552cf54ac773640183d568240b71d506fc6a64cf536d522fc6b1cc6ca540a83d55828367d40279d5378d4b64d5458d5252d45421f436400a5491824826c490584814a4903a417dfc7bb6491b4402a248d964018648f824876c48f5c1f450c6ba5d338540683c79824057dc6b6c4065dc7858c6b52c6b4a48f3bc6b3ac7736d51231faa51fd831fc82c6a7dd4171c686d1e6641f9581f852d504b1f64a1c4421f7361f52f1f31d1f21c40ce7418db426d7401d4d4cd2426bf426b440cae40ca640c9e40c9640c86426824187b40658418564184e4013e40c3640c2040c1fc681e40c1c40c1540c0a40c04c83b4c82ae43ea7c7fa64269fc6e9e42697c6e964268f42687c8182d4f7b43d59c7958d15564275343d4fd154e4264b42f4340c3f43d3bcfc3642621c6e1f4261dc6e1c42617c6e15c350a42605c6e0440c01426b5c83b440eab426a7d1aa24268fcad8dc8082cb37b40e59c7858d14564275340e4fca34e4264b42f43ca9364261dc711c42617c7115c390a40cb5c82b4425a3c6a9a40c87c6685c6b36d133443b2dca22cc721c40c0b1e00a40c05c6803c1e00426b5c81b440caf40aabcf5a24268fcac8dc8082c6d7c42675c6d744266dc6d6c42665c7758d12564184fca14ec92364261dd481c42617c6d15c340a40cb5c7fb4421a3c6a9a40c87c6685c6d58cb651c6b36d11344462dcb52cc721c40c0b1df0a40c05c6803c1e00418b5d4fb4836af40aabc7caad4b9a41887cab85cb382cb27c8366d1c36c836651bb648365d1e958d104e41847c9e46d49451e344ca81c4180b1de0a41805c7003c3800418b4482a24188d40e821c2741ba6c4435c40a3640a1c42b1540a0a43dee40adc48dd443dbf40cb840eb41c19e1b996440861e97ac9d544184dc9d4c4183641220d4e1e4181c42c1540c0ec680c4180a42904406b5c79b4405afc6ba24058fcaa8d40687c7882c6b7c40575c6b744056dc6b6c405654405dc6b5cc7758caf3dc903641521d4d1f4051dc901c40517c6b154060fc780dc320a42d05c6aa540183d4c824037d402714016dd1a58c6a5248d4bc6a4a40143c6a42cf536d4b2f48d1dc6b1c48d1b401174010b1dc0a418b44059e4188d40e824257c41d744746c40a5c40a5840a511e45040a3d40a364392f403244052340a1c4110e40a0a42e0440a0040a8240a6340e5848c4a4023a402234021c4020a40a83d4a824757d4027940a7540a5dd495bcb35847553d315286d43d314248c3b40a371e43640a2940a21cb40ac4900418b5d15b4470af40aa34189f40a9bca0964188f41887c9585ca382ca27c47075d3074cb76c83465d30644745dca158c9e51c9e491e348418371e53641829c7b2741821c7a1fc9d1cc9b15c9a0ac3700426ee401d4426bf426b440cae40ca640c9e40c9640c86426824187b40558418564184e40c4a4013e40c3640c2040c1fc681e40c1540c0a40c0440cb44039a40c8d4053642534403244011c4010e4010d4010a4010440cb44039a40c8d40c58421514053642134403244011c4010e4010d4010a40104 16 6 8 10 2 6) (i - 480) t
    else
      if Nat.blt i 624 then
        if Nat.blt i 576 then
          (dagLookupFast 0x9ecf9d8599cf9456920990478f058e438a5087ca8313808a7a9877cb750b70536c11684f619b5fc75c4e5a87570e554753094f4f4d09469a444943443f503d873c84398c34552ed62d072b0826d12195192213d50dd80acc074e05870349000d 0x41683d798284069840654165dc945b4163723f368402d84029416210d80bcdb0a84005c2e004968241f6b41f3d41f3641f1c41f8323d8240e7140e6d40e6541f59d785840e4f40e4b40e43cb34140e1dcdd1c40e17c4d0a2468324382d777523e73d5369c7c65c7c5d2425924058d7753d5347c7c43c7c3b0803923c361c92918428c94210d70b0ae0ac7c0502200423aa237a849199419954198d41d1c41d0e41d0a41d044091dcc61c40917491134190fc4c0a419054916f4846340b234231c4230a4231c4230a45504423832388241e69423654235d423592375841e47d7645423434233bd75394230bcdc0a42305c4b0023a832398223678d5269cb265cb25d0d60b0ad0ac6c0502100254832528224e7d2487923b781f5691ea6507f5d24c58235521c8431834205d3b225360f82d0d50b0ac0a04205020004188d41f824166c40a5c22b504052340a1c4110e40a0a42e04420e740adcc9dda491d343dcf43dc740cc0224be41fb44209e4408e4208622a7a418554063d20c3c4183641228418204181c429164180e418032330241bb4406a64069e4068e406514064940542406364061c4060e40503496b44209e418862297a405454053d41836412204181c418164290ed1bb44099f1829e409972228e47d872287ad16552313d40937cd93640931d6f284912543d21c461c21a1643d0f23003420ee416d4420bf401b84208241678d74761b96b42c634015cc685a2275045c3344f1c4110e4160a42e0441fb5d1bb4d73aa48fa340e9f40e97c718e2267ad0d5541737cd83641731d6e28c451cd6d1640ab5c9db4416a7d39a54029b40a97d5c9540a8fd598dd3c8640a83c9d824167d4027140a6d40a65c9d63d3c5cd735883f4bd394a42043d703a40a1dcd71c40a17c440a40a6341f584164a4023a402234021c4020a420ad491a14189d4189541f8242074443644205c40a3640a2040a1c40a0e40a0322b02496824207440a5c40a3d40a3640a1c40a16d728240975181744096d2216447d5d40937cd936409314912541821c481c4180f22903420b44208d420581ba4942b4144f1c4160a41f83d72824907940e7540e6d40037cda3640031c471c22a83228822277d1f4711e96d07e65226581c74b1804a05c432203a0d41d0ab1c0411701f0a426b440c9e40c8e4244540c3640c2840c1c40c1640c0e40cb5224b4401afd3ca24019b40c9740c8fc668dc718240c6dc686c40c6540c5dc685cd3c2340c1dc721c40c1740c1340c0fc680ec1e0a40c05c680440101c6a002217a409554063d40936412284091c4291640c074180340945409364091c40a034438322182490714436d4436541a6121f604435dd1f234001d0aa1c40017400134000fc2d0a4000540282407644075c40258402414070a4070043082430634410a4410040ab44028e4118dd718c4028642e8521e8440a8240a6321f2e4020a40200440b5222b4d70a248f9b440974408f4488b21d8a44087c688622050d0d334171d0a91c41717417134170fc7b0ec1d0a4170505b04412b5d6fb4411af41297d4e964128f4118bcee8a41287c6886d6e824126dc7b6c412654125dc7b5c0951cc7b15c190a41205c7a044110142fb44299e4298e429364292840c074290342eb442aa542e8d42e824415c42e5842a4242a0a429b521ab442eaf4299707d8e42e8b2198a42987c6886d6d824296d17f6c4295d05b5c0a81c4290fc7a0e232b522fb422eaf22ca21f39b1e89707c8f2238622d821c66d17e6c05a6521c5c225500f7330d31d0a71c0401721b0e01e0a21804406afc79ad406a3c79a14069fc799d40697c799541b8fd678dd6a82c797c40675c79744066d44065c796441b5dc795cd6858d604540637ccf364063141c294062541b21c7820c3c1c4501741b0fd6c0e41805c9d04213822117cc797517d74c796dd166520964d675d20f5820545ccf370a636c7931d5e29c7925d672101d1cd5b17d670fd6b05c7901406b5c79b44059b405974058fc6b8d4068740659c79584054f4054bc6b4940543c6b414063bc7839c7736d5f234051dc901c405174150fc320a42d05d6982d616f41b59cd65841b534984b41b3f4953bc433649731495214960fd6a8321382c7879c7875c786dd666520e5820445cff370a536c7831d5d2901c1cd5a1740637cd536406314062541b21c421c41b0fc798321182c6b71c6b6dc6b65cfe1d0a41cc6b1701b0ad698241b7dd387c41b75d646c4955d41b59cd45841b5341b3f4953bc413649521 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0x8d488b8786d3838d810a7b57784c76877449724870876bd3698967c7668565c361d05f4a5d875b495a4456ce544a52c64f4e4b8f4361404c3c11398a3845348f2e592b8b284d2687238c210a1ad9188914cf130710c90b95084d068701940006 0x4919949c8d238504052341d1c4110e41d0a42e04412954298d237504242341d1c41d0a4840441db526eb44239341d8fc7b8d41d87c7a8541d8326d8242369d506741d6541d5dd865b2362e41d0bce50a41d05c5600273b5272b426fa226c9ad5093c968fc9687235500f92b0dd0b0b70ac650502b00421a140c954018e40c584215140636421244011c401114010e421a3264a14019bd569940c97c7f9540c8f0848dd3e5826251c79364463540125c6a2440c1dc721c40c1740c1340c0fc680ec210a40c0526a04267582615125c36d8335d8525d021d0b61cc7f17c7f13c7f0f02a0ac7f0542637ce436426314262542621c551c4260fd3e8326782cf571c6d6dc6d65cfb1d0b51cc6d170290a491994468d26050405234211c4110e4210a42e04412954298d25f50424234211c4210a42104421b5265b440b934218fc7b8d42187c7a85421832648240b69d5067421654215dcb55b25e2e4210bce00a42105c510040baa25fa849199446954468d4211c4210e4210a421044091dce31c40917491134460fc540a446054916f4216340b2340b1c40b0a40b1c40b0a40b0440b83260824226940b6540b5d40b5925f5842247d764540b4340b3bd843940b0bce20a40b05c5300262832618225e78d5269cb665cb65d0dc0b0b40ac6c050280040637ce136406314062541b21c521c41b0fc798325c82c6b71c6b6dc6b650db1d0b31cc6b170270a446b5d83b4c6a9ed118e2698326882263711f6691eb650835d2663625d2f25b1c25a1b0da0b0b20a0430502600416ae416aa4208d4205840a3e4203944f1c4830e4160a42b044167b41f584164a4021c4020a40204420ad492a14189d418954028a2578849682420744206440a3648f2c40a2840a1c40a16416ad402aa40aa9241a84189540a8e41f8241d7c4166c42b5c40a5840a3e40a1c40a1142b0e416afd79ad40aab242aa249a9240a840a9bd559941897d4f954188f0828dd7a8223a7c1cd6d1896c420654205d2585c22a584184f4183fc9e3e256394181dca81c41817418134180fc9e0ec4a0a4180525504d7b8240f75d3b7440f6d47d6540f37cdf3640f314922d41829c501c4181724d822397cc7e6d1886cc7e65d825d22858c7e4fd4f3f25339d011d0b11cc7e17d8113d4f0f0250ad4f05416aa4208d4205b420584483e4203944f1c8360e4160a42b0449b8249b63457234571c4570a45783d808249a69457654575dd7e5b457592505849a47457434573b4570bd7f0a45705d7d00416b5d79b4413a3d77a2836938368f41687c8f85416592515841357d7756d7c5524f5483647836431bb414163bc7039227368362d0d90bcdb0a83605c2e00d72824097941f61d7b5b40937cde36409314912549621c4f1c4960fd7a8324d82cb38123c80d5471cb36dcb36522658c7d4fd001d0b01cc7d170240a40a5b40e584134a413424022b4020a402004188d41f824166c40a5c40a4d40a3d40a2324b2240a1c40a0e40a0a40a04416ad418954188d41f824166c40a4d40a3d40a1c40a0a40a0440ab524ab4413a7d3aa54029340a8fc9e8d40a87c9e8540a83249824137d4026940a6540a5dc9e5bcb35883643d3a424163bd172b40a0bcb40a40a05c49004137340767402584023940e3641330413284070a40700416a54029940a9540a8d40a8240a6341f584164a4023a40223247224021c4020e4020a4020440a8240a63407604025f402234021c4020a40a8240a6341f58416524164a4023a4021c402124020a40a83229824167d4027140a6d40a650816323d581cc4b1874a4204340a3b2453a2442340a1d0af1c40a1740a1340a0f0230a40a0540ab4416a54167b4026f40a6b40a6341f584164a4163a4021c4020e4020a4020440a824167b4996441f584164a4021c4021140a83229824167dd797b4027140a6d40a65d78581ca4b1854a420434203b40a1dcb41c40a1740a1340a0fc4e0a40a0524104420824206341f394162344f1c4160a 16 6 8 10 2 6) (i - 576) t
      else
        if Nat.blt i 672 then
          (dagLookupFast 0xc3d5c14abe4cb6deb2d0ad56aacaa7cca3529cda98d0960b928e8e1285247e5b7ace76d06ea16acf64d8614e5b58590956c950d850424e484cc6489142983dd3365e330d2f8e2a9422611e8f1b4d18ca174612150e4f0a11074b05c604460011 0x425a3282a14019bd589940c97c829540c8f0898dc793643b3540125c6a2440c1dc721c40c1740c1340c0fc680ec210a40c0529f0421136c7e35d9525d051d0bf1cc8217c8213c820f0330ac820529e8329d82281711f8691ed650885d2101c0ff1b0e20b0be0a045050320040cafc82ad40aabd90a940ca3d57a14269fc819d42697cb995cb982d3e7c42675d3e744266d4265dd3e5cd68584185740c3fcf53e42637c9236426314262542621c6d20c5e1c4260fc6d0e298822677cc817519174c816dc815d20f58c7e57c823fd04370bd36c8131c8125c81210311cc810f40cb5c82b4416a34019b40c9740c8fc6d8d40c59d3e5841657d94554014f40c4bc6d4940c43c6d41c773643c3540c1dcc81c40c17c5d0ad6982409814266142459ceb58424534243f4243bc5f3642421cb98329882d8f81c6d79c8075c806d20e58d0e57d03370bc36c80310301c29b8329a822997d280791f7711ec6d0876529758266521d34b1904a05e4320d360fe350e11d0bb1c0441702f0a416df40ad8287d640acb418c7418bf418b44a09e4188d41f824257c41d744166c40a5c40a5840a512465040a3d40a3640a2440a23d932240a1c40a0e40a0a40a04418b44059e4188d4028a40a8940a5840a512455040a3d40a36403244052340a1c4110e40a0a42e044188d41f824167c4166c40a5c40a2340a1c40a1240a0e40a0a40a04405b44058d405824057c405744056c4055c405584055140a3d405364051c4050a42400429b44308e42a8a42e894298242e7c42e7442e6c42e5c4295840a5142e3d42d3640a2442e2342e1c42e1142e0e418b5230b4416af40aa3d889e40a9b418974188f0868d289822837c271741d26d18f6c420654185d2945cca15824a51243502933dc9d364183541825c6a24292234181d0ba1c41817418134180fc7b0e02e0a418052910440a01418ee416df40ad8412c7429bf416ad4589e2769c40a99418954188d41f824257c41d744166c4165c40a5840a512425040a3640a2445823d932240a1c40a0e40a0a40a04405b4426ad40aa6424824247c424744246c4245842451424364241c4240a4240442400418b4416ad40aa64129540a8e41f824257c41d744166c40a5840a512415040a3640a2340a1c40a11418b5230b4416afd92ad286a640a9b41897d6f954188f27d8dd91822827c270741d06d18d6c420654205dd90582495124050c9d36418354182528e234181dc9a1c41817418134180fc5c0a4180528d0440a01420b44059e4208d41f5b420584165123f504163d42036403244052344f1c4110e4160a42e04416b5d92b4d8796834938348f41687c8e854165928b58d3a528344783443c7b414163bc7a39d3d36d3a2f23e2ed391c8341b0e00bcea0a83405c2000496b4405a641f9541f8241f7b23d7a41f5f41f584013e4053d41f364122041f1c4290e41fb5289b4cb3a640e9b40e97d6e9540e8fd8c8d41f83d9182d3c7440e7140e6d40e65ca363d8f58cb35123c50d733640e3540e1dce91c40e17c5b0a4188d41f824166c40a5c40a2340a1c40a0e40a0a40a04416ad418954188d41f824166c40a2340a1c40a0a40a0440ab5287b4413a7d3aa54029340a8fc9e8d40a87c9e8540a83286824137d4026940a6540a5dc9e5bcb35883643d3a424163b40a0bcb40a40a05c49004230a4230043b8d41d3d2843c405234251c4110e4250a42e04412954298d424234251c4250a42504425b5283b440d934258fc7b8d42587c7a85425832828240d69425654255dca25b4250bce80a42505c5a0040ab5ca1b4416a7d3da54029b40a97d8e9540a8fd8b8d40a83d90824167d4027140a6d40a65cb863d8f588374bd3d4a4204340a1dcb41c40a17c590a412b44109a4128d412824117c411744116c4115c4125840a514393640a34403244111c4110e4110d4110a42e0441100412b5d6fb4411af40aa3cee9a41297411934128f41287c8d85d6e82c7b7cc7b744126dc7b6c41265c7b644125dd8e58c9e51d5c36d8d344182dc672ccbf1c4120b27f0a41205c7a03c190042fb4429ae429a64299e429964298e42f824187b42d5842936429284290d4290a429b44298242e7c42e7442e6c42e6442e5c4295840a51493364032442e1c42e0e42e03429b527db442eaf42997d8c82c7a7cc7a744296dc7a6cc7a644295dc7a5cd8b58c9e51d5936c8a1c4290fc7a0e4290127c00295b5290b4d8aa728aa52859ed4193c678f27e8dc678727b8528f8328c82d8a7d2756cd4169c6765c675d0855b288582815226f4a1cf4318c42c8e3b280362482f23b2e22c1cc671b0df0b0b90ac670502d0040ce7458dc276da40ccb426c7426bf426b440c9640c8640123c6a2240c1c40c0e40c0a40c04d89b442697d1c964268f42687c99234261dc931c42617426134260fc350a42605426b5d89b4d3caa40c9b426974268f4261dca91c42617c390a426ad424824246c424234241c4240a4a0b5d88b44a0a7d87a549f9349e8f49d8745883276824587d45869458654585dd3c5845843d3c424583b4580bce70a45805c5800279b5278b4c68af275a2c6893c668fc668727782c666518b64c665d0de0b0b80ac660502c0041ddc270da41dd426dd2491cb43ec743ebf23a7a4464d4013dc6a3c40c23c68224191c4190e4190a419042397ad0f4dd853dc6e234091dce61c409174911343e0fc570a43e054198d4052341d1c4110e41d0a42e04412954298d4242341d1c41d0a41d0441db5271b44239341d8fc7b8d41d87c7a8541d83270824236941d6541d5dcb75b41d0bce50a41d05c5600 16 6 8 10 2 6) (i - 624) t
        else
          (dagLookupFast 0xbfd4b95ab29baaa0a906a804a3929f129c8a959c8d22894f8397804d795c6f686919612060435c8f590e50a24d8c469c45c3434a3d193892321a30862c902b062908229a1f0e191811dd0a9d069002120008 0x40ce8c6ee6420db426d740cd3426cf426c7426824207b41b5840146420424013e40c3640c2c40c2840c2040c1c40c1640c0e2aaae416a340c9f4019b40c9740c8f0908dd3e582585142037c793646235412314292940125c6a244202140c1dc721c40c1740c1340c0fc680ec210a40c0506104401e7458d4418d328ed2401cb40cc740cbf40cb4401ae40ca64019e401964018640c8240c7b4187340c5840c4940c41406364a31f2c31e4011c401124010e4010a40104401b5c99b4403af40a9bd939a403934018f40187c6885d1a82c6a7c40175c6874c6a6c40165c6a644015dcf558c6851c9e49401374032d40129c682740121c681f20c1c4181b4010bcbd0a40105c64004248a4a3824a3744a36c4a31c4a30a416ad41f824166c4165c420e7492d343dcf43dc740abc2afba496b44209e4208e2567a4a3452c344418364a62c418282c2224181c4181640ce7418db426d740cd0c6ece426b440cae40ca640c9e40c9640c86426824187b406584013e4a63a40c0d2bf0c4019640c824017c401744016c4015c40c584a551406364a52440ce7418db426d740cd0426cfc6ece426c7426b440cae40ca640c9e40c8e40c86426824187b41b5840146418424183e40c3640c2f40c2b2bf2a40c1c40c1640c1140c0e4010040cb5c6eb4401af40aa340c9f40c97c689640c8fc668dc7182c687c41975c687440c6dc686c40c6540c5dc685cc6d58c9e5141837c7836412314292941825c67244122109f1cc6815c210ac680740c05c680440101401ad40aa140c9d4018e08f8c40c824017c401744016c4015c40c5840a5140636403244a42040ce7418db426d7426cf40cc808ec6426b440cae40ca640c9e40c8e40c86426824187b41b5840146418424183e40c3640c2840c232bc2240c20401ad40aa14018e40c824017c401744016c4015c40c5840a514063640a2442e20401afc99ad40aa328da140c9f40c97c6e9506f8ec718229f7c4197526a7440c6d1946c40c5d0615cc6d582555141837d6c364123141825c672442921c721c2ba1140c0fc680e2acaf2abad28fa328ca12799f2789d1fd9b1fc991f0971ef950918f08d8d2a28229e7c27375269741d56d1936c060652c75d2c65c29b58254512323721636102350ef31051292c5252c4242c1210e61d0c41c048172c0132be0f2bd0e0380a2bb052b904c8182d827b47d59d6758461574275342f4b40c4747d4340c3fc993e47d3b42637c9336426314262d426294262542621c6e20c351c42617c6e164260fc6e0ed97b4d95ae40ca7c6ea6d859e40c97d1e9640c8f40c87c8282c827bd4f7340c59224584014f40c4bc6e4940c43c6e412313643d35d9d1f40c1dcc91c40c1740c1340c0fc620a40c05c990440101c6a00d9e82d2f6c4205dd96b440f9fd3f9e40f9747d8f2537ad9d4540f37ced3640f314922d43d292b522c631c43d17c83b4c82ae491a7c7fa6c6e9ed1c9642687c8182d817b49159c795840c3f4923bd1c0dc83b4c82ae43ea7c7fa64269fd1c9e426974268f42687c6e86c8182d4f7b43d59d67584275342f4b40c4743d4343d3fd153e4273bc9336c6e2fd1c2bc351c42617c6e16c6e114260fc6e0e40c0bc680a40c01cf700d9782d9c7c4a275d9b74d1e6c40c5dd2358d9a514a237c7936401254a121c83b4c82ae43ea7c7fa64269fd1c9e4268fc6e8e42687c6e86c8182d4f7b43d59d67584275340c47c994643d4343d3fd153e42f3bc933642629c6e28d1c232b12242621c6e20412954242340a1c40aa32afa140c97c6e95c793640125c6a24c721c40c0fc680e2a18229d7c27275268741d46d1926c05f652b75d29a582525122f3721536101350ee31050292b6252b4210e51d0c31c047172b3132b20f0370a2b0052ae01416d340ccf401cb40cc740cbf40c852aa844487740c6b40c6340c584165140636403244011c4010e4010a40104c6e8541679d997740c754017140c6dc6e6b40c65c6e63c8258d795142037c793643c354123142929401254202140c1dcc91c40c1740c1340c0fc620a40c05c990440c8d40c5841651406364011c4010a40cbf40c852aa844167740c734016f40c6b40c6340c584165140636403244011c4010e4010a4010442695426824207b41b5840c3640c1c4018e40c5842b514063642b244011c401114010e416a340c9f4019b40c9740c8f08c8d2a85bd3e582515142037c793643c35412314292940125c6a244202140c1dc721c40c1740c1340c0fc680ec210a40c052a704440b44059e4408d4485844851250504483d4483640324405234481c4110e4480a42e04448b5d99b4d9896428934488f44887cba85448832a582d7c744286944865c7b634485dc7a5bd9436d7c2f24f2ed741c4481b4480bcec0a44805c61002acb52abb4d8a9bc6897c6a93c688fc688708b852a9592a658d8a4f2a44dc684bc6a47c68431b341c683b053392993624e2f22e1d2141cd0b1bc7b17c7a0f0e40b0c20ac68050360041fabd91a9426a7d89a540ca3c71a14269fc839d42697cad95cb982d7a7b41f59d6a5841f574275342f4b40c3fd1a3e4963b42637ca936426314262542621c7120c601c4260fc710e2988224d7bd1b5921358d1b57d0a53c8c4bd973fd963bd06370c136c8331c8325c83210351cc830f2a2832a18228879277751f9711ee6d08a652975824c5122d3721236100350ed3104f290e31d0c01c046170340a425a140c954018e40636425244011c401114010e 16 6 8 10 2 6) (i - 672) t)
def s26Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 384 then
    if Nat.blt i 192 then
      if Nat.blt i 64 then
        decodeNode 10 23 0x49607463e0e80101e81283a00407603e0e801e00bd14027a2004c3f009e881ab0e0027a2066932009e881830e0304960052500b8c860118fc02319804f4409d2581398942731004e632009e8810b0e0217a20469420852641098940249803e621009e880c30e01849903092c0600640c00a41831000433f0086280a804014199804f440312580618940c3100183140306280680480c19900431b009e8801b0e00349900692c00cc64019894033100063140080100080fc00 (i - 0)
      else
        if Nat.blt i 128 then
          decodeNode 10 23 0x4988c6c3c1f40303ea4b4634960c66201e8c9231c9407831f0c662018e4a038a4b0717a20e492c1c8c603880a86300c0de00918d87c3225346449f0c8c4c1a92623218f86431e0ce03e190038328034640040c603f00401830c944539280a6c3814d26229b0f05b0060b692d14d258299880539280ac314158694298020540250a60330064a22549404a7a209463e128c402549404b7a209604e12803600c9443a928074f440e987c1d30e03a49f0749310e987820a4b43a (i - 64)
        else
          decodeNode 10 23 0x7a217e93224de885e30e0bc4961272502e8c864998fc93319926f442cd258599894b331016663224de8856b0e0ad7a215e9422b5264569894934981509302a807c540068a8310926f4428587050a4c8a14961420322840525098809392813c34827808649bd109749612e62525d2604c98849731012e03224d2584a18809400f9263140064a23181288e01411e01923a4a031bd108c7a48c6f4418e4a044b0f86361c0c725021929a31c9408449f0c7250201e8840b13080 (i - 128)
    else
      if Nat.blt i 256 then
        decodeNode 10 23 0x61f1e4c383c92587ea528f24961f693e3c8c7c7918c4f23101e43143d8694790030f418a1e633e3c863e008070f09289d32503a5e887498f8e99281d4f443a869c748c6c010081cf25131a4a0633d2cc67a218cc3e319870633d54e04a798c94b31927e6324c4db4961b693e319e966b3124d86271acc3e3592626330f0d449698c92c318c9463253ccc62719e931330c9c6618a8cc31f18c626318090648138c631018e02a31862a00bd14937a2126c3f24de8860b0e093 (i - 192)
      else
        if Nat.blt i 320 then
          decodeNode 10 23 0x7a226a92c4d4c4a9aa4c13c310a6a9304e80529c988135018a6a6204d801a9a8c5105008266f45421e888424b10892825a0104b9e8896990d08008256f45499e889380412861c24e942498c4a8424c124310a10620420c4a8ba4c120310a2e6254612608e98851818ca3262446862a8c80311800422e03e42001284494114321a12f4444928488989509310212f44438c828530e10c4a021662542807c8480210800920a00841801e828cc8010182072513ca4a0793d10f2 (i - 256)
        else
          decodeNode 10 23 0x72fe621415e88bd24b17a4982f60295e8c4082c9416e9282ecf445d8c82b74941717a22e4c385c9280b898956e4982de6215b868682a4c56461e2d692d591262b2b0f168496aca03c594018b28c516419fa0a92c58863e828d316018da0b55c57929ea0c9415c6272b6931505258a09905564a02ae625558c9ca098a9419282a694d53de88a8b13150498a9e04a50407aa080394119e29600d504c86a1250948312a84335510c68a28c65441a128431e508018a08c5505 (i - 320)
  else
    if Nat.blt i 576 then
      if Nat.blt i 448 then
        decodeNode 10 23 0x31037e64a6624a0de8d3998498b68c3c6e925ada24c5b561e36e92d6d4018da8c51b41a533092c6c8654cc0031b018ab3155c6b929ecdc941ac62735693166d258cd99399b92834e94d68de88d2b131a4498b4604a66c01ccd80359b321b38942678c4ace0d099c006336314660010cc80499819980201e650038ca8039947a2a0af44415e88c8a4b10592831a01e639e88c6990d0531fa0a01e629e8ac23d11847a230a01e619870c2a50984312a0b2505fde88c0a4c17f (i - 384)
      else
        if Nat.blt i 512 then
          decodeNode 10 23 0x7bfe620005e8af93d11f261c3f6c497c9870f924c9f24963e46327c8c4af924c1f4310be46207c868600c945d89283b0f4476187cec30e1d849f3b0931761878f4a4b5d84963b064e761258f1a4b1e43183c632a76062aec30f9d949f3b2931764090ee9939d901f3b201976401cec8c51d819f80201c75a4a2cc49419861c33155c740038e8c941d04a7b3001c73a4a2e4c941ca00e396f4472989ce4a4c59861e38e92d661258cc193998498b7ec3c70925adfa4c5c0 (i - 448)
        else
          decodeNode 10 23 0x49647e93d8f1e891ea4b23c4a146af458d9e891b3d123761c46e9428d92651a98940100646725186006b18003630928430f4b861e890c253a18006456f4589801b14bd122661fc4cc388992610c494224025431250875e8910a4c21d31243c04887809d0e80fa1800d43125086409d0c803a18310802f457fde88ffb0fdff7a2426c387fde8908a4c9ff7a241cc38839258ff80220c01fbfe0337fde8903a4b207014c0e0327fde890130e202499404032808052ff806dff (i - 512)
    else
      if Nat.blt i 640 then
        decodeNode 10 23 0x18a4fe3499ee4a13e00227c024cf66430064a33ac942757a24eaf449d929d3a98fc01928cd92509b24a1383d12704a74d92509b5e8936993a6c31980200e9a9e8b2d3d125a7a24ce92c96a4a1323d1264321cb4f45979e892f3d125f61c4be942978c4b2d3d125c3104b431f968c640080fa550264ae03195401d2abd1635018ca6f448d587127b0e25049a49ec3f8d5e8926b0e235014497250925e8924a50e3501448ef458f00652200a6447a2478c398f001d20b0e23c (i - 576)
      else
        if Nat.blt i 704 then
          decodeNode 10 23 0x19457e01bae40355c80a2bc007d7201dae801d5cbd140101fd5c02bab80515a809eae00fd5c01bab805158803eae4a6d5e009ab9e8800c946a4928548048aa98735200f6a700754ec38a91e895298d6a461f802f45a85e8950b0e00100753ef45a75e894ea4c8017a2d2ef44a5d87f4bbd129861c52e92c0064a33d80fa9101ad22029a4401d48c9427b7a2cf6029a3401d46bd127b61c516c499ee4a144b0e27b92850cf44a192953d80d284928504f44a092653da4b27b (i - 640)
        else
          decodeNode 10 23 0x1fd7203eae40575c80aab919a584028b0804f5c807eb9 (i - 704)
def s26Tags := dagTraceTags s26Mask 256 (dagTagBases s26StockWords 0x803c3c1fc781e3383d9ae5b3ef65aebc1396d2f4cce7d39d05b1bebedd21e9187ff3e3ff3c7f9ef7f375df5e51dbd363fce92d2bb39afefefacfc5fdfbde96ff7e2fb3ffa4711aa7fa5cb21b5ddd83d8e204ab373f9ffe6a7f5b82ff0b29f7ec703f2bde64711327375af23a51710bc02384d9b046eefbe27dc3b0ec9801fd786d8edbb81f6c5de8f2f6b04779385cd2eb52cd3e2536e023881ff9472c3ed9cd8bddde55c382f75e8fcb6dabbff6fdbfb7bff3f5fd75379ddfb53e13f7e5ff7f 0xd1181d1fd2c142376cb5bf77d9edce7f8290dad28183f60c0b819dbe5d2ca91c41710435d058ca3773c16f67fbcfca6f94d1dc3a93baff9ecac505f4ddbe8aff94aaa384bf61408fac1c94920cac77b8670caf072d4706683f5a823f0329f784b5c72b0a673a8f301742d3b823330850135713bdfc7c79f2f586b0c898037d7b6dddd69cffd0fe1e5bb63c537d79dedff9b3f83ca136f6afdf9bf9476d2ed95d0b840040016a754c804824c97658f18df9bbf13dfc727fb37c352201e765dc7f 256) 11 s26Data
def s26States := dagTrace s26Mask s26StockWords 11 s26Data
def s26Active : Nat → Nat := fun i => unpack 0x1f8fc7e3f48afd7e3f110fc7e2f1f8bc7e3f1f8fd7ebf1f8fc5e3f1b8dc1e3f1f8147e041f8fc7e3f1f8fc1e0f1badd0e871f87c7e1f0f87c7e2f0f8445e3f1f844263f1f8fc7e3f5fe5f2e855badd6e3f1f8fc7e3f1f8fd7ebf1fa453ebf1f8fc7ebf5f8fd7ebf1f8fc7e1f0f87c7ebf5f8dc2e151a81c2e1f0f8fc3e370885c6e370b85c6e15038dc2e17098dc6e37018dc0a130b8dc26170a81c2a07038dc2e151a81c2e175fafd7ebf4f8fc3ebf088fc221f1f87c3ebf5f8fc0a07028507e3f5fafd7ebf4f8fc3e3f0f87d2e970f85c3ebf5f8fc1e070703c3e1f0b0383cbf5f87c7e3f1f8fc7eb71f8fc6e3f5f8fc7e3f1f8fd6e3f1f8dc7ebf1f8bc7e111b8fc7e371f8dc40221f8887e3f1f87c7e3f1f8a800231f8506402000080e370f8fc7e3f0b8583c121f87c7e3f0b8483410000000c1f1f87c7e2f1f8004200000dc7e3f000000000000fc7e2f108004e26178fc7e2f1f87c0c1f0f83c3e1f0f8003e1f0f8402e170a8002a070b87c1a1f0f87c3e170f0783e1f000002a00000002a17000603e17090682000000140c1f0f87c3e1f0f8004200100dc7e10000003e1f0000000000007c5e1f1383c0200238000000231189e3f0787c2e1d0f810181f178141e0f0307c1e1f04000021f0004000000001c2e1f0f87c0e000400000000000000060303c7e00008000027138000000000000c2f078fc3e0f1f8fc7e3f5b8fc7e3f1f8fc7e375f8e87e261f8fc7ebf5fafc7e1f5fafd7ebf1f8fc7e3f1fadc7e251fafc7e371f8fc4000138dc6e3f5f8fc7e23110dc7e3f1fafc5e3f5f8fc7e3f178fc5e2f53a9c7e3f1f8fc7ebf1f8fc7e371f8fc6e370889c6e371f8147ebf5f8fc7eb71f8bc7e3f1f8b47e2f1f8dc7a3f1f8bd7ebf1f8bc7e461108c7e46178fc6eb71f84c7e3f1f8dc06271b8fd64bf1f8885e1f0f8fc7e3f0984c4e3f118fc6e131f80c6e1f130fc44221f8fcfe7f3f9fcee7f3f9fcfe7f33998da7f1f9fd7ebf1f87d7ebf5fafd7e3f1f8fd6e3f1f8dc7ebf1f8fc7e3f3f8fc7e3f178fc5e2f53a9c7e3f1f8fc7ebf1f8fc7e371f8fc6e370989c6e371fafc7e3f5b8fc5e3f1f8fc4c2f1f83c3e170f8bc0c0f07afc5e2f538fc7e371f8bc5e0f 9 i
def s26Check := dagGuidedNode s26Mask s26Goal 712 s26Chart s26Cuts s26States s26Links s26Active s26Sample s26Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Roots : dagCheckRoots s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 712 s26States #[] (dagActualLinks s26Links) 0) s26StockWords 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block0 : treeBlock 0 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block16 : treeBlock 16 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block32 : treeBlock 32 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block48 : treeBlock 48 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block64 : treeBlock 64 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block80 : treeBlock 80 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block96 : treeBlock 96 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block112 : treeBlock 112 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block128 : treeBlock 128 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block144 : treeBlock 144 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block160 : treeBlock 160 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block176 : treeBlock 176 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block192 : treeBlock 192 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block208 : treeBlock 208 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block224 : treeBlock 224 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block240 : treeBlock 240 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block256 : treeBlock 256 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block272 : treeBlock 272 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block288 : treeBlock 288 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block304 : treeBlock 304 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block320 : treeBlock 320 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block336 : treeBlock 336 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block352 : treeBlock 352 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block368 : treeBlock 368 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block384 : treeBlock 384 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block400 : treeBlock 400 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block416 : treeBlock 416 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block432 : treeBlock 432 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block448 : treeBlock 448 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block464 : treeBlock 464 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block480 : treeBlock 480 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block496 : treeBlock 496 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block512 : treeBlock 512 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block528 : treeBlock 528 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block544 : treeBlock 544 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block560 : treeBlock 560 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block576 : treeBlock 576 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block592 : treeBlock 592 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block608 : treeBlock 608 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block624 : treeBlock 624 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block640 : treeBlock 640 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block656 : treeBlock 656 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block672 : treeBlock 672 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block688 : treeBlock 688 16 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block704 : treeBlock 704 8 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Blocks : treeBlock 0 712 s26Check = true := (@treeBlock_merge 0 352 360 s26Check (@treeBlock_merge 0 176 176 s26Check (@treeBlock_merge 0 80 96 s26Check (@treeBlock_merge 0 32 48 s26Check (@treeBlock_merge 0 16 16 s26Check s26Block0 s26Block16) (@treeBlock_merge 32 16 32 s26Check s26Block32 (@treeBlock_merge 48 16 16 s26Check s26Block48 s26Block64))) (@treeBlock_merge 80 48 48 s26Check (@treeBlock_merge 80 16 32 s26Check s26Block80 (@treeBlock_merge 96 16 16 s26Check s26Block96 s26Block112)) (@treeBlock_merge 128 16 32 s26Check s26Block128 (@treeBlock_merge 144 16 16 s26Check s26Block144 s26Block160)))) (@treeBlock_merge 176 80 96 s26Check (@treeBlock_merge 176 32 48 s26Check (@treeBlock_merge 176 16 16 s26Check s26Block176 s26Block192) (@treeBlock_merge 208 16 32 s26Check s26Block208 (@treeBlock_merge 224 16 16 s26Check s26Block224 s26Block240))) (@treeBlock_merge 256 48 48 s26Check (@treeBlock_merge 256 16 32 s26Check s26Block256 (@treeBlock_merge 272 16 16 s26Check s26Block272 s26Block288)) (@treeBlock_merge 304 16 32 s26Check s26Block304 (@treeBlock_merge 320 16 16 s26Check s26Block320 s26Block336))))) (@treeBlock_merge 352 176 184 s26Check (@treeBlock_merge 352 80 96 s26Check (@treeBlock_merge 352 32 48 s26Check (@treeBlock_merge 352 16 16 s26Check s26Block352 s26Block368) (@treeBlock_merge 384 16 32 s26Check s26Block384 (@treeBlock_merge 400 16 16 s26Check s26Block400 s26Block416))) (@treeBlock_merge 432 48 48 s26Check (@treeBlock_merge 432 16 32 s26Check s26Block432 (@treeBlock_merge 448 16 16 s26Check s26Block448 s26Block464)) (@treeBlock_merge 480 16 32 s26Check s26Block480 (@treeBlock_merge 496 16 16 s26Check s26Block496 s26Block512)))) (@treeBlock_merge 528 96 88 s26Check (@treeBlock_merge 528 48 48 s26Check (@treeBlock_merge 528 16 32 s26Check s26Block528 (@treeBlock_merge 544 16 16 s26Check s26Block544 s26Block560)) (@treeBlock_merge 576 16 32 s26Check s26Block576 (@treeBlock_merge 592 16 16 s26Check s26Block592 s26Block608))) (@treeBlock_merge 624 48 40 s26Check (@treeBlock_merge 624 16 32 s26Check s26Block624 (@treeBlock_merge 640 16 16 s26Check s26Block640 s26Block656)) (@treeBlock_merge 672 16 24 s26Check s26Block672 (@treeBlock_merge 688 16 8 s26Check s26Block688 s26Block704))))))
theorem s26Known : Known s26Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s7Stock) s14Stock) s11Stock) s19Stock) s24Stock) s18Stock) s15Stock) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 12 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447695557770215424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xf222aaaafe0e0000
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s26Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [10, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_127490__k12_aux

open PEqualNP.Outside.V_meta_127490__k12_aux in
theorem PEqualNP.Outside.V_meta_127490__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447695557770215424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447695557770215424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
