import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127422__k12_aux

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
def sGoal : Nat := 0xfff1ffb11d11fdb1

def s0Mask : Nat := 0xf000f0
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 4]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [3590, 264198, 526869]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0xe16038540a060201828160a0540e06028540e17, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x15541870187554 0x5c71945c5184 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cad6a874007 4 3 5 1 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x630bc7 0x66eea8b 9) 4 s0Data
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

def s1Mask : Nat := 0xff000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [12313, 275993, 537630]
def s1Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x4000000, 21), (0x9000000, 20), (0x2000000, 19), (0x40000000, 9), (0x90000000, 8), (0x20000000, 7)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 :=
  dagShiftLower (width := 64) s1Move s0Stock (by decide +kernel)

def s2Mask : Nat := 0x50505050
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 4]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [2054, 269318, 531486]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x38160a0581c1602018381e070181c1e, 7)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 7 (dagTagBases s2StockWords 0x192b93 0x1d42ff 7) 3 s2Data
def s2States := dagTrace s2Mask s2StockWords 3 s2Data
def s2Active : Nat → Nat := fun i => unpack 0x0 1 i
def s2Check := dagGuidedNode s2Mask s2Goal 1 s2Chart s2Cuts s2States s2Links s2Active s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States #[] (dagActualLinks s2Links) 0) s2StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s3Mask : Nat := 0x33003300
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 2, 4]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 4, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [4105, 268809, 530973]
def s3Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x10001000, 0), (0x20002000, 1)], [(0x1000100, 4), (0x2000200, 3)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 :=
  dagShiftLower (width := 64) s3Move s2Stock (by decide +kernel)

def s4Mask : Nat := 0x88888888
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 4]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [3587, 267779, 527895]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x36170d84c0e030785c361f0385c1e1f, 7)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0x19369b 0x1bc2cf 7) 3 s4Data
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

def s5Mask : Nat := 0xaa00aa00
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 2, 4]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 4, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [5641, 268809, 530973]
def s5Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x88008800, 0)], [(0x22002200, 6)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 :=
  dagShiftLower (width := 64) s5Move s4Stock (by decide +kernel)

def s6Mask : Nat := 0xff00ff00
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 4]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 7, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [4105, 267785, 530953, 793117]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s3Fact, s5Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x361e0d874341f0c0241e1e0787416190d064161f0687416090e078341e0707810090e074361f068241e1f0d8643019, 21)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x24d79a179c65b279c65b279a24d 0x7cb2587cb24874d24b7ca24879c74d 0x92080 2 3 (fun i t =>
  (dagLookupFast 0x931801 0x771da72bef5745cb6d4fe2b48c000f 8 4 6 2 2 4) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4101e (i - 0)
def s6Tags := dagTraceTags s6Mask 21 (dagTagBases s6StockWords 0xf1199862ab3beb2d9dc1e 0xefddbf66ed2a2728efc7f 21) 6 s6Data
def s6States := dagTrace s6Mask s6StockWords 6 s6Data
def s6Active : Nat → Nat := fun i => unpack 0xf 3 i
def s6Check := dagGuidedNode s6Mask s6Goal 2 s6Chart s6Cuts s6States s6Links s6Active s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 2 s6States #[] (dagActualLinks s6Links) 0) s6StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 2 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Blocks : treeBlock 0 2 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s3Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s7Mask : Nat := 0xff00ff
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 4]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [1, 262146, 526849, 789013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s8Mask : Nat := 0xf0f0f0f0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 4]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [3590, 264198, 531462, 789013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s9Mask : Nat := 0xffffffff
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 3, 4]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 9, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [1, 262146, 526849, 791554, 1051157]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0xe06438160e054361d0d06434160c0241c16068641a150586416130d87836170d844341f080441e1d0387c3413078781e170707c1a1f0500c0a03028540a090280434120a054161f0281820120c06428160385c341e0e0781a1d06824361f0d86410090e0741c1e0701816090580c36130787c0e03038180806, 54)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1640187348424b118744024401870440187248424b024d79a318424b064018702401871240187479a24d1440187024b184204018701874400187240018704011870400040187118424b1040187379a24d218424b 0x7cb0507c50500c71947db4587c50587c718c7450487c504875c79a74505064b0c779a49078a09048004578a08878e1877db4507450407c504078a080 0x9ae528a60d7bdcd6b5815a54b4a5053a0c529c8518824108230882008400 5 5 (fun i t =>
  (dagLookupFast 0xcb0be6a2e88d65246f270032001 0x3a49ead913160a54a1ee8149dde7161b585d113523d80bd8291096015bc968e5b27687da1c6a2b9c1ec7d59d0c7199b665d193563d58bdc2a909a415001d6014d9eb6114f452d047530f92f527769c626d897602f50a5b67a585d4f9d15d3d74b42fd6bbe4d9731988569de271613e04560f580748053677d8452f749551d4c344fd4bbda71517523d50bd02908942152d9d96134bd7253474d0d1bf4aef4a7d471317403d28bd02908942173d90f6334b0b27347cd0f23fc6ec1a70873317c43f28b042b089c217001020001f 12 5 7 5 2 5) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0xc382c4198c4b1013252628402080f8 (i - 0)
def s9Tags := dagTraceTags s9Mask 54 (dagTagBases s9StockWords 0x3f83e4019d9a10ffff5f8527ffe38701bdea6e38f1d3f7e850c67f843f9b5e62787e 0x3f7fffc9dfdb189aa96b1127fd21d535bc8e7d38b451d3fc5de46feebdfdfeca7e7c 54) 8 s9Data
def s9States := dagTrace s9Mask s9StockWords 8 s9Data
def s9Active : Nat → Nat := fun i => unpack 0xb6dd6d 3 i
def s9Check := dagGuidedNode s9Mask s9Goal 8 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 8 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 8 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 8 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s7Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0x4040404040404040
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 4, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [7174, 269342, 551958]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x6c261b0786c16170781c061f0781c16170981c1e, 9)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s10Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s10Tags := dagTraceTags s10Mask 9 (dagTagBases s10StockWords 0x7ab903f 0x409daa9 9) 3 s10Data
def s10States := dagTrace s10Mask s10StockWords 3 s10Data
def s10Active : Nat → Nat := fun i => unpack 0x0 1 i
def s10Check := dagGuidedNode s10Mask s10Goal 1 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 1 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 1 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 1 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0xc000c000c000c0
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 4, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [3590, 265751, 551958]
def s11Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x40004000400040, 0), (0x80008000800080, 7)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 :=
  dagShiftLower (width := 64) s11Move s10Stock (by decide +kernel)

def s12Mask : Nat := 0xf000f000f000f0
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 4, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 7, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [3590, 264198, 526869, 813589]
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s11Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : Nat × Nat := (0x6e151b05c6a171a0544e17128984a15038580e15038180a171b0586e171b09848260385c6a150a0584e260a0540a15, 21)
def s12Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x255418711875541554187055418725c79b635c79b60187554 0x9b65945c71845c5184594545 0x7140 3 2 (fun i t =>
  (dagLookupFast 0xb31a01 0x771aa5219dd717794e4f0ab2749521c000f 8 4 5 3 2 4) (i - 0) t)
def s12Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 11 0x31481e (i - 0)
def s12Tags := dagTraceTags s12Mask 21 (dagTagBases s12StockWords 0xfe1ea780e6b277495fd35 0x40627ddcedb5fd9f5533 21) 6 s12Data
def s12States := dagTrace s12Mask s12StockWords 6 s12Data
def s12Active : Nat → Nat := fun i => unpack 0x7 2 i
def s12Check := dagGuidedNode s12Mask s12Goal 2 s12Chart s12Cuts s12States s12Links s12Active s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 2 s12States #[] (dagActualLinks s12Links) 0) s12StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 2 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 2 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s13Mask : Nat := 0xffff0000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 6, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [8209, 270354, 537630, 799762]
def s13Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x4000000, 21), (0x9000000, 20), (0x2000000, 19), (0x40000, 17), (0x90000, 16), (0x20000, 15), (0x40000000, 9), (0x90000000, 8), (0x20000000, 7), (0x400000, 5), (0x900000, 4), (0x200000, 3)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 6 :=
  dagShiftLower (width := 64) s13Move s7Stock (by decide +kernel)

def s14Mask : Nat := 0x5050505050505050
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 3, 4, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 6, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [2054, 269318, 531486, 814102]
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s10Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : Nat × Nat := (0x1e0786c1e170783816070581c061b0986c161f07828161709848260e0781c1e, 14)
def s14Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x9b678e278e9b6 0x78e184 0x0 1 1 (fun i t =>
  (dagLookupFast 0x39 0x7c9a4a0f 3 2 5 1 2 2) (i - 0) t)
def s14Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s14Tags := dagTraceTags s14Mask 14 (dagTagBases s14StockWords 0xe3b34f2bcadbe9 0x233e73e08ffff 14) 5 s14Data
def s14States := dagTrace s14Mask s14StockWords 5 s14Data
def s14Active : Nat → Nat := fun i => unpack 0x3 2 i
def s14Check := dagGuidedNode s14Mask s14Goal 1 s14Chart s14Cuts s14States s14Links s14Active s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 1 s14States #[] (dagActualLinks s14Links) 0) s14StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 1 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Blocks : treeBlock 0 1 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s15Mask : Nat := 0x5555000055550000
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 5]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [8210, 275486, 537618, 814102]
def s15Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x5050000050500000, 0)], [(0x505000005050000, 12)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 :=
  dagShiftLower (width := 64) s15Move s14Stock (by decide +kernel)

def s16Mask : Nat := 0xff000000ff000000
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 5]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 6, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [12313, 275993, 537630, 815641]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 6 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel

def s17Mask : Nat := 0xf0f
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 3]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 4, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [1, 262146, 529410]
def s17Cuts : List (Nat × List Nat × Nat × Nat) := []
def s17Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s17Sample : Nat × Nat := (0x502414030582414020000800010580c1009, 8)
def s17Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s17Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s17Tags := dagTraceTags s17Mask 8 (dagTagBases s17StockWords 0xf3f222 0xa15ae7 8) 3 s17Data
def s17States := dagTrace s17Mask s17StockWords 3 s17Data
def s17Active : Nat → Nat := fun i => unpack 0x0 1 i
def s17Check := dagGuidedNode s17Mask s17Goal 1 s17Chart s17Cuts s17States s17Links s17Active s17Sample s17Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Roots : dagCheckRoots s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 1 s17States #[] (dagActualLinks s17Links) 0) s17StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Block0 : treeBlock 0 1 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Blocks : treeBlock 0 1 s17Check = true := s17Block0
theorem s17Known : Known s17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s18Mask : Nat := 0xff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 4, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [1, 262146, 526849]
def s18Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x9, 0), (0x2, 1), (0x40, 3), (0x90, 4), (0x20, 5)], [(0x4, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 4 :=
  dagShiftLower (width := 64) s18Move s17Stock (by decide +kernel)

def s19Mask : Nat := 0xffff
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 3]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 6, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [1, 262146, 526849, 791554]
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact, s17Fact]
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s19Sample : Nat × Nat := (0x500c0a09028180a03070181a09058241603038180e03040240806, 12)
def s19Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x10401870187040 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x31 0xe900f 3 2 4 1 2 2) (i - 0) t)
def s19Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s19Tags := dagTraceTags s19Mask 12 (dagTagBases s19StockWords 0x8f27cd8bc77c 0x462289b9dd76 12) 5 s19Data
def s19States := dagTrace s19Mask s19StockWords 5 s19Data
def s19Active : Nat → Nat := fun i => unpack 0x3 2 i
def s19Check := dagGuidedNode s19Mask s19Goal 1 s19Chart s19Cuts s19States s19Links s19Active s19Sample s19Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 1 s19States #[] (dagActualLinks s19Links) 0) s19StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 1 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Blocks : treeBlock 0 1 s19Check = true := s19Block0
theorem s19Known : Known s19Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s18Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s20Mask : Nat := 0xffffffffffffffff
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3, 4, 5]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 12, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [1, 262146, 526849, 791554, 1051157, 1331721]
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s6Fact, s12Fact, s7Fact, s8Fact, s13Fact, s15Fact, s16Fact, s19Fact, s14Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 27, 54, 0, 5, 11, 13, 14, 16, 20, 26, 28, 9, 30, 38, 6, 21, 25, 29, 31, 33, 49, 50, 1], rfl⟩
def s20Sample : Nat × Nat := (0xc800161c87c72111b8c46a1f1a8446831170885c16170185a15148044e320d054201d0806420160605414060288c00311f05c72211c0c8541e148744a060e0241e09060187a191b80c5a1f140884e210388800261b8785622128c43432080c816130384c7c161b8c86815100c8381f05804141f020586e161b8541a171e854561f0407408151c8c860211009836111c824560307074101e03878761d1b0486816148884a221285414220285c0009180887c1d1d8c87623150c81c1705874301d0a0785e170406468320a07470310500c301e0d0741e15068785231050584e030000468260585c6c170d05c00211385c48220d8240e0210008161e160986012028740a0308044181e1e8785e1e0d04c1c261b0cc3615038547e171a85c56210000850211b88c3633028846e131b08818090d07c14021e0744e331c0641e161c87438191e0787631068640a01138187e1e1f87454260e05820311707816190281852191b0186a1d0387c5009060746a3302098741e1b0782012158cc1c1f038985a1d1a88416230d0481a1f0c02434160e0540e230705848061488c0e1613888140905078542306854761f0d8784a231f07c72330587c5e1f1b87c4a210d85c7a1f1d0cc542207874361d028243419070180806180c440220a0546c32128986c161a85416031d0c860320785c6a310285440210d84c0e031b8cc0e061b0981e1e1488428161c8640e171b85c72310e078341e1e87456231f0783019070781a0917098381d1388c16091482476330d87c1a1d0d8647e1f120984e26040241e1f, 256)
def s20Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x679a24d57db8751240185479a865379b865459a24d259424b159424b19b67c7259464b159464b19b67cf224d79a518424b18757db32401870640187109064b359465b3184547209074f218465a118465a179c65b118524b218424a108824a118424a008a248018424a249475b379b24d188024b148024b149065b008024b024d7db21872402240187024a184124a184379a64d124b08437db875324b184404018734401871047180159465b048424b379a9b618a065b248024b1c609a737db0c718609a7388024b124b984288024b27cf194024b490245018760401871044587204458700445871040587105078f205078f504018747cf8b637cf8b62248187024a1872554187379acb6479acb6579a8b6379c65b08b679a448424b1c8424b37cf054408424b224b484224b080065b79c125879b259465b225879b145479b165879b245479b279a865379a865479a64d1484245248424537db8b604842451245484024548427db8b6118544030401853440185144018524401850045184279a24f379a24f398424b118784010501870cb679b154c187155418738601874440187424a1850c757db08757db00c779a024d7da186018728a065b0050187124818747dbc75308824b0440187108024b108824b208824b04501870248187344418711874441045184204418511850441444185044418510441850044187108424b02401870444187024418728401870c441870844185184418738441870187844318524a279b24d054c18707441873545440278824b0554187004018708601870c501872c8424b08401870c401851c401873c4018707541871240187298424b024b984098424b098424a198424a15441870544187018754417501870750187018775005501870758187618524a20401850040185044018500441851040185179a0c747db8752544187244018714401873040187024b0883044187218704424441871444187024b084204418710441871450187018724a024d59a018775a279a187259a24d175a187018424b524a185175a0c748401874c40187179a24d27cf25415484c700547cf155464d37cd87627cf05405484c707440450544045154404525454440045544479b8b608b679b279b876279b8b6055464d379b8b6024d5da15da24d35da24d25da24d379bcb627cf9b6479bcb627dbc7537dbc75379a0c777cf9b6218464b27db24d479a0c7224a1850c609a708609a7024a185118464b2184547249065b018524a118524a408024b0c40187184018738401870187840218524a024b080224b184124b080279a0c7379a8b6348424b479a8b601854400185040118504057cf9b6279c65b308424b41870400187444018504401870441187044124a1851040187204018737da24d418424b579a24d359a24d47cf9b60187c4009b67cf124d79a11872400187240198424b118424b308024b124b184124b484318744021874403187040218704001874401187440148424b0487554248424b1487554024b48401875540187040208424b1187554218424b37db24d37cf9b6024d79a67cf9b6279a24d118704047db24d208024b318424b479a24d024b184379a24d 0x8c71b60cb2697cb2794cb2797c70607c70400c71840c71a44c71b60c71be8c718e66987564b0457c70907da4547c70849945459845458e90507da4707ca2695945457c70458c5050cc5040269870545069869258845554cf75c70400ba84008a75459ac4504054507bc4009a75c7ae7cb0c77545b675c78e2400b64400ae84009a6400b674504b75c79b75479a745047ce71a4ce55548c5554ccb24dcf555c8c7184cc708454504ecd00458cb24874504a5450405c5079669874ccb25ccf659cc608b67dc79a5c504b7cd24b65878e7c525824555c65b5cfcc5044cc52587c52487c51a48c5194cc5194669860c4008ac7554778b050ccb2485c5068cc71a4cc71b45c50787c71b47cb0505c5050cc71ac7c5078cc719c74505878a098cc718c7c50687db478cc71947c506c7db45c7c505c74504c78a08c7db4745c506c8cb25c7c50745c505c7cb0546698658e79b6cf55475c50447cb2587c71947db4547cb24c7cb2489b6cb07cb269cf55457db45874c79a74507054505874506874506454504c7450547450485c504ccf55547c50647c504c745044cca258cf65947c50587c505478a0507da45078a0407c71847db4708cb258ccb2587c50705c50587c71a48c7194cc718e75c79a54504a745050c75554cc71859850609850509850489850447c71855c504a7c50487c50447cb24a7450605450485c50405c50699b649a78e1a4cb618e74d26b54504bca0045c900455c70db74d25b74524b9850cb78a0a878a0a479a49478a09478a0847ca090cc71847c70a05c708a7c70807c50607db4505c50487c505078e18474504098504079a4b09b64901800799b609b5800791845759b659c48006508007548006d88004d480075c8006588004579a4987ca0807ca0a07ce1879b65941875f754506b9870db78e1a754505b64b0e724b0c7cb618f64b0c778a08878a0b0cb659478a08778a08578a0a079a4909870cb78a090c8004578e1875c70cb74d24b78a0807c5040 0x30530d8000185302cf015981ecb8569a2b4c95f7a13ba345c3500a24f0b27856ba442e42f6c69790d651a18432e8800108d8845b434e281650c522c61534c31a603f311dec1675a980055d42be9427446b9e37cc849c164e21b9634d8865a14a50b1e4569b397621bb275356c9a9d669c48a77614c302c3601ac8acd50bc82ce316174d6ec565e8435423e031b418ca15770632c2402653086360fae218d50d741f9d424e211ac3fc41f6d0fb5a69dc3e6c74e13a3c01b801e3a06df0fb08ad20585730de16004b77509b80629036dcb18c56012b00159747cc49ec02b4715aea14610ab62bbe15ed29b6459503cd81618810c0085e04350218ca0ba4e01252b0580b175d09ac84d54239a1a0909a8845543360adb93a040f2c29bc8b12458acc66c16180af4c5658a6b515ac0fb4a37a284d015e78b33a34e886745066a1b2a359b1a128d07a1b290d9885cb42e52132458b02cc88d87c6b1e378d1bc58d09219563422844215e20ada423862b4a15ac0af0856ac86c18c960fd2456aa2b32004c0317c0630132e8b971d0b4068ed95d4e2db652a1e129c2e1060270093664c24701b5881b138e29b8701b507dac190403bf065f00ef406d813bc01a60f1a400ba0c31102e0316c07389c6c01dd80d6407740c710edc8752936041d2c861642d8418003c47422fa116d08b48459422e0ae385684840f425c40cb206bb085c8417425b210ad082e83ae00cba0c0103b715a40acba02b4032c80302112908b084b615db006d458b08660019702c01fe58fe2c6a300a57c52da034c063380d303eba03b47c2ea8ecdf164f8b17c360e975eece135d09ae04cb8685c3b2e1d2b0e56c52ce296b7abe3d5b5ead27e4c01b48cdd038261cb00e173d0c47d5e3eae1f17075547c00dbad0ea5076b03ad235001f3e0e9ac0698ed300617831b018d2013506558e958225ce6a6018c032a806b01d5600d4875acf950b85d1d2e0e8b826ca3a2e0aaeb9e9dce5ce86773b2b9cb9ca5ce2310653030b8069833604723a397d1c30de2e6fd2a3a911cbade5c6f51b78b9bb448ea14707a3a81b8bc3a671d4f8543c22621f2f0f959e8003b3c030001800d0003c58080006302cd1d66baa05b59a52cc25b0b487984431808014e00ac351317098b94e5c3935679ab3638586e2f2e0397296745138093153361f0b9946a7b35164d0b26c58e82c0d07ae0a23812ba282e60cd0ae6457282b5f15ad0ae610ab8848e42329d25c58fa2c2e532b0b0b8585c0c2e0fc78b2558d2c2c72161d83e5459282c66632e0b24c58cc846615c903dd850cc269104c80a13584cc288f15bb0b1354cdc2c4d62268b134041cc35d3fae1fc60fe5cb52e5d2b1fcb9800c315c42c7214c458602c2f16308b0b98c008d00530031620f90e7c855ab5a2dc4f8742f853e421f19516de7c65411c0be34f9187c6d3e45ad5dcf8d48b8a3e3520a245ef8006b03a6309940e98c16a03b295d3113107d833fc39f618fb0a7f843fb2ad59426cac0835ac11f604fab27d773fc02f9ad72f8b96d5cb2aea0172f87c7f3e262e1a4f8987c4c5ba603930006e0e7e5b3e87dd92cf8b57b5a3d0018400624379219990ddc860443042097259b12e049778013b8240058ec006600351bd34de9a072b4797008c5145c8c4c459814cc4a65c530044baa1dd056e62b0f15ab2155856e42b713eb81f5bcfe1e7d420107824b0f6ac026e01001d5b40098766c04b5801a80098756903a61d0b05862074c039880000e8006f0039801c98c005c004d00261bd70c4ce615d3133188b8d2ca5f2e301717d58ba5c5d642eb196984b85c5a4d2d2616cb0b2c6242f1aa6161846a62082e2ba68d4004c98352c1a80155886a0035002a3082000a6000b6014238a17c50002700282e899704c30245b11ad08d6446b00257012b029541262405220289015080a646522328919408c9e402c2598939389c622d2e16a68b5305a964e300017800b89a004b00251a824009258072b238007d280492022b2324008001058020001150a51c528c290d019f80c60068a290c14a20a50c3a841d3e00878740800820c3a061b87c1418800c060f96830600c100c0d1d1f8e81826183a3e089e804246c7836061c020d8dc66021f0d031b0c8ec0c38063a171c8b81c5c703105171b8c0105c0809060107008dc0e060203061b0306c0e5e2b3515960acc40660032f0196004ac54680233011901cc40460022f0117028b4125800000380010ac00021e01060080c04045418080786868a4305019270d13068344a2a16250d0a86890340c16230d0285860304419050d1086480323e1a1e0b060687430382204110701c38420c0f1b0c0d060640c1c0f0d0b0c058240c100607030305c140c140f140c0203c5c322c19150c8a0684c342419110c880643c34041804030383018180e18010b0286038001218080c02060242c08160d09830543026161109060083c281c120308018380c1002120208010380818140a0904000081c040c020403018100404000000 9 8 (fun i t =>
  if Nat.blt i 432 then
    if Nat.blt i 192 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xb404b04fad4ca98fa6cba507a0539d8b93e7900f8e868c888a4982607e507d4478937706740c6c9e690e5b385596538852c34d17485346c642523dd2352333c531c82e0f2d822c452a092904268a248821cb1f4a1bce13e0128509a400650001 0xc3782417694160bc180ac2fb4406b34069bc2e8a41883c4982c317402f72406714066d02e5ec312f4181dc1a1cc121241983c488241879418754196d41869c4467c465841937c2836423314182dc488241881418794186941861c4558418574183f41937c2736423314182d4182541909c4708c4682418814187941959c455841857418534194b41937c263642331c4482c437b41671c42584164b41a1dc251c02c82c3181c3179c3171c3161c415902b58c3157c314fc314bc1e43c313f0293d02a36c3135c1a1d0111cc0817c311342259c405842147421434073f4223b4220bc3f0a4000940005c3e03406b5c23b440fab40fa7c12a540f9fc3d9e0279c40f9b40f97c12954078b40087c018540659c345840f5340f4f40f4bc324940f4740f434073f4063bc333640f3140f29406214061dc311c40f1b40f174101340b0f4060bc230a4000940005c0603c35b440f9b40f93c126bc3c49c3c41c333640f3140f294061dc311c40f1b40f174060bc230a4205f41f3d406364061c41f1140f0a4066f40c674185841836406204181c40c0402402c3a82406794066141837c2036406254182141801c3900c35b4c12b240fab40fa340f9bc1292c3482c3273c3c6fc215f40659c335840f5740f5340f4f40f4b40f474063b40637c313640f3540f3140f2dc1228403214061dc231c4020f0230ac3b0802206c0503c3482c127c40f6dc326b40f654065dc1249c0139c3827c311c40f1740b0f4060bc230a4000940005c3a824066141801c3900c35b440fb340f9bc12924008b40683c348240f7140f6d400614065dc384dc1d3d4061dc231c402134020fc010d01f06c378241769c36364172d4160bc180ac35b440fb340f9340683c3482c127401d7240f6940f65c30154060bc230ac35b440fb340fab40f9b40f93c129240683c348240f8140f75c327340f7140f6d40f6940f65c12644065dc335840f4f40f47c3136c3033c11234061dc231c4080f4060bc230a41e05c0403419b4418a2406924198241878418744195841856418524184241a3a4022f4182340216c2fb4406b3406ab406a34069bc239a400934068bc2e8a4188301a82406814067d4067940675c187340671c23704066dc236c4006941865406614185dc055c41859c205840657406534064fc234e4064bc234a40047418434063f4183b41837c1a3640635c233440631c233040d2d405294062541821c05204021bc071940217c07154020b4020940205c070441983c2d824187d4187941875c2a7341d714196d4186941965c2c58418534194b4194341937c283641d3541d314182d419294021b40217419b44068a4187b418734196341958419364180841b8241b5841b36c2d824188141879418694186141959c2b5841857418534194b41847419434183f41937c273641d314182d419294182501620402174180b41909c2c824188141d714186941959c2b5841853c295141d4f4194b4184741943c263641d314192941d1d4021b402174180b41b8241b5841b3941b3641c3341b1fc2a82416814167141661c29584164fc184d4163fc2536c142b41a2141a1d0131c41a174161341a0f40a0541601c28824188141879418694186141959c2758418574194b41847419434183fc253dc26364182d409174180b4190901882c2381c2379c2371c0d69c23610175901558c2357c2353c234fc234b01249c0d47c1a43c233fc1a3bc243701436c2335c2331c0d2dc1a29c2325c1a21c1a1d0111cc0d1bc0d17c2313c1a0fc020bc0709c0705c2301c018dc2236400294000bc0d0ac13b440793c0163c2141c2236400294000bc0d0ac1cb4406ab4069bc1f7341859c2058406534064f4064bc1e3640631c05204181dc1a1cc050e4000bc020ac014100c40c1d274000bc0d0ac1cb44069bc128ac1b824066d4181dc1a1c40217c1212c1982417694160bc180ac17824157141469c164d4131dc151c4141b413174120bc140ac13b441093009720086ac1227c111540d0bc0d0ac10b440cab40b9bc0f824036dc055cc0e5840b4f4051dc0d1cc040ec0cb4400ab4009340259c0a5840047402434020bc070ac0104402b44079a407924028240a73402584004a40936404284001c40012400044000340000c0cb4400ab4009bc069a4008bc068ac0b824007d80175c09734026d4025dc055c40259c0a58408534004f4024bc014a402434003f4023bc08364083140521c04204021dc071cc011ac000a4020100400c03584021dc021cc011ac000e04c8204b810467903e710266900f6104a5904758045570445303d4f03a4b03349025470214300e3f00d3b043370403603135030310202d01e2900b2500a2102d1d0281c01c1b01b17007130060f0190b0100a005090030500201345823408131e792fc7127c691b36133559324583165730f532f74f2e44b2bf492714724d431933f1823b30d37306362b7352af312462d239291772516f2129c1d2881c2301b21e171621311e0f1f90b1be0a089090730504d01001000003f 16 6 8 10 2 6) (i - 0) t
        else
          (dagLookupFast 0x98c29689934d92448d938bc785997aac794576ca7585744572096f4b6e056b8a62a459655358500d4bd1488d46c740d83cd03b0739083747338f30cb2bd42ac428892745258723c71d991b0a184b1450134411090d100853078305c7028d000a 0x1000be282b89824dde53769e1d0788364dcb77a154d82f860ac42d10cab4d66f849217dcb03584d13c5e44e14bd081dc0873121a174611858460d9162046073838243e050f6941967335843d4d0f4f43d1d0f43418ef3136cc8c10f2916c710f1be0849060bc8c290205e06090f69e01610f434182f230a408177f824bde52f714bda77e584bd4d2f4bdf1252f434b8df7d364bcd52f314bcb52f294b8852e1ddec712f1bde8692f174383d2e0bde4290005c32d100ab4026f069ac32550093c1a4b0b82401f60175c25cd026dc49b3776b169a90265dc5810259c296108534013d024bdd92459484011d0243c0509023bde0d90831c48c3752f160b90829da481021dc1c71020fd743b010d4082f070a408175d0440ad1079a4096100114b40f0cb4402ad009bc1a490259dd161004f4092d021d15873008ddccd900294002f020ac018f72414002f020adc4212b59dc1612c534b13d2c4bdbcd92c314ac776e1cdb6d10cab42e6f6c8240db76b5842d3d051dda873691ad783902b4409610746400350007da2d100ab4024d0259d9d6100474090f663e4082c500ad96d100ab4026f5f9a4024d008bd7e2b6482401f60075d89cd026d409750259d8d6108534013d024bc01290047400fd023bd84d90831414875e2040877601c4086f5d1ac04290209c00235d074080700001cad35babc066f5b9319e48548a1c60b5b7dd6dd46e73d69b465681919053601497070591bd635b53c053f594bd6d1c63461890b5a3b1b4db5c31180b05c28144806a1d1a073591b15c68551613c4b590f1383b58831260b357dcd5e735750e5cf3571cd5b71369c71944258cd54f354bc710f2f370b0db3535cd4c7132dc40a72f1d060730c1bc305f1295c4a371249c4907333643cc50f2941877311c43c6d0f174182f230ad62d106a341a6f578acd1ef3473cd1af20584194d064b460df4136418d5063146074171cc484b5482461f51875465b51959d216118574614d294bd59091937cb4d92831d5a091671d4d634236458c51a1d058704982cd2073479cd1c73461d55644158cd15f3453cd13f344bc6d0f343fd24dc2b36cd0d73431c3ca73425120801a1d054730b17cd04f12a5c4a57128dc1617345843d2f324943d0d063bcc4710f174303d060bc8c29000940017126bc498f1249cc4710f174182f230acd6d312a243e4f3482c48ad060bc8c290005d5609066d46195181dc9071021b4085d1983d5209187dd49ed1879461d50371465b746584614d294b464df2c364a0d52831d520918794618745584614d294bd4ce91937cacd92831460944282cce073371c89a720591056333530e147334fccd2f2247c810c2a36cccc70e29c8074141cc286f0a17c0c2f365845d1d160bc602b12a50fe93128d41967345843d1d0f434182f230acd6d10f93c498d060bc8c2b3458cc927311c43c5d060bc8c292705419fd066f46161183646071060e4301335b4c4ac90fabc4a690f93cd20b127fcf19f3263c7d6f335843d3f124d0f1310f47cc4d90f290ec710f1bc48671215c1435060bc8c2a0105d4a0b3777d2d61164bc5d174f36458d51a1dca8712617d4a091679459c51a37d38d91635458c51a2946877291c4985f3782d45ef327045da7505845d4d1743458ef4a3645ca716230d871171b4582f180a818151a58468d9132b468711a82459e03676469611345458cd1a1c458390c04d3e091681459c74e584593f4d39d1cd91631c54ad1a21d087d1a1d04c7124174683d03050e60b3281cc9c732690e163324f0dd3732470bcdb32290208c351d0d073321bcc85f4c0fc602c120ac241736584582f180acd20b127c0c9e90f65c4905060bc8c2b35b443ecf129a43e4d0683cd2090f6943d95065dc4865060bc8c290805d2e091679459c74a55468df4736458d5163146877251c 16 6 8 8 2 6) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0xbf89dd05ae10f690fab924dd025c25270e8e8a472062a1f1089884043e0a1f010f808505c0645f718eba06d90b5039932ac50961032f6257016a91e4e4ca4e491f1083983cca1c83cdc1063162715126246f482c17128707a343118120d0783030180f12000f 0x262824c0e09757d312c094554ba8a974f4491ba61364be68240b12f1225d2311e44974712e8ca5d0a4ba109741d045a2269a46b12892092c3a20a7311ce4955a11aafa355846a8a231111a9ea353646a5e8d48d1a8e235194802c8d4291a84235074b2be969612ba4a593d4b838964452c856ee5880097b8d252d21eec414b477bac9f768e23517dd42a8d43d2d0588c0a4b403ba403725a235ab46b37b92551ac9ee19246b17ba20a003aee674cc4e6255c92b36ee36b4accbb798373ac2084fdc4928211d041fedc3d11679b94d90418ee02f41053b809d040e88d1c41017b7c290404edc07d5609b74008e5a600b3c0157b728f004d90b9a2152b8024c5d496008bcc90646a0b0040e007ddb6f245dd48839e0071210e1a9db483b61046b1fad5801a753b2e006113ec1a9d77552c91958c00afaa54f0027ea74b1f2923d9230023ea74317085800fc4e1f6a73bdb46e43cdb001aea9311e2603b0bc70976d92d16859aa4a76c12ea92111440360745f0e6a80b15815a9c143d0207903cb20215c036bda202af8634fb4a95144fed6824a4fa8a1d767ac25253cda848a0df569b22835d9069af8cf060e6ad0adaf6880acd0151eb79245107b5609123ea0279450ebb39611229a2837d986db1cd36b5a202a34053680a4f5b496d58285efbb45ed143ae7064d9ab08214f35a122837d966c8a0d7631a6bd33ce839ab02928c8431ee801a8932f2174aeb38885f05001df6a3b0853640067000be00126d322858389186a2eda45dad85d449362a2f410823685c4915871230d082a80fe89176d126d542e9a8b9050b9bc402c42e410fe38924562b0524708da56882ace1751a0a9bd6b15b460a173c88377414e2204df681b20a3585c621f891130eeca1cd8635b3ed104d5a09a3d6525b3a0904baeb268d9ab08255d049bec936d8a69ab6d10055a009b40127ac2490045ecc82400fb0b1d76539eb068cdcc880975012cecb58410a68013d0023a003f40477b24db351424f210ac388084f00096600dcc0148082700046600740403b22d12355a469bd892a8024d2345ec78248cfa919d761b9a466dd86d69019757b024059d8cb09194d2327a464bd84928011d0121a463fd8a6c918c76097a0829d564090077600e2020bd7e15aac035f5a22dab45b37af2575a456bb6b49cb3af56116a7a2d4bd7493ae4bd270eeb81c4016b982d103d3a079f4012faba575bac2075349897ad5250021eb63649862800a7590e24c1740017ac0290004eb407c0c01ab9af0031eb349d6283ac871240ba000bd6015abc2115ace70584589e8b12d158ee6e1ccdb68832ad004deae8acd6b08013d010ee6a1cd5635ab6d10055a009b404b3ab1610027a024b4043b98073558d6000e11169802af004de0093c01161e22843c16007d108ea1f5cf53b6877600ecb9aa964432c6a953c009fa9d2f0023e003f0f86daa4c43a906a81d0f639a9c6c3d0d079190aa141d003535a203af4074fa8e9514cfe139ac6b2da960901bea2875c6ad88a597502c24553c269d8412b36a122837d3a6c8a0d7061a60c30cd0588a0a732946a6b44076680a8f484d22983d490480df5013ca2875d20e1a7d6122a9e904ecd8848a0dc349b60b34cc8508a6d1034b22b8e43a6c808d101182022c40451a96d10151a039bc45359ce4b52412037dd44f68a5d739b86336cce0c9a796122a9e034acd6848a0df4e1b22835c14699d0c3339622829cc651a8ed10659a0ca341537a4e4b514120c79c42ee8d1c749b405f404066fa84d9051aa0331d2658898774d8e6091acc41da82d101d5a09a3d3135a7e0914bae9470cdec9a796104abe924e4126fa68db3c1a661284870490d612224a43364844890c712185241004056881e6903c5200890d91080a090539a0768400be809610025207464007a824d91a94200234584080071200b2000a400108001d1477200d44019880311005e228b444d4a80679004d20696401248ae3901c322882400f0809d100382066c412b08fd4906a72084a40a84878e9011a20233c0e64808c02b172022c0a054808a10113e6026404248084402082020d4040e80811010186b0247d68876891f4121d7847cb0875590ea52022b4042ba76d100d5a019bc053580a49004586982402fa805d74db9e0270c46d9809a3373221d5d43ab3a716100a9a014fc049d88d2900a1a003f40477a68db069a60230cd4508f4850109e9911c0e1b9801d0102e99034040287e9f0952a1f9f43f2fa125503c9e06914011f80637482c21f5343e97a4d250621e223643e62800a50610e981c4082e8002f010520005d2f0487dc503b4e1649ce66da58cd0f98a00294183ba54711e0da0c17400178082b09da20793d08d6199ab00b1e8449ce66c87cc50014e941c4082e8002f0105635b441f5683e6f094963c6b40cb38cd6107a7a0f4b40c3b88c73090d69082c24f887db749b5a0c65d089380507490e20417400178082b330420005c6b6883e6f09492061dc46398486b41c120f69d226c83cb50305e230ac27688424f4841612740c2e4831970913a0d0bc1a15a3e0909c0a1379476e3a396109abe8d554689e8e8df461b23b3547463858b11c8ee8b1c 17 7 8 9 2 7) (i - 96) t
        else
          (dagLookupFast 0x9de1cd436621128918a5443c2e0b27050181033fa1dee1eed14758236e7db504d38e6882afc913f7e9e03484da3814fc407d02390b1a644d104610f304097e08a92c3eac1e420dc2c5c24251212010821c410020010c0801c880c04060002810140009020009 0x397da200b3401568d68d004d8bb9a401268022c66c50cc891951080a0c6bc120081400fa951e46aba8ce73400e2809b500348a068404ca80184642f8c75e404ba8096733ac20057410a68013d01258b94a4008e275190121a003f18a7a808ed041bf2e364a66a2d4d10418a0b2d41052234a104128c12340443cb481010ee991c404368085f600b6b81540426300450105e070a40413800205f83a0201c000080167962c2074740087cad05039ff293e40077ca85500058bc0a400038f80103afa00584de8c81cf50391a070a40e1081c1d005a2079e17938a3e3903afa00584ae929bd19039ea003640e4682471130b2071140e1481c210383a00b5cc16881ead03d3a079fe513c2f6711e4da35974010fc9e19002ceb75840ea69553e0025ee34940e8e8010f7e20a073fe007c800ef5b1b2353140053bec9d0010a351dd643881c6d1a8befa154a0268d43f70872000b17614800070300202b440f3480225014120768400be800f50008a000a400108001f32da200b340137996572fc92008b40507992090038a026de4cd6801872fb02025de065e808745c8e20201c0200a3a0b92c128d69e4883c8c5545058b70a4a7688f22529c127268478be8f0f51e03f21b4479668f24f90c6a5383e45048f1a529b2f2063dfcc1b649c5b1371f154a6162d429145a200a24513a80249144122873160e4801c111ac22b52400a22b94112252883a4046c808838f0f2021c4043280835422c2843650c40860738ec122c81458f2805a51630a2b59e38b08b15d1629a2c4f4028e8ad0d161fa2b3b4566fc6cd9161af1a304025a804a51612a2b21164388046f8c8d22c134021788c290104a020545802a12090c0e7188245902a0da51630a2b59160b0a0d1d15a1a2c3f45676a0c2f1185202094040aa0a09412c2823650040a04738bc127c814f8f29f1c53f34a7c614fab22b9613e2ba7c534f89e9f12f8aa4a7e474fa869f0fd3e9da7d37e2c6c9f0d53e18a7e2d4fa529f0953e90a7d1de28389f86d3f0ba7c134fa1e9f82f3c85200094000a9f00756da200b3401568d68d004deb09ad5b2a8024d0045eb08a405062ce090040a007d4a8f30b1d76539a0071e22e0809b782b67106b162d4801a7583420265400c280975012cf1358400ae8214d0027a024be1e922bd210023eb04640486800fd011da0837e246c800d50418f0530e0e5e2b4b90596a0829dbe50820952790a021dd32388083f3006a020bc0e14808273003a020540402261c93c1527a0286369002ca00514318d8011518e0a263a42e7312ce50b9ae1731c2f58898a50013626a0c613640e571309d3b91f0e228983e2ac72000ac001248c1a2902a1600098724f2a9130e13c1544c02e1505c0e022638a0769e14c681d877d306fd5889896259250021efc4140077c34db8619c4c3140053c249d0010f03201523bc2c71038dc4c17df42a9dc4f840944c0f4001628c290000f070012ee4288722eda431ad85d351763617454528285ce90b9cc4b3942e634e6b89196e2e2c42e4d8cc830d4da17138a71c85c2b0b848508545600ce06c8b0c51594a2b214563b9bc713a0da7417e0c2a8b04d1587a1f0b04814800250002a2b01e0a00241c93a952008240f009bda103afa00581209281cf5001b2763340e5081c8d048e2751a40e2281c2848b90907214438802d103d6a07aa4df2481e2500412076c148d628da939b22406340ebe8016050a4a073d4006c81ca10391a091c4e43481c450385702b4e095b97eaa004da0793e051a81e2f80456fd82800dbc0db055358a86a400cbc059300318a562400bbbfd7355adefd5880096299250021efc4140077ad8da0018a0029df64e800872f904611dd643881c6e000befa1547827bf84a0007a000b14014800075800271584e0829082921002078913d10802092bb5a075f46a9280105048e2071140e1481c1f7ec14006ddc6d6801977e31a005ddb893801072e9cefb27d64388205f7d0aa080f40016274290000eb0008bb05175ee173c45d6b85cd11a1623324c2e4285c7a268d9371a42e2f85c590b8904a0e4560a85c0f19000499b26d1e134fc9b15130a6097441246c9ac7935060911c8bb050b9c22eb1c2e608b8b10b9561726c66411306d0b89e17120971c85c2b0b848480545600def0497606173ca5d71deed6975a779b425d61df2b10b95c4daaa5d4fdec929751d2e9fef03d1326fbe0d92e9aef53485c63bd0bd2e96ef22c85c530b8944b122621d11c389882f788526209de00fbbc00499b26822126fc24530488e265584cc8c994d93399a64234ca38994293203a6300 17 7 8 9 2 7) (i - 144) t
    else
      if Nat.blt i 288 then
        if Nat.blt i 240 then
          (dagLookupFast 0xe3e7db62cbfec55abe9bb7dbb4ccab27a84ba25898e6970791d5886683157c1c759a6e9c6c496a486809611c55ed505650014e084d044cc14c034bc14b03480c415b3e0d3620334b28ea268920591e871b0e141c114b0f090cc906d805460015 0x3b9c12b881570f2ae1c55c34ab7614f8b3dc9615c2bab8535709eae12d5c23ab84356e7e9f0ed3e1b8ef365706aae0c7ab17ab82d57052adc97b79227c214f83bda4715c0df711a5702eadc4d0707a7c0bee01481c250002a0e01edc01db6095c40ab879570e2ae1a56230a7c59ed8b0ae15d5c27ab84bed492ae11d5c21ac43f4f877dacd95c1aab82d5884bd98913e0ef691c57037da0695c0bac4135861e9f02fb385207094000ab0c07b28070ab440f6681ead03d1f03a2ec73a3c2711acda0793df52481e2d0041f648240f0281df503bcf627840eebd19d3b0b98ee724aae3131b7af35a0769400ca81d877d302005d400b3c356103abf605640ea7d194bafa88ed5040e9e8212d03a3a0043e068481cff7d1f2003b4006e374d9040ef2e1c47837d7469040ba50134101fb80390005f070a4000bb04135c81a0001cea009f60fae4127c7d4f8f29f1d7ac39a7c714f8da839a53eb2f5a584f8a69f12d3ea1a7d37ea46c9f0d7a69a27c3141c5a8cca53e8ef171c4042e8cc2f3f8575c824f9029f1e53e38a0e694f8c29f567acac27c574f8a69f13d3e25a0e474f87e9f4dfa89b27c35e98689f0c50716a7c25eb6409f474570e2001b4f8279f82bad4127c814f8f29f1c50734a7d59eb2b09f15d3e29f57514f89e9f12d0723a7d434fa6fd40d93e1af4b344f862838b51994a7d1de2c388006d010ba330bcfa14a0209402c280395006caecd11d13a801f50038a00355f852b50356a01d62095ac0ab57956ae2ad5a50ab0a7f59eaeb0ad55d5aa9ab54feac9aad52d5aa3ab54342a7e9fced3f9b8e63656a5bd28b15a94a152542643d547d3f8e8e81c56a37d58695a8ba1513ea8249fc3d3f85f150a4ae12828150980e7c0050104a01613faaa80364fe68b00b13f91a801c57c1aafc295a8027db44f944ae2293ec127c784f8e89fdcc733927f5fea6bc9f1713eac27c564f8a4ae4d13e19f49324f85e838ad1993a7d1c57a1a8b8290704752824f9029f1e53e38a0e694f8c29f567a8ac27c574f8a69f13d3e25a0e474fa869f0ffa79ea7d3b4fa6fd40d93e1aa7c3141c5a9f4a53e12a7d214fa3bc5071048da09174f8269f43fa706a330bcf6148cc251982a7c01e8c00af6095eac2bb495767aaf4d95e8e2bc0ae9b04a2de545b8a8b6941cc3d316145a5f4a4951687d2907a59b28b355165a838955c8e8e31c51226ae42fa48523309cf4003ae0ba340f4679e8ce3d19a7a1b0f48591d4b1d195fa329f464fe8c9639d27a323f4643e867fd10efa39b8e936e8c6bd18c7a316f4629e864bd1084728e8e41ce8c363886ba30bf4313e841fd142c568570309e820bd00042c00228b444d4a802490144a2882404d88097d04ac2534e41084808f5161d200230d84480871200b24e15404228082901042020745168802690045202891b9108a209013620068404bfcfd7904ac20a524a69c82909011ef3e3c45874808d90116200234043890059270aa021140414808210103a020045168802690045202891b7108a209133da0068404bfcf579162e2095846a84808f5161d20236404588008d010e2401649c2a808450105202084040e80801015a2079a40f14802246d4420282414e681da1002ff3c5e4f8b8809610025207464007bcecf1119b23c3446a508008d000e2401649c2a800450005200084000e81c0121c1243584e27c90cd922182431c5662490c29208024382486b091145219b2431c5662490c2920802b082560b0ac925581b2af2456038ac46958052ae004056881e49014120a73548e0a89b101358dc6a40ec08096103a72a24a4049236d2100212073e4126c880d151182072f1b45c8f0b11a902001c40014918111681a0000451dc8035114678e0ce40198802f1015d8d9ba4516889a9500512029e4513a37e71004920289d6f1080a19144120078404e88a1cc6f392026c400d08097f9d2f20958400ac8214900288dd504a69c82109011ef393c4047480871200b24e154042280829010420207c000c8a2d100512009240523cde41144120274400e08099d11ac25356448948091515a12883a4046cab4c1010e2021a404328083501040a298545742864113bb258401ac6c81cc956152a7224891025100699b2ab221269034ea049350d14c122a0a7e2048280d11c52f04a59a14bac2aa5552e6ca58d14b8e2a90e5501a23c314b852950044d6895e6952c520a891971089a086a3ba5768414be8996105212394111c80828f5429d0d2374486c95cd068162a72444c4633c89050e2401641414828210503aa69540f12a91fd03bba206f40ece81d7d002c2a5494006c824710385207004056881e69014120a7340ed0a9181002f8c95e486b88096100252074640e7c800f4631e2433a4126c8f0d11a9422024400463108921902001c4802c9385500092001140014800210003a000054104a81612226a703e5406ca8c7d500e2441a53e24a8029128024383e7104a8a05513eaa279544eaa89c55136aa269440c290d679bac2a257544a6a893d51258cb495448ea890d101fa433b4866fcd8d9511aaa2315445aa88a5101289e244864290c779a8e2a21b5442e8804d4e07a430be6814800250002a9c01e6600a8209502c244495406ca7c91500e2a11a5401489401015a2079a40f148022464c420282414e681da1012c2004a40e8c800f54b9d20936478688d4a14b122002318644a1481000e2401640014800210003f324952e3bcc4714b0da961752e17cc029004126f68400b095d25379f2003640e5082471448d2260e40e14918111681a07004056881e6903c52008918d1080a090539a0768400bea7571012c2004a4126c8f0d11a9429e2440046308894e902001c4802c9385500092001140014800210003a000053904a71611024a9a3e5386ca64914e0e2980e536149181110002978252cd0a5d614b24a973652e38a58394b852950052904a4da14a2c293495286ca507149872940a5240080ad103cd2078a4011231221014120a7340ed0a4581002f8c35e418b88096103a32903e4007a308f1049b2352840038900590005200084000e80ad10044a025840e8c800f50003a02b440f3480225014120a7340ed08017d012c2004a4007a824d91e1a235284004680071200b24e154002480045000520000 16 6 8 9 2 6) (i - 192) t
        else
          (dagLookupFast 0x87d1c1e81f7defa467718b90a1c48ed7ab686db3e159a92cd016621b18657658b0aa56482a33d4532992646f6a301d1392841740279e66cd47c664f310897450afaa5646288a924808a2042c91dee0c0bc5a962b09138807b8438941a090a4b022c004340008 0x161b4fb757b726fedc9fdb8b293145820bedba95e742bae6545cbefb694760288b857d63ef27fdb47fb67e508f49e9e15036fba6253cbca515fdc1d29839aa46c450d6a913272244c44491880750e0b81447c0159c1fda82486fa90de521bafd873486e290db54e34ab365486c2acd77ecac2435348696acd0d599dab337fae6c90cd52198a9c2d5b25290c955990ab31dfac388085d6c85fd50a486021b001145aed7b44055eb22ae18d3ed2a5405468a27fdc4e9039c405368a25d0149f02924511fb5a09293ea2875f2ce63e1c91436e656c450ca9496767ac202574a4a7e054b85288eb5049e9fc85392925a05474a487b9109141bf2f36cca4047479140eead1c4502fb205b5f0aa280bc1814a1cdfea1b2973552e62a1c778f0e6d7b440566892ad0151eb7a2daf3a80a6f5bcd20293405168a20f6ac120281448fa809e5143af99731eee4809c51436e646c404d3bf5a10130a2459d9cb08095d1229f8052ec8a23a94127a7f224e448968151f74212243ffa6748a0dc6b9b22825cc84046c79140e8b31cd8e2c8a04f05857d203dad6880acd0151eb6a2f8b3a80a6f5b4d2029345107b560a17beed17b404f28a1d7bfba7ba73204e4809c51436a0269d6cd08a19766ac20853efea5c354474a82084b41087b9d09141be6736cc6408a077898e22817d8c2daf4551405e0a0a5af4029e413e282d6401ac6cb507a0006431ee801d90035152e6431c7801890c2d20058a0a99f83310ba550548c2e8d801150ba24534442f82800efb51da26b5c006086ab0a992a2624f464880075b98e08c1b2a73440067f44ca0017c002c4005797caa0013c002441647f40886a8e42c0a48c09004022eda45dad85d44a966a2ecac2e928bd04b19b23335f9f6a85cc90d561632542e49f10910b8ea171c89b3822a6ca9cd21717c2e2c85c48350722b052460480c00a15c93fa809a401a66cb54788ad427f72132c4b51511226112441a46cb507a17062314812ea0b00b8688e45db48bb4b0ba6969c945d8d85d151720a1737c6663226b10b94a17288965085c82b44e9231cc35365a4510b89fc2931121c85c2b0b848680545600da56882ace1751a0a9bf8d35b4a550549ee39241517b460a173c91677414e3e61ad0534a0a61dc6c1f3d611325f7d4af9c923d5211321e623af9872254e08a1bed0364146bf34d21718ee32f1e85c828b7719642e2985c4a44491130e8ce1c44c17b282b618260900d9f68826cd04d5a09a3d6545f127504cdeb29a413268d62d11c1ece8241302825e7e03c20975f7ee9ee5cc80b920971412da825a759342d061f96bfb356104abf97514129e8251f592320937e5c6c82497df91eb2204123bc4873628b2ce13cf015f281d004486c8840504b31cd002fa02584007a88cd90011a2c2040038800490008a000a400108001fcf1b2a63154c528b085160efc91c54c36a985d0f89a0c0f45817ea8290002a0c01c78009f167a42c2b8535709eae12fab24ab84757086adcfd3e1df6b3657062ae0a53e10a7c1ded238ae06d5c0bab71341c1e9f02fa2852000541c03f2001005a90eb440f5681e9fe3d310da440f3fca27903cdaa597e072ddee54864a20059d6eb081d4d52a7aa54bf8c9281d1d0021a073f40077ad8d95298a002940042b3077590e23c1b54a2e9404d6587a000bd6014800150000e06004516bb5ed10157ac8ab8634fb4a950151a289ff713a41a710149a288f40517c0a291443fc5824a4fa8a1d7cb398fc72450cb99591142ea5259f88b08095d2929fc352ec6a23c14127a3f21464a486814fd291dee43a4506e380d91405ead0a4500bb10135e01a2801c1801e21253e0efc21c57036ae05d3e05f450aef6d6425abe0a4a7b1df8038b086d610ba7b0be2215dedffbdbbf7b67f4ebe8b167bfac2a65754ca6a991d5321a1f3f4586fefcd95316aa62943e4bdec6757088a51045817c14290104e1200f7d04a99f55332a2c5d458b3ef5615323aa64343e7e830ed1605fbc0a4500a83007dd80228b4401448a275004d22882592f08b1d114398fb72404d8801a104ac20c56458a48014477a82534e44884a20e9011b2021f4043890059270aa020a4040680803dc5a202b34af5680a8f7e517b89d20d3880a6d0149efc92405168a20fdd41202814aefa809e7dbbc22875f56e9e51cc7d3920271450da809a51432f2664404c3bf181142ea0a59f72b08095fd3ab20a53f56a5d854477282c84f85c97b8d2927a3f204641486814fd051dee33a4506e37cd9140e9051c450368a05d1409f26124501e8a02f880522805d8609aec0d1400e7700f6d048b1f51636a2b65456b3ed5611627a2c4b4188e80d0d158ef1d1c4502e80c2f41857b682458e2831a7da2c783524589680d0fd99b22c354185bec0b1158ef1c1c450368a05d0185e330af6b048b2051638a0c69458c3ed161162ba2c4f4188fec8d9161aa0c2df5e588b097c111a2b1de36388246d1609e310a456b3ecd61162ba2c534589e8b12d0623a2b434566fec8d9161aa2c314185a80ca7d89022b1d164388086d010ba030b0b6148817d032c2063643e4687c45078528459f60b08ad5d15a9a744f508968acfd421da8437f5e6c9d0d53a18fae2f4564aa10850f8e8ff1c404268083d4200f190020705eae07d5bcfab69f4ec3eb564812c7ab57f56a7ead3fd5a3fab43f4e7fea4efd61b90136f566a3d0c3d596fab29f4e4bea084800e7ab1bf4e263f84bd5058b10ae4c13c9817108085a0045907e9a09533efa57b54cd2a99956230a2c5df48b0a990d619da2c0bf46148a0156180fa200457048ad61429d22b36508588ac7103052a60354c01e8609533caa67154cd2b1187d02c2a653f3ea4a990d619da2c371f66ca98d55316aa6295884be70911610f9e1c54c36b104fcd8922c0bf3a148a0251402ac301f3401e5ad10159a02a3df745e5a747e4e2029b40527bee490145a2883f3305135f7cc3da0279f2af08a1d7c8ba794731f4e4809c50134a2865404c3bed81142ef9758410a7e454bafa88ed5041086820ef711d228371bc6d98c71140da2813f1a248a02f878522805d8409ae80d1400e760045707e4e091638a2c6d586d28ad95158ef181c4502eb1c2f408579382458e2b0da51630a2b1d160388a06d1609e800a1f105e4607c8b4f8f61f24b23dd63c8a3f9143f1e7fe38efc8058af0af1a13e3417c60085900f1704ad6055abcab57156ad285587c52c2b557f10aaad53d5aa3a153f4fe6fe24d95a9af883456a63d58bd5a96f882c56a5285497c29227f1d1e638ad46fc38d2b51742a269fc2fc30522609f0801e0d616323a1f3ff046cb18a7aa8fa850be341495c27190028082500b09fd55401b27f34580589fc8d400e2bf0a457688b289534522b82458f09f1d142b98f37250abe8ad61162b27c524566c8b0cd3e17a7c2b4664e8b081158fa2b1c40c1481023c0da2a6b354d57dee89534df7b9a54d26b162d1641f808254d03dede1533af4674efae63d5c95338aa66defad63d1a95334aa66558ac3dfd63bdab7465254c9ea991d629ff7e36ef656a98a7a313f4623e843e8b074790e2a61bef835dec645b0c2a61758a27de8451605f050a41013848013e41f7982570faae1c55c36f776b570d2ae1955bb0a7c5def0b0ae12d5c21a7c3b4f83bda4715c0df761a5702eadc4d0707a7c0beea14800150700f74004fb049f5613e9b2b9344fa388b8295c01ab800 17 6 8 9 2 6) (i - 240) t
      else
        if Nat.blt i 336 then
          (dagLookupFast 0x8b1c86d17e627cc67b4676d274c87289724171446fc66b13680c66c5650763c561895ecb5c8956d7525249254414418a3f883b903a06394336ca334e300d2d8a2b0a27cd260724081e961c881755160514c513850f120a53065005050308000c 0xe29824118141179411714116943b61e285841157e11554114f41147e11454f23f41c37e273641135e11344112de112c8562541c21c8b1c43913cf10dde50a43909e260843901e258241d794db6941d61e245841d4be224943e43e23364db2d41d25e211c4f3174da0b4da09e2004e1f00e1eb4401ab4019b40193c6a924358be0c8240175e1474e0b7314e72c6a68c6e6441d5dc9c584014f40147c6a4513e444f23fe1d36e1433e1c2343d21c021c40813cdf0d1210a40809e1b08c600714d06c6e0340801e07824f171e1a364f0354ef1de111ce19b44ee9b14b72e182f4ec1de141c40cb5c5bb441fa74eb93d7b9140c8fddb8de175841f4bda74940c43e1636e131c404174ea0bc6a0a4ea09c8400e034940c1de151c43c1b40c174000be140ad0308cae6b1486addb63cae49e131c404174540bc6a0acde0842b36d7f364a62d42c0b1460ac705842c4f42b1dc6e1cd7b1214510e07824137943b71e0360e1258e0555413534394b43a37de73643b3543a31e032ce03244391de111ccf01ae101213510c6db44359bcae8a14372e0f584084bdf82f4081dc6a1ccdc1acdc1213210e0d3641e314021de0c1ccee1a40c1de0e1c4571b40c1740a0be0b0ace308e0d584034b4091de0a1cced1ae0c584014be0b4941d3be0a1c43d0fc8a0a40009ce90314158cae4b14049ddb4313f1cc5e17c600b13e0ac000908b0805e00d83584c64741f3fd82364c6294850bd1a0a4e909c3200e09824b8794b8714b8694b761d48584b84bd56494b843d6b364b8354b82d4b72547c1dd691c4b81bd231a4b8174b71347c0bd450a40709dc80042bb442c9a4a68a42b824857348a6c4855f42b5842c4e42b3642c3047c2f47c2342c2042b1c453194060a40008d81b44a6ab4a69bd7b9a4a693d7b924538bd80824a675d7d734a66dd7d6b13c6a4a665d7c64d7f584a64f4a647d7b464533fdbf364a631d7b30d462f13b2e4a629d7b28e082742c1d13a1c44f13c001142c0bd050a44f09cd907c1200e0782413814137943b71e065841357e05554344fe033e1353c43a37de73643b3543a31e042fe032ce03244391d1371ccf01a41c8241c5841155411461344441c36411344112c43b2343b0741db4401921377241d58401461334443507de106e02584e84f4e247e0136e00334e8314e6294e71ddff1c4e21b4e717dfe15dfd124e60b1340adfc084e4584e4364e3334e41c4e31a4e21141d821344841d36dfb824266913548da841dfa3643529d42154350b1330ace108c6db440cab4359bcae8a13872df96bc6b584344fcae3e1323cdf82f4081d1361ccdc1adf78248a75df07348a6ddf06bdf658df23648a31d4d2f48e1ddec1c44f1bc890adf78248a8148a71df55848a4fdf13648a31d4c2f48e1d1271cdf68248a7140c69df55848a4bdef49d4b2f48e1ddeb1cc880adf08248c7148c69d244dd87274de1ddf41c48c1b48c17d2415df3124de0b1260adf28248a71df15848a4bdee4948e1ddea1c4dd824dd584dd364bb2f4de204dd1c4e10a48c03df08248c8148c7148c6940c61def5848c4f48c4740c3fdee3648c31d4a2f48c29d24284de1d1291c44f134de0b12b0a40c09ded08c87004dd824dd584dd364de304dc234dd1c4dd1a4e10a48eb448a9a48d8a48e824de7348a6c4de6b1296a4de5f48a5c48e5848a4e48e3648a304b92f0e32e4b92348a20453194360a453084e0824e0584e0364be2b4dd084dd824de4d4dd1c4df1a4de114dd824de494dd364dd1c4bb11dec8248a794016948a611275848a4b126491253d48e3bdeb364012d48a25dea1cde91148e0fc860a4530948a0113082d7c79d7c69cae6112f58d7c4b12d49d7c4312a4112e36d7c2dcae2512c1cd7c170e2151280b1240acd90905d00c8f82413814137943b71de85841357c8d554344f43a37de73643b3543a31de62c4391dde51ccef1a41db4de57241d5842b030b702de482474794db61de3364db25de2074da01de100c10b440cab4359b12272de0584344fc852f4081d1211ccdd1ac000e1200c 16 6 8 10 2 6) (i - 288) t
        else
          if Nat.blt i 384 then
            (dagLookupFast 0xa14ea0839e889a51980991d98d9188d387078586828c81c380077f437b1177cd7589724d71c26f0b6d086bc56a8567cb621761825f495b8f575151974dcf485644113f923b51361530572e872acf2556224c1bda1989180612d50b9d088c0022 0x41337e38365012d41329415254131d17d1c5011b413175020be110a50209e5508c160043a3641c1c5011a4038240c7417d724332f41d1c4351a4a6124350ee1782e417417e7241f6d40c65d422740c1d17c1c4081bd7b1940c17ddb154080bc6a0a40809cdc08c8400e5482dbf7c4036dcb2494091dc9a1c4091bcb21ac920ac648280075c62734026d402654025dd8d39cb2364083140829ddb28408214021dc601c40213c5d12c00114020f4020bc600a40209c00084020540201c0100e0c82d057c4016de0b6b4016541d5dc6a49e5339e4e27c9a1c4011743d0f4010bc020a4000940005cb003181821807ccae6d17f6bddb65ddb5d17b49179411731f17a1cc5e17ddb0fc600b1780ac000909c08c0005c5b0106300e52b442b9f48437e513642835d812cc351ce52b442ba3d809248437e5036d802ce51b44019bd059242b8be5082d05684845de4e4de4f3dc231c40213d0507d8d494021de4e1cd7b91d80584a64342c0bd050a40009c1200d7b6342c0bd050ad81b44a69bd7b9a4a693d7b924008bd80824a66d4a66542c1de4d1c40213c001142c0bd050a40209c1200176b4d2d9bddb931728a17582d2d6d1716017345c6e1d1741cca71b170120620a4b383dda82443714436d40c694b31ddd61c4051bdd50a403b5e4bb4169a44d49b4039740c93d814916e38e19274fe1de1e1c4051bc130a4861de4c1ce4bb44d49b40c9340c8bd804916c384fe1de0c1c4051b40c13c900ad7b67da75fd7b2bcae2342c0bd050a40b09c1200e072742b1dd1d1c4051bc830ae1a2742b1d1651c4051bc910a16982dab69da76116836dab2dda72514b0ddaa0b1640ae4a0906100d81b44a6b34a69b4a693d7b9240b8b42c83d80824a6714a66d4a6694a66540b61e181f42c1dd051c40513e491142c0bd050a40509d7a07c120041c2f4181cd1d824016942c61165364012d42c25e1115c230a40b09e1eb4401b3401934d48b41d83e0c82d057416472401694d46141d5de481fe1415c0d0a40b0916db4caeb3dd193cae8be178316b8216a7416772dd169ddb65cae611662714a0de470b1630acd80906000e46b4403a7e19a6e40a515ca44299fca582c6d67e315844553e2f51e194d45237e1e3645235ce4344522dd812cc6d2b1302ac6d28c101cc100ae46b4403b3424a3e1792e45824fa7914166e305844553e2e5142437e0c36ce834d802c12f2aca5b4435a34039b40393e1692e4582e447c15b7a42975c7064e2d5140837c9c3640835ce7344082dd7f2cc6b2b12e2ac6b28c031cde00ae19b440cab4fd9bdf96be445840c57e43554344fe42364fd35e2b2fe412ce4124148224fc1de141cce61ae40b440ca340a9bda78ada8771405ee334940337ca13640a3540331da72cda7244261de0b1cc621ad7d1212d10e3f82e077fe0767e3d584395743a4fe374e43a47e37464fb37e29364fb35cf7344fb2de072bc8f1cc8f0ae3f8243a814397943a7143a694f859e3c58439574f85343a4fe364e43a47e36464fb37e28364fb35cf9344fb2de062bc8e1cde80ae0782e3e7be057882e714136941361de85882e4be053d1593682e354132de032c41325e03248561de111c82e1b09b1a82e13e0511c8d0ac8d004f85843a4541c3609a3443a2b43a1c43a0a4f88243a801597e43a674f95543a4de384c43a451534441c360993443a2b82e2043a1c43a0ae3d8243a814f97943a7143a69e3c584fa5743a4f43a47de745e3b394f937e27364f935cf8344f92dde72b86721c8c1cde70dde70ae3a0343a824a35f43a58413554134543a3641c1c413194f6124130a4130841307e37824158141579e39734696941561e3658415574154fe034d469474153fe033d41337156364692dcf52b4f629e381c45e1b415134f60be110a4f609e0307de60043a824137843a584135543a3943a3641c1c0981a4130a43a584135543a3641c1c0971a4130ae378241579e037082e6941561e3658e0355e034d413371543682e2d41329415251531c82e1b415138560be110a82e0909608c160015c82e0581e0579e3471e0569e056115b58e055715a55e354fe0547e053f1433d1583715736e3435e3331e052d1552ce052515224e321d14e1cdcc1b0951adcc131381105f0a12200e31b4435a3e1392e308242975e136813f4440837e1d36ce534dbf2c12c2ae2fb4433ab435a34339b433934338be2e824f5754f56de2b6ce2d58408574334f433474333fdf83d40837e2c364082dce02c40825e0824df8234f51de2a1c4331bd421ad421943313d4612d421113b10c850ac8500 16 6 8 10 2 6) (i - 336) t
          else
            (dagLookupFast 0xb7cbb607b38ab0cbae4aaa8fa888a60aa11498249410920890478c1187d1860780187a577458718b6b1a65186500614f582552574a2141a23ecb3cc8381336c533cc300f295b2805248e22491f8b1c8c18cf10620fc20e07071c04c90346000d 0xe7b951a894d028de7b4949c1de781c43c1b50e174000be710ad0408e8f4949c1de8e1c43c1b50e174000be8d0a1ad88da87340337e77364533541e314021de701ccfd1ae8c12da795cae491a348c004140c1de131c43c1b404174000bc6a0ac5f08e17731a272c646b40337e76364533541e314021de0c1ccfd1ae8bb44009b40c93e16731a172c636be7a51e5a41e753641e314021dc9c1c4021bcb61ac730ae8a4949c1de891c43c1b49c174000be880ad63081a8acd4163da74940c1de151c43c1b40c174000be140ad0308403b440cb240ca241f8a4038240c7440c73154724035840c5240339403364ce334332f40c2b41d1c0ab1a4a6128000e40c0adfbb4caeb2caea241f9bcae9a8009341f8be178241f75e4174da7731527241f6dda76b40c65e1658e4152cae4de6d36e6c2b40429d4227e412340c1d1a61c8001bd7b1940c17ddb1541f13cae1182c0bc6a0a800090aa08c8400e3773e6063e8758e855540c534024b40337e8436453354033140c2d4021de731c4021bd0a1ac970ae036b40c1de831c43c1b40c174000be140ad030840337e823645335403314021de0c1ccfd1ae878240c794007140c69e3651e5f4140337e8136453354033140c2de86244021de721c4021bd0d1ac730ae858241f71e41704766941f61e0349e5e3940c1d19f1c84c1b40c1741f134270be140a42709d0c08c96004038241f60508414031f41d1c4791a40c0a403b440cb240ca241f8a4038240c744137315472508634135f4035840c5519f5440c5240339e43384ce334032f40c2b41d1c0a91a41f1284c0e40c0ae8482e83804097140c6940c61e82584034be5d41e803d4033be81364093140321e7f1f4091dc9a1c4091bd0b1a40c1386c0fc950a4030940c011a4821a380e4171d0369e41611a258e414b15249e434318a391a1361a033e4131d412919e1d19d1ce7e1be4317e4113e7d0b1950ad41090a808066004038240c7440c73153724d76f1986b403584033641d1c0a71a40c0ae7cb4da7b2e7badda79a82e9341f8bda88241f75da774da77315272dc16782e6519763e7a58da74de13364042919b1c82e1b41f138560be0b0a82e090a608c8400e79b4e13b2e78ade13aa4099b40c9340c8be7782dc06f4096dcb26be135fe745ce76584034be6242e133de75364091dc9a1c4091bcb21a40413c940a85db482ea244d9285c8282e778355840c421983650d348561c4461244b118560a82e0880600c65b4c00b2800a34009b40093c5f924008bc648280075197734026d40265e595bc6358800534024b4024386137cb23645335800314532d80029ddb2840b254021dc601c40213cab12cb4114020bc600a40209c0008cae070a506c0100e7382e1480401714016940761e0c584014be1149e5c4141d3be7236e1433401314002141d1dc9a1c4011b8691341d0fc020a40009d070340001e1eb4c6ab2e71adc6aaa4019b401934078be70824016de146cc6a6b1956ae6f5f4005de6e5be0c584014be0b49e6142e0b4141d3bc9c36401314002141d1dc9a1c4011b82c1343d0fc020a40009cb003400011b1b41afb21aead1abaacae9bc5f93cae8b1ac82cae6d1a76c1a56b19c6a10867c0065196631aa58cae4b19a49ddb4318b3a189391a936cae31c0029e6d1d1991ce6c1bc5e17cae13c600b1940ac000909f0806500e4099e6b8242b7d42b75e695842b5348437e513642835d812cc351ce6a8242b7d42b75e685842b5348437e5036d802ce6bb442ba34039bd7f92e6a82e667be6673e5a6fe675842b53c704248437e64364283542b2dd7f2cc7028c331ce570ae668242c7142b1dd191cdab12e69b442bab42ba3dbf92e6882e6573e6270e675842b5748437e6336dbf2c42b83e668242c7d42c7942c7540369e655842c5342b37d19364282ddab24da81918710c3c0ae51b442bab4019bd059242b8be5082d1973e6170e0b6fd195f48459e645842b534014f42b4742b3f4843be6336c6e2848421c231c402131840a42b09d0507c6e0342b01e621c50a1750a0be610ae5808e60825097950971e5b60e5f58e5e55509535094b50837e5d3650935509315081de5c1ce40b45059bda78a18a72e596be5a585054b5041de0b1cd7b91da73dd7f364a6314a629dbf1c4a61742c0bd050a40009c120042c59d9e584a6534a6474a64341f3fdc9364a62942c0bdaa0a40209c3c0042bb442c9a4a68a42b8242c7342c6b5036842c5f42b5842c4a42b3642c2042b1c4060a40008d81b44a6ab4a69bd7b9a4a693d7b924008bd8082dab73dab6b1876adab63e586042c59d7f584a6534a64f4a64b4a6474a643d7b424003fdbf364a631d7b304a62942c1d1861c40213c001142c0bd050a40209c12004845842b0342b59e575842c4f42c4b42b1d1841cd2d0e192b4d2dabd2d9bddb931888a1918218f7318d6b18b6818967e565919058d2d53d2d4fd2d4bddb47d2d3f18e36d2d3114420c6e1d18c1cca71bd2d13185120760e0640a18300e1773c646be543641e314021de0c1c4021bcfd1ac900adbf1c4a61742c0bd050a40009c120017e72c6263e051f40c1de0e1c4571b40c1741f1340a0be0b0a40a09ce308c9300 16 6 8 10 2 6) (i - 384) t
  else
    if Nat.blt i 624 then
      if Nat.blt i 528 then
        if Nat.blt i 480 then
          (dagLookupFast 0xee96e859e783e588e112e082de0adacdd889d394cfcfc9d8c64ec34cbd19b3e5ac5eab05a1289cd198139782954993488ed28bcc8a46802972b66aa06888619c58a44fe34c4e46973f9c38db34d02e9928591fe216660c68090d04530287000a 0xeb9824868141d7148669eb85841d4f486471df39eae3641d31e272f51a2951a21e4c20ea91f41d1d0131c4241b4241743e0f4860b51a051e482d1a81d1a71e0b69d1a611e358d1a4f1e24de0b47d1a3f1d736e0b2914e27ea0211e01d1de1ce0b1bea017d1a13ea00fc9b0b0120acca09cca05d1a01e4c58c180a40009ea282d057c1dc7a42b5dc6a41c6e39c230a40009ea3b442cb3d059a4019342c8b42b83ea282d05704016942b6542c6142b5dc6a19d05114010bc230a408094080541c2f41a1c51bb442b9243e5151b4951b39ea9384193641d2c4841a1d906eb7824867941d7148669eb65551a37eae3641d354862d51a29eb324c251c4261beb582eb47b4016948561e4c58eb34a4863bc180a51d09eb2b442bb341d9b42b93eb18a484831d882d1b741d77241d7142b6948465eb0601d65ee1d2fe6327c1a1c4081bc6a12c6e0851b83eaf8243e7951b754847151b6d48469eab67ead5843e37c2836423354233143e2d51b1beaf824848143e79484714846948461eac5843e574844f4843f43e37c2736423354233143e2d4842551c214841d51b1b51b1351b0f51b09eae0848401ead824848143e794847151b59eac5843e5751b534844f51b4b43e37c26364233542331eab8248681eaa7b41d714866951a59ea95841d4f4864751a43c251c4cf1b1d482d1b81d1b79c9a71d1b69d1b61ea8591d358d1b57c9a4fe634bd1b47e6343d1b3f1d13d1d236c9a35d1b2dc9a1d0111cd121bd1217c9a13e9c0be630942cabd05a942ca7d05a542c9f42c9b42c97d059540793cb0914008fc608d42b59ea25842c5342c4f42c4bd1a494074742b4342c3f42b3bea73642c3142b2942b2142b1dd1b1c4d41b4351742c1342b0f4000bc230a40009cb00840005ea3b4d05b2d05add05aa42c9b4079342c8bc6e8242c6dd056be6f67c6063ea25842c4bd1a49d194142b3bd2d3ac6e39ea73642c3142b2142b1dd1b1c4d41b42c1342b0fc230a4000942c0142c5f42b5842b3642c304060ae51b442bab42ba341d9b42b93d058ae508242b8142b79c6e7341d7142b69d2d68c6e6748459e645842b5742b5341d4f4844b42b474844342b3f48437e633641d3541d3142b2d4842942b25c6e2041d1dc1a1c4021b4021741d13c6a12c6e0e42b0b1cd00ea282d057c42c6dd1a6b42b6542b5dd0549c6a41e4f27ea61fd1b1c4f21742b0f4000bc230a4000940005e51b442bb34009b42b93d058a48483e5082400714846d42b6948465d0560ea6454021dc1a1c4021bc001a40217c6a1241c2f4181cea3824016942c611c9364012d42c25ea515c230a42609ea3824076942c61ea45842b3bc230a40009e2008ea3b442cb35119342c8b42b83ea282d05741c87282c6942c6142b5dc60271c726e1c15e9f0dc230a40809cdc08ea15842c4bd1a4942b4342b3bd1b1c43f1742b0f43f0bc230a400094000542bb442c9a42b8242c2f42c194060ae51b442bb342bab43d9b42b9342b8bd058a48483e508242b8142b75ea07343d714846d42b694846542b61d05604845dc6e5ce645843d4f42b4742b3fc6e3d1c53ce633643d31e9f2b43d1dc1a1c44f1b44f1743d13e9e124840fc6e0e42b0bd050a42b011c400cadb4400b3400ab435a34009bcb09a400934008bcb08a40283ccc82400814007d4547982c75cca7340071e6f704026dd056c4006940265400614025d40259d135840057408534004f4024b40047402434003f4023bc003a40837d123640b3540831e9e3040b2d4082940825cdc2444f214021dc601c4020bc990a40205c6004c600340201c0000cadb4400ab4009b400934008bcb08accc824007d82c75cca73cb07040265d1160c6e5c40259d1358408534004fcb04e40047402434003fd1236cdf3044f29c6e20c071c4021bc601ac60194020b05000484824845842b5242b424863a402334181c4021a42b831c08242c75d1a7342c71d057042c6dd056c4006942b6542c6142b5de9d58e9c3642c31d05304082942b21d05204021bc601940217c60154020bc230a40209c0008402051f8821f7811f2791e9711b4691cf611f6591f3581f1571f0531e84f1e54b1dd491944718c431ce3f1cc3b1ef371ec361db351da311782d174291cb251ca211d51d1d01c1631b14c171c6131c30f0680b0100a1c2091c1051bf01c138940383c0f8240c7d40c7940c75c2173400714036d40c694036540c614035dc035840c534024b403434033b40337e95364533541e3140c2d4032940c2540321ddb204021de701c4021b4021740213e9b124020fc000eda75fd7b45d7f364a6314a62942c1ddbf1c4a61b4a61741f1342c0bd050a40009c1200403b5c0fb440ca740ca340c9fe179d4009bcb79940297c6495e995840c534024b40337e54364533541e3140c2de9a204021de0c1c4021bc900a403b5c03b440cab40ca7d7fa540c9fe169d4009bcb69940297c639540359e995840c53e7a514004f4034b40c4740343e753641e31403294021dc9c1c4021b402174030bc220a40c83e178241f75e4174da7731b87241f7141f6d5186940c6541f61e1658e4152e6d3640429d4227e412340c1dc5b1c44c1bd7b1940c17ddb155110bc6a0a40809c8400e3658e034d41337c8d3641535e033344d2d41329e981c44d1b41513e97125130be110a51609c160040cb5c21b441f9fe039eda79d1b89c41f9bda79951593dc69144d8fcb58de7a58da74de133651429e051fe0e1c44d1b41f13e96125130be0b0a40a09c9300403b5e95b440cabe13a940ca7dbfa54099bcb29940997cb29540c8be138940359e54584094f4034b40c4740c3fe133de75364091dc9a1c4091b40413c980a40283c64824007d44c7944c75cb573400714026d4006940265400614025dc635844c534024b402434023b51137cb2364533544c315122d40229ddb2840b25408214021dc601c40213cb4114020bc600a40201c010041db5e70b4401abc6aa9401a7d05a54019f4019b40197c6a954078bcb08940087c608541d59e0c58401534014f4014be0b4940147401434073f41d3bc9c3640131401294002141d1dc9a1c4011b401175111343d0f4010bc020a4000940005c5bb51bdb4caeab1afa9caea71bca5cae9fcae9bcae971b995c5f9310b91c008f1b58de17591bb58cae53cae4fcae4b1b749c5f47ddb43cae3fddb3b1ba36cae31c0029ddb21e6d1d1b61ce6c1bc5e17cae13ddb0fc600b1b40ac0009c0005c5b0106700e9373e945849c534024b4d937e9236453355103149c2d4021de911c4021be900adfb9d1a49cc65951b284e7c73e4063e8b5840c534024b40337e79364533541e3140c2d4021de1e1c4021bd021ac130ae034940c1de151c43c1b40c174000be140acae951b094c008dda74940c1de131c43c1b404174000bc6a0a 16 6 8 10 2 6) (i - 432) t
        else
          (dagLookupFast 0xd668cf5ccd48cbc6c362b82db44fb2c6b242af0daa53a848a450a1ca97e88f238d0887d57ea570f76dcc5f3b591854144c9e48cf460b3d633950364c334c31872dcf2a0f251424c1238520cb1e4a1c091a0810a60d4d098f04550344008b0002 0x42cabd05a942ca7d05a542c9fecd9e20f9c42c9b42c97d059540793cb0914008fc608dd055f42b592115842c5342c4f42c4bd1a494074742b4342c3f42b3be9d3642c3142b2942b2142b1de9c1c4d41b4351742c1342b0f4000bc230a40009c5f0840005ea3b4d05b242c9b4079342c8bea28242c6dd056bd1167c606342b5dc6e5bea25842c4bd0549d053d42b3be9d3642c3142b2142b1dd1b1c4d41b42c1342b0fc230a4000942c0148482484584863a41d3320b324181c41d0e42b04484584843641d2f486204061c41d0eea382d058042c7942c7140169ea36342c6120b5842c5742c4fd1a4940147d194142c3f42b37ea73642c3542c314012d42b2942c2542b2142b1dd1b1c4011b40117e141542c1342b0f41d0becc0a407094000542b01ea3b4d05b242cab42ca3d059a4019342c8b20c8242c8142c79d1a7340169d196342c61c6e5b42b59ea75842c5742c5342c4f4014742b4342c3f42b3b42b37d1b3642c35d05304012d4012942c2542b21c6e1c4011bc6e1ac6a1920a18c6e1542c13d05114010bc230a402094020542c01ea282d057c42c6dd1a6b42b6542b5dd0549c6a41d1b1c4f21742b0f4000bc230a4000940005484b442ba241d33206324181c4021a484824061cea38242c815216942c6142b59206585214742b4342c3f42b3b5200becc0a40005ea3b442cb3d059a4009342c8b42b8320782d05704006942b6542c6142b5dc6a19205184020bc230a40209c000840205ebc824016948561e4c364012d48525c180a51f09ea3b442cb343c9342c8b42b83ea282d05742037243c6942c6142b5decb27c6e1fc230a45309e6c08484b442ba2484824845851e49484414863a4843643d334181cea3b442cb342cab42c9bd059a43f9342c8b42b832018242c8142c75d1a7342c71d057042c6dd056c43f6942b6542c6142b5dea75842c4f43f4742c3fe9c3643f29e2c2742b21c6e1f42b1dc6e1c43f1be9e1943f17c6a1543f0bc230a408094080542c014a6ab4a6a74a69f4a69b4a697ec4954078bc5f8940087ec46742c59eca584a6534a64f4a64bec8494a6474a6434073f42c3bec9364a6314a62942c2142c1dec71c4a61b4a6174a7134350f40009cb0074000540001c2e00d7b6bd7d4942c1dec71c4a61b4a61742c0bd050a42b59c705842c5742c5342c4f42c4b40c4742b4342b37c6f3642c3542c3140c2d4032942b1dc6e1c4021b402174030bc050addb08ea3b442cb342cab42c9b4049342c8bec48a42b83ec68242c8142c75d1a7342c7142c6d4046942b6542c6142b5de9d5842c4f4044742c3fd053dec53642c31d052f41e2942b1dc6e1c44f1b44f1741e0bc050a41e09c5e0842b0542c01c65b4400b3400ab435a34009bc5f9a40093c5f924008b40283c6482400814007d4547980075c6273400714026d4006940265400614025d40259c635840057408534004f4024bc004a40047402434003f4023b40837d0b3645335e6c344083140b2d40829c5e2840b25408214021dc601c40217c001540213c00124020fc000d4020bc000a4020100400cadb4400ab4009bcb08a40259cac584004f4024bcb0464021dc601cc001221db4d05b3d05abd05a3d059b20e9ac6093d058b1ff8a21c8321982d0581d057dd0579d057521673d057120d70d056d2096cc6069c6e65d05611fe60c6e5d1fd5cec35921858d0557d0553d054f2084ed054b2044ac6047c6e43d053fc6e3b2133721236d053520234d053120030e472dddc29d0525c6e211fc20ca81b0ac19ca81707b1506a0b0190aca8091fb08ca8051fa04eb2831f582ea37dea379ea3751e473e1e71e516dea369e51651ee58ea353e514be5143eb2371d436e1e35e1e31ea32de5129c9d1d0181ccad1bcad17ea2b4d0595c6a91c6e8dd0589c6e85ea258d0549c6a45d053dea73642c3142b2142b1dd1b1c4011b42c1342b0fc230a40009eb2b4ea2b242ba341d9b42b93eb08aea27fea27bea277ea273e0c6fe506bea267e5063ec05842b534844348437ea83641d3542b2d48429ea2200171c4021bd0512e0c0e42b0bc6e08ea204ec1824847d51b7551b6d51b59eaf5843e5743e534844f51b4beb94243e37c2d364283542831eb98241d7148669e4c5feb858ea93651a290161c4881b4860b51a091f582ea281ea279e0c71ea269ea261e50591ed58ea257ea253e0c4fe504bea247e5043ea23fe503b1d8371d336e0c35e0c31ea22de5029ea225e50211f4200691d0151cccc1bccc17ea213ec20f1c00be5009e5005ea201d05a5d0595c6e8dc6e85ea25842c4bd1a4942b4342b3bd1b1c4011742b0f4010bc230a4000940005d056bc6e63c6e5bea258d055242c4bd054942b3bd1b1c42b0fc230a40009ea3b4d05a24019342c8bea282d0580c6a2bd05234010bc230a4000940005e50824846d4846541d1dc241c4021b4021751b83ec1824847debd7b43e7951b754847151b6dead5843e5351b4b43e37c2c364283542831ec18243e794847148461eac5843e5351b4beb83a43e37c2b364283542831484254841d51b131ee82ea781c9c71ea769ec0591ed58ea7531e351c9c4fe644bea747e64431d236c9c31e6429c9c1d0141cd131bd1317e9d0b41a1c1eb58401474853fc180a43509d05a51eaa4c6a8dc6e8542b59ea2584014742c3f42b3bc230a43509ea3b44019342c8bc6a63c6e5bea258ebe4a42b3bc230a45409ebf58d1a49d1b1c4011742b0f4010bc230a427094270542b7f41d6f48667484584843641d2f4181c42b04ea3b4d05b242cabd059a4019342c8bea28242c81d057febe7840169e0b67d196342c61d1a5fc6e5bea75842c4fd054d1e74c4014742c3fd1b3640129e142742b211e61c4011bc6a19c6e1542c13d0511c6e0d4010bc230a82c0982c0542c01ebd82ebc77eb75841d4be294951a43eb93641d354862d41d1dc2a1c4261b42617ebd824867941d7148669e284951a37eb83641d3551a314862d51a2941d1dc291c4261b42617ebc82ebb7bd1a704016948561eba5848553486434863beb63640129e1127486211e11c4011b485134010bc180a85609856054850151a5851a3641c2f41a1c51a82486781e17651a5841c494863ae4c3841d334862b41a1c486044f45141b36 16 6 8 10 2 6) (i - 480) t
      else
        if Nat.blt i 576 then
          (dagLookupFast 0xe64ae34ce04cdcced8d0d356d00dcf82cc0eca08c904c804c58ac349bed2b81baf24a81ca1d99b99969490988ec78d468a0d8610830c7928768a74886f9464ac5aa8506947a3444d430535772c6427d21d6a1a4c178b111a066b038b02c3000b 0x48483ef18252d714846d42b694846552f1def01c4840bea30aef18252d7142b6942b6152f1deef1c4021b4021742b134840b2060a4840952fb452d9a52b8a52f8252d7040f6c42b5c52e3d40019400155200a40008ef08240f8140f6952d6140659eef5840f4740f4352d3f4063beee2340f0becc0a4000923e82d2d81eec69d2d61eed5923d58eec47eeb43d2d3feeb3b23c0b23b0ac0009c0005c6e0120500245b4d7bb3d7b9b24292c008bd808324482d7b71d7b6d24168c0061d2d5d2434dd051d2041cca7130b811ca70f23f0723a06c590101e0042bb5ee8b4234a442c9b42c9745393ee941d812f42b1dea31c44f1bd2119c350a4861de4c1cee8b442c9b4539342c8b23738ee12f42b1dea21c44f1bd221942c1342b0fc340a42c09d7b67da75fd7b2bcae2342c0bd050a40009c12004861debc1c4e91bc370a4861de4c1c4e91bc360a23482d7d69da76123336d7d2dda725d1a0b2030aeea0901d00ee9b44539be6c8aee02f44f1decb1ccd91ad7b120b610238b4d7bb3d7b93e6c8bd8083236822357423272d7b69d7b65e6c612311f22a15d050b2020acd9090b40701c0042bb5ee8b442ca7ee6a542ca342c9f42c9b42c9741e9342b8fee782ee458d815544543e2f4142b37ea3364522d4522942b1dea31c41e1bede1944517c6d154450bc350aee8b442cb342ca342c9bd809a41e9342c8bdb38242c7942c7141e6942c61ee358ee15544543e2e4142b3bdb13a42b37201364242d4242942c2542b2142b1d2241c41e1bedd194451742c1342b0f4450bc340a42c094450542c01ee7b442cb342ca342c9bd7f9a41e9342b83db38242c7942c7542c7142c6dd7f6c41e6942b65e2d4142b37ea7364082d4082942b1de9d1c41e1bedc1944517c6b154450bc330aee6b44c6a34c69b4c693d7d925148bd7d77e333948537ee5364c635d7d344c6314c62dd7d2c4c629514254851dd1a1c426134850bd1a0a51409ed907c3200ee4b442cb342ca342c9bdbf9a41e9342b83ee38242c7942c7542c71dbf7042c6ddbf6c41e6942b37e9c364082dee22442b1dece1c41e1bedb19ee212c310ad81b44a6b34a69b4a6934898b42c83ee1824a6714a66d4a6694a66548961ee01f42c1dd051c4891342c0bedf0a52a09c300042cb5d05b44a6ab4a6a74c58bd7a894048742c59d80584a64bd7d494a6474a6434c53f42c3bd7f36dbf1c4040f42c0bd050a435094350540401c1200d7b6bd7b49d7b41dbf1c4a61742c0bd050a4205f41f3d406364061c41f1140f0ac70364742d42c25c6f1c47417d061542b0f41f0b2270a529095290542b01d0500d7b6fd7f584a64f40c3fdbf364a63140321e2b1f42c1dd051c800138000fcae072260640301c1200484b442c92484824845842b554f54942b42484414863a484364181c41e1aea3b442cb342cab42c9b4049342c8bec48a42b832248242c8142c75d1a7342c7142c6d4046942b6542c6142b5de9d5842c4f4044742c3fece36edf3342c3141e29e2a2742b21d0520c6e1f42b1dc6e1c4081b4081741e0bc230a41e09c5e0841e0542c01d9e584a64741f3fdc9364a629d551f42c0bdaa0a40509c3c0044382443584444944336442244431c4430a4410041eb44c58a50e892218841e82514734c5685145f41e584c54641e36404284332740e2342c2043d1c40b164040a4040840407edeb44c5b34c5ab4c59bd7a9aeda9540b934c58b40483edd824c5814c575ed9734c5714c56ded96b2226a52669404654c561ed860edc584c54f40b474c53fed83eedb364c531d7b30d432f13b2e40429d7a20d421f4041d2201c4051bc0019405174050be9e0a40509ed704ed60022fb4d7bb3d7babd7b9bd7b9322992c5e8bd808322e82d7b81d7b7522c73d7b71d7b6dd7b6922868d7b6522564c5e61d2d5d22d58d7b4fd7b47c5e3f22b3622a33ddd2114f1fd051d2001cca913ca90fd050b2230ac5e0921f07ddd0507503c5c0101b00484b5ed5b442baf42bab42ba7ebca542ba3ea3a242b9fea39e4029b4849742b934848fed48242b7d42b75ea3744846d4846548459ed15842b57ea35642b53ea3524fe4f4524b42b4748443ea34242835cad3342831cad2f4281dc2f1c4281bc651a42817cad16484ee42bec42bd442cc442cbc42bb142bad42ba942ba542ba1ea2a042b9d20c9c402994849542b914848d4848242b744845842b5642b5242b4242b3a4023342c241cd2242b20c6e1e4181c4021a42c124020e42b0842b0451ab4486a2485924868951a8251a584865248642488334862341a1c4881a48607484824845842b5242b3a4181ced5b442bb342bab42ba3211a24029b42b93eca9242b8b48483ed38242b8142b7d42b79ea27842b7520774402714846d42b694846542b614845d48459ed05842b57ea25642b53201524fe4f4244b42b4748443ec64242b3f4843b21b3a428350b33342831ccc2f42b2521a2348421e501f4281d01a1c4281bc641a4281742b134280f484094840542b01ed4b442bb342ba3e9da24029b42b93ec99248483ed38242b7ded27b42b79e9d7842b75ea774402714846d42b6948465c7064e675842b53ea7524084b48443e9d4242835d133342831ccb2f4281dc201c4281bc631a42817cac1651ab4486a24859251a824867851a5b51a58486524f949486424863a51a39424334242f51a1f41a1c4241a48603ebcb4485b3485a34859bd1a9a513934858bec88aed28248579d1a7748571d1a7040a6948561215584854bd1a4a42643e32414863bd1a3a486372173648535d1a3448531d1a308562d4862948525d7d24486214261bcca1942617cca154260bc180a42609c62084260551ab4486a2485924867f51a584865648652485464853e4263341a1c4261a486b4485ad4859a4c68a48682485744856c4855c51d194160a51d08484ee42bd442cc442cbc484b442ba6215a442ba242b9e42c9242b8e42c8a2148842b51e9c504084948441ec5404083342c241c4224181c4081a4051242b08d0506ed1b442bb342bab42ba3e9ca24099b42b93ec79242b8b48483ed08242b8142b79d1b7842b75d1b74409714846d42b69ec76848465c6f6442b61ecf5fe675842b57d1b564094f42b4740935d123340931cc92f42b25d1b234091dc1a1c4091bd0b1a409175241348409ece07522a6210a442b9d4009942b6742b5f4845848436486204181c4001a4b35f5231c4001a5225921058407475224349d3f5223b4000bc3f0a40009d280840005 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0xd250cc19c810bf63bec2b85ab411b286acd7aa4aa4589d1d9b47959788f3845280117b5376d2738d6d1a68d160235e865b8c590a51dd50464ec64c0b498a412238632d2d2a4b280924cd20d01e4a1d4418d2150f10d10e4a0ace0a03078a001e 0xdb38242c7d42c7542b59db25842c5742c5340347db13a42b3720c364282de171925d18c340af1704ee7b4d7fb242ca3d7f9a40393db382d837bd7f77e6663f165842c53d7f4a4294342b37ea7364282d42829e9d1c4031bf101ae161925c18c70154290bc330ad83824c67140c61f15584c64b4033bdf939d7d334851dd1a1c82e1382e0fda70725b0640301c3200ee4b4dbfb242cab42ca3dbf9a4039342c8bdb28242c8142c79f1478dc97740369e656342c61f155ff165842c5742c4f4034742b37d1b364092d4092942c25f111c4031bf0f1ae131925a1842c13dbf114290bc310a4290942c1df141cd81b4d7bb24a6a34a69b5348bf13824a675d7d73f125bd7f584a6534a64b42c37dc9364a6354a6314a62dd7b285342542c1dd051c40213d050a53409eeb08c3c00cae89d7f364a6314a62942c2142c1ddbf1c4a61b4a61741f1340c0f42c0bd050a400094000540c01c120042c37ec9364a62d4a6294a60bec40ad056f42b59e9d5842c5742c5342c4f42c4b40c4742b4342b37f113642c3542c3140c2d40329d052042b1dc6e1c4021b402174030b0230a2670249c8940f6f40c5f4065840f464063640f2c40c2340f1c41f07eeb6748459f105842b5742b5341f4f4844b42b4748443d2d3e48437f0f3641f3541f31e412f42b2d48429d2d2440c1d2651c4021b402174840bc6e0ae8582e418041f7941f714076941f61f0e58f0c49f0a3940c37f0d3641f35e413341f314072d4002941f2540c1df0b1c43c1be431a40c1741f13d06124000be140a40709cfa08c960049c584204949c3649a2449c1c49b0a42000403b440cb241f9241f8a49c89262884038240c7341f684036340c5f4035841f4640f424033641f2c40c2840c2340c2041d1c4001a5331640c0adfbb4caeb241fab41fa341f9bcae9ae7b954009341f8bd018ae1782da773da76b1876ad0160da85b40c59e165841f5741f5341f4f41f4b400474024341f3fd013eeeb3a40c37e133641f3541f31cae30e412f2632e4532d4042941f25d0124cae2040c1d2611c4021bc001940217c00154020bc6a0a40209c0008f0904c8400e6b5842b534844b4844348437e693641f3541f31f012f42b2d4842940c1defa1c4021b40217e7b0e4840bea30ac703642c3142b2942b2142b1dc6f1c4741b47417d061542c1342b0f41f0bef90a400094000542b01d0500e6a5842b534844b4844348437e683641f3541f31f002f42b2d48429f082040c1d2531c4021b40217f070e4840b20b0ae6b82c708041f71f036b42b69e6a58f0651db049e673641f31eff2f4842940c1dc331c4021b402174840bea70af0658474474853ff053647429e96274862141f0b2520a82e0982e0548601d1a00e6982c6f8042b7941f71f026b42b6942b61e685842b5741f4fdaf4942b4742b3ff053de673641f3542b2d40c1def81c4091b4091741f13f040e4840bd1b0a48409f035842b534844b4843b48437f023649a3549a31efe2f42b25484214201d2571c402134020f48401ea300f0182d06804747947471efe6b4746946f61f0058474574744fdae4947447dae4146f3f41f37eff3647435474314742dd062b4742946f254072141f1d2561c46f13cfa114070f41f0befd0a48909e410841f0540701e14004205f4065840636420234201140f0a40c8241f804205f40c5841f4941f3d40c3641f3340c1c40c1a41f1141d0a49a804205849a4949a414203649a2c4201c49a154200a49b0040cb441fb241f9a42095257944748a420892558840c8241f7341f7041f6b0ff6a41f5fefc5e40c5841f4e40f4a40c3641f3441f3041f2f2562e41f23efb2241f20400194001541d0a49c67418584183640c2b416204061c4205f416584163641f2341f114170a49c824208049c58420494203d49c3649a2449c1c4201150f0a49a0040c8241f804205f40c5841f4941f3d40c3640c1c41d0a47400efa82ef98040f7940f7140f6941f612515f2535840f5740f4f2524940f4741f3fef73d40637c333640f3540f3140f2d40f2941f25406214061def81c40f1b40f1741f132501140c0f40f0becc0a400094000541f0125f8225e80d2d79d2d71d016925963d2d6125d58d2d57d2d4f25b49d01470fe41d2d3fe563725c36d2d35d2d31d012deeb29d2d25eeb21ef61d25a1cd011bd011725815d2d13eeb0f2540b24f0ac0009c0005c6e0120a00270b426fb2d7babd7ba3d7b9b26892ddb8b26e82d7b81d7b7926c73d7b7126a702696fddb6118d5bef55926d58d7b57d7b53d7b4fd7b4bd7b47ddb3fd2d3bd7e3726b36d7b35d7b31d7b2d22528ddb25ddf21d051d2091cca713ca70f2660addb09264082600724e0607603c5a0102100d8073ef349db23642c314fa2942b1dea21c4021b402174020bc340adbf1c4a61740c0f42c0bd050a400094000540c01c1200e351f4851dee51c4c61b4c617531134850f4850bd1a0a40a0940a0543401c3200d80824a66d4a66542c5dd421f42c1de4d1c4c513d7a114040f42c0bd050a408094080540401c1200db282dbf7c42c6d42b6542b1dd1b1c4091b409174090bc310ad8d494021dc6a1cef41a24c8224b7cd7b6d24a6bd7b65d2d5d2494924739243272481cd7b17dde0fd050b2080ac0009c0005c01010200042bb5ee8b442ca342c9f4029342b8f42b37ea3364282dc652b42829dfb1923e184280bc350aee8b442ca3d809a4029342c8bef37742b37207364282dc642b4282942c25e171923d184280bc340a42c09ef3824a66d42c5dd8d3942c1dd051c402134020f40201c3800cae8942c59d80584a6474a6434073f42c3b42c0bd050a40009c5f074000540001c1200d7b4142c0bd050a403b441f9241f8a4038241f6840f644c33d41d1c4001a52f16dfbb441fb341f9bcae9a4009341f8bd018a40c83e178241f7141f6d4006940c6541f61d016040c5deeb5c40c1d2401c4021bc0019402174020bc6a0a40209c000840205ef20440c01c8400 16 6 8 10 2 6) (i - 576) t
    else
      if Nat.blt i 720 then
        if Nat.blt i 672 then
          (dagLookupFast 0xced7cbccc656c211be10b857b5cab3c8ad99aacba907a60ca30c9f109bcd96d49507938691498dce881784cd7e5a756470d2695e60e25ec85b8d545d4d9b46db3f1f3dc5332b2f102cc92ac8290725cd22cc1c1b171412140f8a089c03d3000f 0xf2fb44a6b34a69bf2e9a4a6934c58b42c83d80824a6714a66d4a6694a6654c561ee22fee22742c1dd051c4a613d7b1142c0b1c40a44f09c1200c6db440cb340b9bcae9240383c6c824f0714036d4051dc6a1cd7b1af2d122aeb4d7eb3d7e9be6d932a58a2ad832ab822a9742a672d7e71d7e6de6d692a46029f5e22b2f150272131d1d51ccda1b29e1202d0a29d08f2b8329882ee479ee475e7971e696dee46928e6729358ed1371d436ccf35ccf31ee42dca01d02c1ce311bf2cb4dbf99dbf95e1391dbf89f1158dbf49e1345dbf3df163642b1dd1b1c4091b42c13c310a40309f2bb4f11b242ba34039b42b93dbf8af117fdb277db273e766fe686bf1167f285848437ea8364233542b2ddbf24f1120c411c4291bdbf12c6f08f298251b59eaf5853c5753c534844f53b37c483653b35f2a1af2a82486794037151a37eae3653d3551a29c471c29882db281db279e5471db269db26129258db257e544fdb23fed0371d336cce35cce31db22ddb225e6821c9f1d02b1cf231bdb213f230fe680929708f1101dbfa5dbf95db25842c4b42b4342b1dd1b1c4091b409174030bc310adbf6bf115842c4b42b1dd1b1c4091bc310a51b83f2982484814847d4297951b7551b59ead5853c5753c5353b37c4636f298248481429794846151b59eac5853c5753c534843f53b37c45364842529382f1681f1679e7571f285929258f1657f1653e754fe674be67371d236ccd35ccd31c9e1d02a1cdbfa9dbf99e1391dbf6f42b59db25842c4f42c4b40c4742b1dd1b1c4351bc310aee4b4dbfb2f27addbfaa42c9b40c93ece82dbf6f42c6ddbf6be1367f1158dbf4d42c4bf1549e134542b1dd1b1c4d01bc310af258248675f265c51a37eab3653a35c441cf24824856d4861deaa1c4cf1bc430af25824867940371f245f51a37ea93653a3548625c421c28e82f158128d7bf1571e1369f245928c58f154ff154be1347ecf1d1d11cdcb1b0290aee4b442cb342ca3dbfa242c9b4049342b83db28242c79dbf7842c75dbf7442c7142c6d4046942b37ec53642c2ddbf2b42b1dd1b1c4ce1bc310ae31b4403b3524a3e139a42983f23825367942975e137052437c9a36dbf34dca2c29b8229a812957927e711b669290612995929658294572734f26b4b1994718e4328f3f28b3d291362483517a2d2121d1d01c10f1b07c1728a1306d0b0280a28909f228942b83f218242c7d42c7942c75d1a7342c7142c6d4006942b6542c6142b5de9d5842c5342c4b42b43ecd3d42b3b42b37ec53642c3542c314d42d4082942c2542b21d05204021bc6019402174020bc230a40209c000840205d7b67cae3dd7f364a6314a62942c2142c1ddbf1c4a61b4a61741f1340c0f42c0bd050a400094000540c01c120042bb5f21b442ca7f1ea6283a442ca342c9fd809d40093cb7914028fd805fdb35842c5342c4b42b4342b37db23642c3542c314d42d42429db12042b1d2111c4021bcb719402174020bc340a49db5ecdb44b6abf1da94b6a7f1da54b697f1d954078bd288940087cfb8549d59f1e584b6574b64bf1b494b6474b6434073f49d3becd3640725f2024f1a1c4b6174350f49d0becd0a40009d28074000540001c3d00f1f5f5221d2101c4021bd2c19402174020bc400af1e5928358f1d47f1d43d283ff1c3becd0b20f0acfb090bd07cfb05c1d010270042bb5e9db442cab42ca7d7fa542c9fd7f9d40093cb6914028fc638d42b59db35842c53d835142c4f42c4b4004742b43f163642c314352942b1de9d1c4021bcb619402174020bc330a42c83d8082f19784a675d7d734a6714a66d4a6694a6654c56142c5dd7f58d7e36f192b40421d421f42c1dd051c4c513d7a114040f42c0bd050a408094080540401c1200485b5d1ab4f1ba64c69fd7d9d4c69bd7d994a58bdc68940a87d8358d7d4df15364c62940a21e341fee51c4c61bd7d1a82e134850bd1a0a40a09ce30740a0540a01c320042bb5ec5b442cabdbfa942ca7dbfa5f1a9e40993cb2914098f42c8bdbf89dbf5f42b59db25842c4f42c4b4094742b4342c3ff153df163642b1de9c1c4091bcb2194091742c134090bc310a52409c63584024b4021dc601ccab1ad05b5287b4d7bab27aa9d7ba7286a5d7b9f2849e2829cd7b9bd7b9728095c5f8b10b89c008727d85d805928558d7b53d7b4fd7b4b27f49d7b47d7b43c5f3fd2d3b28136d7b31d7b29d2d21d7e1d27e1cd7b1bd7b17dd113cdc0fd050b20e0ac00090ba07c0005c010102600d819dc658dd8173d816bee75842c5342c4b42b37ee43642c3542c314d42d42b1dea31c4021bc350ad7b95d7b49d7b4142c1ddbf1c4a61b4a61742c0bd050af1373f136b42b37ece3642c3542c3142b1dea21cd807342b37db23642c3542c3142b1dea21cee7b442c9b40093d7f73c6363d7f51d7f49f163642c3142b1de9d1c4021bc330a42bb44a68a42b82485734856b4855f42b5842b3642c3342b1c4060a40408d81b44a69bd7b9a4a6934c58bd80824a675d7d734a66dd7d6b4a665d7d63d7f58d7e36f192b4a62942c1d2761c4a61bd7b194a6174c513d7a1142c0bd050a40809c1200d81b4d7bb24a6935378bf13824a675d7d73dc15fd7f58d7b4ddbf364a629f181c4a61bd7b155371342c0bd050a40a09c3c00ee4b4dbfb242c9b4099342c8bece82dc067dbf5fdb25842c4bf144adc949dbf3df163642b1dd1b1c4091b42c13c310a53609c65b44009bc5f8af126bc63584024b4021dc601ccab1ad7b1227bb427ab2d7b9bd7b93c5f8b27982d7b6d2756b1085f2725b27858d7b4b27449d7b4326a422694127736d7b31d7b29d7e1d2731cd7b1bd7b17dd113d050b20d0ac000902500d81a1ee78242c7d42c7542b6542b59ee45842c5742c53403474294342b37ea3364282d42829dfb1925f184290bc350ad7b99d7f584a6534a64b42c37dbf364a6354a63140c2542c1dd051c40213cae0725e06c1200 16 6 8 10 2 6) (i - 624) t
        else
          (dagLookupFast 0x82237f8a7e067acd769174c770136c8e6c8068515f255e825e025d045b4754da544252c651c450c44f854c8c4b84490a458e41cf3e4e3d83369c34492dda28d424d020911f451a931945135811480dce0a0f070c05c504c4044203c202c4000b 0xee6b44c6b34c6abd7daa4c693d7d9244d8bd83824c6814c671d7d6f4c66945761485592cf584c653d7d514a73fdcd3d40a3bf15364c629d7d2840a21e341fee51cd7d1582e134850bd1a0a40a09ce30740a0540a01c3200f15364c62940c21e051f4850bd1a0a82e0982e0540c01c32004205f41658416364152341f114170af0658474474853ff053647429e97274862141f0b2cc0a82e0982e0548601d1a00d83824c6712cd6640c61f15584c64b4033be3339d7d334851dd1a1c82e1382e0fda7072cb0640301c320049c584204d49c364a31f49c1c49b0a42000403b440ca241f9241f8a49c892c9884038240c774035840c4243a41156404133d4033641d1c1131a4a71253f0e40c0a40382403584135240c51153504d44d2c6494033640c2843a27e382641d1c1121a40c0a85db482ea244d9285c8282e77531708355840c4282e392c63650d348561c4461244b118560a82e0880600e7cb441fb341fabda7aaf3aa5da79a82e9341f8be968ae7a8241f8141f71da76f5316941f6140c592c85841f53e0352da7511525053e47dcd4582e432c541e133651429da720e051f1551e2c71c82e1b8560be0b0a82e0911108c93004850bd1a0a4865848511d83584c6474850b2c20af0682485712c35e4861dea01cd7d122c1102e3822e2812df7127f691b7612e0582de4f2d94d24a4717f3f2a63622c2915d211511f2d51d2d01c2ce1b2ca172c4132c00f2160b1dd0a1100907d0506e01033004861de4c1cd806b2be5a42b1dea21c4021bc340a42c0bd050a40009c12004861de4c1c4021bc360a2bb58d1a0b1dc0acfc0903200d80824a66d4a66542c1dd051c40213c001142c0bd050a40209d7a07c12004021dc6a1cc001ad7b122bd822bc7c2ba7ad7b652b9412b839d050b1db0ac00090310042bb5ee8b442c9b42c9740c9342b8fd8133dfb2b42b1dea31c4521b452174030bc350aee8b4d80a242c9b40c9342c8bd8033e172b42b1dea21c4241b4241742c134030bc340a42c09d7b91cae8942c59d80584a6474a64341f3f42c3b42c0bd050a435094350540c01c1200d7b6342c0bd050ad81b44a6b34a6a3d7ba24a693d7b9243c8b42c83d80824a6794a6754a6694a665d7b6443c6142c5d42c37e4d3643c25c5f234532142c0bd050a45309e6c074530545301c1200403b441f9241f8a4038240f6441d1c5291a4001240b0edfbb441fb341fa3caea24509341f8bd018a40c83e178241f7941f755186940c6541f61f395c40c372b1364502dc5f2b40b29cd82740b0bc6a0a40b09dd008c84002b6b4d7bb32b49ad7b93cae8bd80832b5822b370d7b69d7b65cae61d2d5d2b2192b011d050b1da0aca909ca905c5b0103000484b5ed5b4ee4a62a8a442ba342b9f4039b2a390ee451e314948437eb23645235f2f2cc2f1cc6d1a484ee42bec42cc442cbcf11a442ba142b9d4039942b51ece384843642c2c42c2442b204181c4031a42c12de7274861d1d91c4241bc360aed5b442ba34039bf349242b8bee351e3049f383928c38484371d83642435d802c42b2548421c491cc6c1a42b132ac06f115842b1dd1b1c4791bc310aee4b4dbfb2dbfa242c9b40c93f118242c71dbf6ff156b40c69e13672a05edbf552aa54c6f3642c35dbf33dbf2f40c2de132b42b1dd1b1c8351bc310af377ff2a58486574034f51a37eb73643535c4b1cf3782f367bf15784857140c69f35584854bf05364853540c2d4861deb61c8351bc4a0a2a882f1579f1571e13692a755f053729736f1535f1531e132d2a0242151d1d71cdcf1b02f0af2e91cae89f336742c59f34584a6474a64341f3f42c0beb10a43509c2e00d7b632a048f324142c0beb00a4861deb51c4881bc370a4850beb40a4861de4c1cf151c4c61b4850beb30a2a3822a27bf3269f31612a1582a04af32432140b1d60af300902e00 16 6 8 10 2 6) (i - 672) t
      else
        if Nat.blt i 768 then
          (dagLookupFast 0x9ac49985964d94c693c48fd08e078b0c874f84ca818d7f887998790275cd71526fc66e856bcb6b0366d1634e5a25588654904c2242673e8f3bcb394a3511314f2e8b2c0a294b260d238a1e161d04198e19021414114b0dce0c0709c904170010 0xd2441d231548a0b2ff0a5451dc6a1cf431ad7b122fe10305a5303a43008d2fd85d805930158d7b47d7b43cae3fd050b1e90acdc0903e00d8195c6d8d42b1dea31c4c81bc350ad806b2a15a42b1dea21cd81b44a69b4a693d7b924048bd80824a66d4a66542c1dd051c4021342c0bd050a40409d7a07c1200c6db44549bcae8a4c81dc6a1ccdb1ad7b122fbb4d7b93cae8b2f9632f85b2fa582f14ad7b43d050b1e80acdb0903d00d8199e7c91ee782ee45842c4b40343e1941d8133dfb2b42b1dea31c8311b831174030bc350ad7b91da789d7f58dbf364a629cae1142c0bd050a80009c1200db3822ee76f115842c4bdb13a2d638d8033e172b42b1dea21c8301bf3f0ec340ad7d632eb1c4a61b41f1342c0bd050a80009c1200ee7b4d7fb2d7fa242c9b40c93db382d7f6fd836be7a67e6663e4441f413642c35d7f33d7f2f40c2de162bc702742b1dea71c82f1b82f174030bc330a42c0bebe0ad7b91cae89da73dd7f36dbf1c4a61740c0f42c0bd050a800098000540c01c1200d7b67da75ff42584a6534a64342c3bdbf364a62940c21e431fd7b19cae1142c0bd050a800098000540c01c1200f113642c3142b1debf1c5431bc340ae051f4850bd1a0a82e09c32002ee582ed492aa1cd7b17ddb0fd050b1e70acd409cd405c5b0103c004856b42b1c4060a2eb7ff186f19b67f415842c4f40c47c6f3642c3140329e422742b1d1e61c1181b08517d2d0e4030b03b0a42bb442c9a4a68a42b82485734856b4855f42b5842b3642c3042b1c400194060a54208d81b44a6ab4a6a3d7ba24a693d7b924078bd80824a6814a679d7d73d7d6b4a669d7d6340761d7f584a6574a6474073f42c372e9364a631d7b2f4a725dd12340021dbf1c4a617d7b164080f42c0bd050a40009c5f074000540001c120049c584204949c3649c1c49b0a42000403b440cb241f9241f8a49c892e7884038240c73403584033640c2841d1c5291a4a7125420e40c0adfbb4caeb241fab41fa3caea2e7b9d4509341f8bd018ae1782da773da76be165841f574504741f3f40c372e63641f31e4130cae2f1482e5412ddd12b40b29cd827e131c40417cae0e40b0bc6a0a40b09dd008c84002f6b42f5b2d7bab2f09ad7b93cae8b2f482d7b812f37f2f178d7b692746726c63cae6119a5f18f5b2f258d7b4f2ef4d2ec4cd7b47cae3f2a936d7b29ddb2115e1f2ea1cd7b1b2e81922515cae132e5111440dd050b1e50a1170908405c5b0103a002e1822dd772a858ee64be404315c412d436ee635e7c2debc1d1e41ccd21bcd217ca30b0390ad7d8de051fee51c4c61b41f134850bd1a0a40a0940a0540c01c3200e3f6bf3e58486574034f51a37ebd3643535435314291dc521c2e182d8379d8371e7a6915b41f3d372d336d8335d8331e7a2df0629ed21d1e31ccd11bcd117ca20b0380ad7d91da789d83582da4cf15364c62940c21e051fda7114850bd1a0a82e0982e0540c01c3200d7d63e051f2d81c4c61b41f134850bd1a0a82e0982e0540c01c3200f37584854b40343e07414861debc1c85d1b85d174030bc370af4063f36364442949c21e3e1f4a00bebb0a85d0985d0549c01c5100f35584854b40343de841f3d364853540c2d4861deba1c85e1b85e174030bc500af151c4c61740c0fe050d4850bd1a0a82e0982e0540c01c32002dd822dc7b2da70d7d69da7612db58d7d53d7d43f3f3b2a736d7d29da82115a1f2d71cd7d1bda713d1a0b1e20a1160908305c2101037004856b43a274861c4160af3d58485534854b48643f05364853140329159274861d1e11c1151b082174030b0360a4861de4c1cf3d822d8782d7764857140c69f05584854b4034315841db13a2d638ee5332c72b4861d1e01c1141b08117f3f0e4030b0350af3e82f2a58486534294be3d4951a37eb93653d3553d314291dc4f1cf3e824867940371e3c49f3c4151a37eb83653d3553d3151a294291dc4e1c42917f3d04e3b4951a371df3654035540314291dc4d1cf245ff3c5851a37ea93653a3548625c421ce3a0ef15002d482ee581ee571e0e692d358ee54fe0e472d23929736ee531ca12915727f3b212a1202d11f2171d1de1ccd01bcd017f3b0fca10b0340aca105486b44859a4c68a4868248577486584854a43941486364852f4c624485234861c40a194160a53f08 16 6 8 10 2 6) (i - 720) t
        else
          if Nat.blt i 816 then
            (dagLookupFast 0xeb8fd01f982700cd89fab1b4646689ca0d9012d9258c9ac174c327884e4393a5211a382c38e838ef83dc8a3843699ccb218e231425f8cb529565274e4b8c8e24fa89c8b319e5928a43909016aa252042206870c04111c0478002 0x32f88f385842b5348437e5036f4c2cd8024f4582f25584865351a37eb93654735c561cf2436485314861de4c1c32d82db171e9a6932c5f3085828c36db13121b1d1f41cdd31bdb1130480adb38242c7d42c6d42b59db258d805242c4f42c4b40c47f4c3a42b1d21a1c4281bda90ec340a42b37f4b3642c3542c3142b1dea21c3298848459e685842b5742b5348437e5036da92cdb38242c7d42c7542b59db25842c5742c5342b37ea236f23584455342837ec236dd234f4a24f113642c3142b1dea21c334823228130179285711bb693336130e59307582bd572b55324c4f2444b18147175433323f3313b2ab37296362363522e3116b2d160293302532e2132b202191d1f31c11a1b0871732a133280f0710b0470a327093260532501dbf1c4a61740c0f42c0bd050a400094000540c01c1200d809dd8095db23642c314032942b1dea21c4021b402174030bc340ad80824a66542c5de431fd7b19cae1142c0bd050a408094080540c01c1200d80824a675d7d734a66d42c5ddbf364a6314082142c1dd051c40213c00114020fcae0740201c120042b1dc6e1cd7b12323a5321953208d31f8532258d7b4b2e249d7b43d2d3b2951cd7b17ddb0fd050b1f20ac0009c0005c5b0104600d8073d806bf113642c3142b1dea21c42b1c4a61242c0e4060a4a608d80824a66542c1d31c1c4a61bd7b194a617d7b1541f13cae1142c0bd050a80009c12004985f406584174952d3d4061c52d1140f0aeed5842c4bf3f4942b43f494142b3bf4827c6f1c52b17f471542b0f52d0b31a0a42b01d0500d80824a675d7d734a66d4a665dbf364a6314a629d7b2842c1dd051c40213c001142c0bd050a40209eeb08cae0731906c120042b1dc6e1cd7b1231b6b318633175b31d5831352d7b4b2f349d7b432941cd7b17d050b1f10ac000904500d814ddfb4542b1dea31c4021b402174030bc350a42b1dea21c4021bc340a42c0bd050a42c0bd050a400094000540c01c1200d81b44a693d7b924078b42c0bd050a400094000540001c1200dfbb44079341f8bd018ac00414000bc6a0a40009c5f08c8400315b4312a2d7b93cae8b31482313803112b31023d050b1f00ac0009c0005c5b010440048437e503642835428314291dc551c30e82ef56de5665ec31d1ef1ccaa1bcaa170700b0430af468330982ee77d2e17bee779ee775e8b71e6b6d29358ee753ca54bed4371ee36cd635cd631ca51d0421cd7f9dd7f95c708dd7f51d7f49f163642c3142b1dea71c4021bc330af46b442ba34039bf428adb37bdb373e6a6bf285842b5348437ec03642835d7f24c201cd7f12f29824847d53b75f456451b59ec158548575485353b37c5436f4582486794037151a37eb83654735c531c30982db379e9971db36129258db353e454b3083aed3371ed36cd535cd531db325ca41d0411cdb31330c8230b81281711ba6930a59307582f2532e0512774f26d4b1a947190432913622d3115f292181d1ec1c1191b0861706f0b0400ad7b67da75fd7b45cae3d42c0bd050a80009c12004861d1eb1c4241bc360a30458d7d47da73fd1a0b1ea0af440903f004861de4c1cd809530284d805f42b1dea21c4241bc340a42c83d80824a6714a66d4a6694a6654046142c1dd051c4081342c0bd050a40409d7a07c120048a5f54623 15 6 8 10 2 6) (i - 768) t
          else
            (dagLookupFast 0x71eb74da6ac66e096aed3ec99345ba14cf896f6b41d810ae952299fc8a228e0c4048c10a004 0x33f83334823157d2fb792f6752e37327b712706d1b1691926530c582b6532454b176432ae3729b362383522f3116d2d1612921d1d1f81c11c1b088170720b04c0a42b37f2c3642c3542c3142b1dea21cda75fd7f58dbf364a629d7b19cae1142c0bd050a80009c1200d7f584a6534a64b42c37dbf364a6354a63140c2542c1dd051c40213cae07c1200c705842c4b42b1dc6e1cd7b12344b43439527a913428d1af893418533e582f54926f411ab3d30b36d7b31d7b29d7e1d29a1cd7b1bd7b17cae13d050b1f70ac000904b00f468242b7d42b7548459f2b5842b5742b534034f48437eb23642835c581c42b37f113642c3542c3142b1dea21cf4f6ff4f67f42364a6314a62942c1ddbf1c4a61b4a61741f1342c0beb00a40009c5700f3249f3241f271c4a61742c0beb00a33c88db1732d672db16bece3642c3142b1dea21cd7b12d7f584a6534a64342c37dbf36d7b304a62d4a62941f2542c0b1cd0a40209c1200d7d4942c1df271c4a61b4a61742c0bd050a33988f3f7342b37f113642c3542c3142b1dc6e1cd7f584a6534a64b42c37dbf364a6354a63142c1dd051cf176b4021de0c1cf4e1af4d1233fb433eb2d80a3d809be179333d8a31d7f3147b2fa772f4732786f26e6b1aa671916330a58d8053d804b2ad3729936d8035d8031e172d33b2021c1d1f61cc641b33a123380e04a0a337083360430982ee87dee875e526ded55929858ee857ee853e4b4fe464b32d42ed5371f536cd735cd731ca61d0491cd8077d806fdb35842c5342c4b42b37db23642c3542c3140c2d42b1dea21c4021bc340ad8073d806bdb23642c3142b1dea21c4021bc340a48437e5036d8024d804942b1dea21c4241bc340af4b3642c3142b1dea21c 13 5 8 10 2 5) (i - 816) t)
def s20Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 448 then
    if Nat.blt i 192 then
      if Nat.blt i 64 then
        decodeNode 10 23 0x62407e643008c6e0118d03b310076633009e881a30e03431a8689400d8c421a188034318804c3c0c8c5601189c0249e05c0400b8c42013d102961c05292c0a406a149880024a404e34300866e0100302418a044010088666010cac0200803e3270092780e8c7c0218d804f4406862a013d101161c82202605987008a4b011310026631044c40088c5002021804037008066010cc00c0158040270092780418f00800f80401b008026010020040078040090080100080fc00 (i - 0)
      else
        if Nat.blt i 128 then
          decodeNode 10 23 0x3100fe02a1f927a3a24b0743100e831e1d063a3a0138740210e803e1d004c3a002074007803250139e882730e44e61c09c93d1392582701306c0060d6621139e883498804e1a709c63c198684270cf84e19b09c332139278308ca84e49e0ba3341746382e8c984e3100b663c160c602c18905818f09c6201586342701384e02109c03e13804c270c505000f09c01a13801200bd1002621804c39009e882400984861c00494300926e0124cc02496804f4410587020a4b002 (i - 64)
        else
          decodeNode 10 23 0x897e6202292905da520bc18a17634e228c405c8cc88a18a16e3242d46285a8ca88a7a215a6202c8c7856b0e0b031815ac382b8c48568c508a31015663d280c425498f0a031014e6312806785018f4a131e142620288c62508c50a002111404c2786284e80d88a49a92cc4026925a4b24b09731012e02a25927845a4d48f62012692d23cc40488ca88f01411e93c238c40458c508c01a11602622802600c940747a20e8c381d125842a4fc744a08fcc4c20925a3f30e07f (i - 128)
    else
      if Nat.blt i 320 then
        if Nat.blt i 256 then
          decodeNode 10 23 0x3101fe01e3f8c78452520fa4961f693c3e8c62453d10f761c1ee6302292787918f0f249e1e66203c8c4c452520ed4961de93c3b52607698948a7a21c4c38389258711880e83189c493c398c42711880e23101c631e388c48452550d94a41b293c3652606c98f0da3181b46243680b06c98848a7a217e92c35927e5fa504cf6261a692d33cc40688ca8cf01419e93d2fc09c5f8134bf31899604c2fc098648104bf02017e04c31806a5f8130c20201840343080525f8074bf (i - 192)
        else
          decodeNode 10 23 0x31027c3144f80688f98f13a3122746204e803c8fa4f13249e26e6204c8c609998c13418a2660344c803a8fbd112461c24892c490c629218812418a256331490c78948c552461c24a63149406a928c512400e23e93c480c409000612000423e01b0040488ec9408a012236f442298704524b11849f9149414458988aa4b51161c22462044805488a4f48a4961152504318908619210c327114649228c788499088a31f114948414c408298f48a7a21fcc383f92587f1880fe (i - 256)
      else
        if Nat.blt i 384 then
          decodeNode 10 23 0x31eaf093c5f1278be98817c318af06205e0662bc0c51780158032505c1e88b818817019aae004e5c0084b80079700138020305ba4a0b180c16c7a22c693e58de88b424b16849e2c632558d258b2a4f16418a2c601f0064a08fbd111f61c23e93e47d27a8fbd115261c2a4935549880aca4b5524962a492c558654a924b1533102a602a5492788fa4b11f312a3e93c534020a698811f49e29632947c09c8f98f14802123e314518038a280f91f49e28603547d8709f18c53e (i - 320)
        else
          decodeNode 10 23 0x4b7e3140064a0da3125b461c36892c6d0c92da2521b8318b686206d0692da0c51b40218020486ca4a0ca1921b07a7328f49650098d6bd1194627328c38651258ca3d21a831f328620698c7aca3d119d62133ac38675258ce98a59d49a33e621674c40ce98f194310336631650c40ca24b19849eb2e33d650c78ca8c519401b80325060de88c1b0e18349eb0692c60cc7ac19881831a130693c628682c181398331e30c62061803cc1988184004306033005e88bc30f978 (i - 384)
  else
    if Nat.blt i 640 then
      if Nat.blt i 512 then
        decodeNode 10 23 0x273f40427e807cfd0099fa0093f400e7e862a00bd11bf621b7ec396fde88fa0099f461c37e9436fd26edfa4cdbf496b7ef447b5870f6a4b1bf61c3d6c487a8c86df98ddbf31a3cc620798c66dfbd11de61c3bc635779280f09885de018bbe620778c62dfb0f1dc315b7e6276fc020ecbd11d649e3ac040758c42dfbd11d161c3a292c74406ae89881bf021b7e0376fc010e680cdbf015b7e0276fd258e4a4f1c719238e01f6fc068e20021c400db7e0136fc01edfbd11c0 (i - 448)
      else
        if Nat.blt i 576 then
          decodeNode 10 23 0x8c74f448ed8711d8c563b18a4760108e864e00c9423101846ef448c527d18bd123349646693c8c404b188c7c0192843ef4487d8710fa4f61f49643e62987c69d0f8d0a1f18a44e01089867d0fbd122418a43e63c88009910988220008c3e31b0064a0fd3d15fa019434029869e88fd30e1fa49642e93d7e98910a013214496bf492c7e987107b0e2104a441e64e7e8c84fd3d120a61c41631c828c7cfd18d9fa7a240ac388186390298c9fa49e40662a7e9e89009899fa (i - 512)
        else
          decodeNode 10 23 0x318cfa6209f40933e8d0c019284e4f4e9c9e893930e2724964e46209d8c7b3918c6723104e403d9c866e00c9424e7a749cf449398712724f64e49649c642938c83270d3a4e0064ce314938c4132804a4e3124c204c988c413080464e7a249ec4293d87127a4b24f318c9e62093c67b278c664f3244aa6249540992a8c564f61c4a06319400832800765018a49e01093866600bd124761f48e63d91cc6323988247018c8e32b0064a11d3d123a31ac7434e8e86851d188240 (i - 576)
    else
      if Nat.blt i 768 then
        if Nat.blt i 704 then
          decodeNode 10 23 0x31880203caf9e895c30fab861c576c3cae06635c00c6b8315803250ac1e8958193ab032156031dac1259588076b0313803250a75e8b4e8042ac7a253a934aa927d4ebd12a749ad4e93ca7409d4e810a9d7a2540c3da818715018caa002053a01ea740254e9884017a2512c43a2587344bd129700952ec38a2528744a4de897a2524c38a4925944810e8901bd12f44a3187b4630e28c01ad1201fa24027449880019284fac499f58713ea52a7d61c5069489f52593e99267d (i - 640)
        else
          decodeNode 10 23 0x18a5fe01cbf80937e990c019285f0c38be067b7c00f6f831b803250b95e9d72bd12e5620dcac38b9528572993ae531adcac38bb4c637698d2e5620dd6620b95259748c76e50265ce92cb9803b7298cc017a2580c43b01e8970b0e2c0321d80637b01e896d30f6da61c5b4642b68c6b60250ad64a05ac030b58c43603d12d161c5a2031b4404b689882c061c59e31fb00681658c52cc00859631bb0009964b0e2c531058a92cb1866362807ec0020582314b0803960806ec0 (i - 704)
      else
        if Nat.blt i 832 then
          decodeNode 10 23 0x92866cf4ecd809d9b01333c01366c01ecd80999c806b3600966c00ecd987200bd1325021e4a037c940679280af2502665e027c95e899601072c01364a01fc9409994806f25009e4a00fc9401392b0e001624e3ec38c7cc938f8d271f024e3e9430058718b98831c31ee2e314c680218c8cf71701ee2e9370064a1883d131062162094ec406538800a710499802f44c3925a00bd1307621e0ec39c1de898400cb0861c60e92c0058937eb0e3046245fa048c098717e8d26fd (i - 768)
        else
          decodeNode 10 23 0x1e8800c94341324e82349d04093a0b10c01 (i - 832)
def s20Tags := dagTraceTags s20Mask 256 (dagTagBases s20StockWords 0x3ffc03f1f38786cec7e3e1505532c327663acf2756980695ddc0ded4aace2b1c3f03c3898267468d8703c67605884ab636abc6c3170ae006cb94b6d2a6fb11b030fa33ef615471e9f491fd9fe28987d551efe7b464d7ea7ef3f601a21a7ff7f30ff42a1fda8f4f902b6913619534b76e2f35beabba793d899d2b3e39f5aaf85d08e612449b5e36416e11f90b33ad01fd36d44f3286e659f6baf615a3f196adb53e1c0935db9a27c9cce8c901d22d331f3c167e1d90bd138f7f380b3bdbcc4ff5 0x89840d803de2800e00d2e050445080617a10414018ac129144c0d8d4a844290cff57e6e142ffdff93f29bff7e3a16fbe14bfe6f5b7d3692efbb4b6fa97fb91f12401806d42005060bc050ea68009270001aba635e6518066b93c0000123bd6f36473727246055ff23d291f27a7a1a75e00a68fabae716d2ebb332e2875bab0dde4e45ad2ef7edd4a5bdaf34cb7b7d7e6b6d48daa9fe75fb7fbc35de3f5b6a99d3f1baf2dd09973f5e42d5dbb5be838bf7dbb7255f0ddb25dffbca33f8bcd5ff3 256) 11 s20Data
def s20States := dagTrace s20Mask s20StockWords 11 s20Data
def s20Active : Nat → Nat := fun i => unpack 0xde759de7d9de759de759ce539de7384e779ee779d2359ce719d67390e719ce4395e7380e779ee779c016bce72bcaf9bc8719c4719c0209d6799c6749de719caf39ce761c8721c0739ce749ce721c07d9f07c1c67d9f671144719e0719c6759c6719d2759fe7d1d877956761ce7c1d8799d6759d6740367d9d0741f0741c0741f0741d0741d0741e8761de5c1d2741d057950559f0741d00415074036751d00d1f07d1f40d174701467b9fc7a1f87f9c67a1c2761c2f19d6749f2701e27d9f05c1f87c9f27e1e058dc6719c67195e519767c9e0701f67f9d27c1405a1e6701c8701e1799e2719d658160781c0559d6759c054940521d67c1e0799c0719ce779ce739d6739fe7b9ee739d2778de761d07c1de178567d0567505015050159d6748da3685874150548d01405444056750500000004050141ce771f0779e8799c8709d8721c2f19d6749c0721c8701c0701f0719667d1f07c170519e0749d6721f0781e0559ce74010551d6759f0500367c9c0749de739d6759c87c1f07c1c6781e0759c0701c0779d674050149c8741c0501c07c160759c0759de759d6759e6701c0379de748ce50048719d8721c0721c070170781c6761d6741d0701d07617074150501787a1c07415078146581c07014078140501ce759d0721c07413051160721d6701c0791d6759c0149d6759c87c9f07c1e0749c0701c6319ce339cfb384e738ce739ce3387e7b9c6338ce139ce3291e7384e1d9de7b9d00f1de7384e739f67f9dc7d1f47d0747b84c1b8767d0767d9f67d9f4739dc7c1e0709927e9e8779c8721c6711c4711c6f19d6711e17c1c6519d47c1f05c17674170581e0759c6731d65d1d4711d43611675144051464591c51164711445114475144559ce539f40d174710e4711e4791c4711d451156759c451124510c4491247914471144791645100451004710644100451146599e4599c4700d273856721d45d9f07007454010041b0781d2740c0349d3b384e751d035840140d07c1501481014040d0000501405114058170589367c9c03100010140100c4101c400044411c01110450057719c4711c00000000044759c004980600000000000834759c0000001000c13840220c000000481644009670140511c4701c07110459124559d01404050140501447000a7080a14010668402100000014268c0211887000000900000004114000000000000000441184611c4701f6799cc751367d1c005100000347d1e4791e4391767b9f4799e6791f6799c87b1f4791c00d9e4719e4791ce1b9e6791c47d164711647916475074111c4191e4791e67b9f67d9e6799f6791c0319ce758ce51048719d4721c0711c07c1e0719f47d9f47c1e07c1d45d1f4581787a1e479146591e0711607916050144739d4059e4151c8711c47c160791d6711c0311c4510407116058140191ee791e4791c471144511e4791f6791e6700401 10 i
def s20Check := dagGuidedNode s20Mask s20Goal 838 s20Chart s20Cuts s20States s20Links s20Active s20Sample s20Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 838 s20States #[] (dagActualLinks s20Links) 0) s20StockWords 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block0 : treeBlock 0 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block16 : treeBlock 16 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block32 : treeBlock 32 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block48 : treeBlock 48 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block64 : treeBlock 64 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block80 : treeBlock 80 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block96 : treeBlock 96 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block112 : treeBlock 112 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block128 : treeBlock 128 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block144 : treeBlock 144 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block160 : treeBlock 160 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block176 : treeBlock 176 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block192 : treeBlock 192 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block208 : treeBlock 208 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block224 : treeBlock 224 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block240 : treeBlock 240 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block256 : treeBlock 256 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block272 : treeBlock 272 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block288 : treeBlock 288 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block304 : treeBlock 304 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block320 : treeBlock 320 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block336 : treeBlock 336 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block352 : treeBlock 352 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block368 : treeBlock 368 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block384 : treeBlock 384 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block400 : treeBlock 400 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block416 : treeBlock 416 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block432 : treeBlock 432 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block448 : treeBlock 448 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block464 : treeBlock 464 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block480 : treeBlock 480 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block496 : treeBlock 496 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block512 : treeBlock 512 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block528 : treeBlock 528 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block544 : treeBlock 544 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block560 : treeBlock 560 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block576 : treeBlock 576 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block592 : treeBlock 592 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block608 : treeBlock 608 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block624 : treeBlock 624 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block640 : treeBlock 640 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block656 : treeBlock 656 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block672 : treeBlock 672 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block688 : treeBlock 688 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block704 : treeBlock 704 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block720 : treeBlock 720 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block736 : treeBlock 736 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block752 : treeBlock 752 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block768 : treeBlock 768 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block784 : treeBlock 784 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block800 : treeBlock 800 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block816 : treeBlock 816 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block832 : treeBlock 832 6 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Blocks : treeBlock 0 838 s20Check = true := (@treeBlock_merge 0 416 422 s20Check (@treeBlock_merge 0 208 208 s20Check (@treeBlock_merge 0 96 112 s20Check (@treeBlock_merge 0 48 48 s20Check (@treeBlock_merge 0 16 32 s20Check s20Block0 (@treeBlock_merge 16 16 16 s20Check s20Block16 s20Block32)) (@treeBlock_merge 48 16 32 s20Check s20Block48 (@treeBlock_merge 64 16 16 s20Check s20Block64 s20Block80))) (@treeBlock_merge 96 48 64 s20Check (@treeBlock_merge 96 16 32 s20Check s20Block96 (@treeBlock_merge 112 16 16 s20Check s20Block112 s20Block128)) (@treeBlock_merge 144 32 32 s20Check (@treeBlock_merge 144 16 16 s20Check s20Block144 s20Block160) (@treeBlock_merge 176 16 16 s20Check s20Block176 s20Block192)))) (@treeBlock_merge 208 96 112 s20Check (@treeBlock_merge 208 48 48 s20Check (@treeBlock_merge 208 16 32 s20Check s20Block208 (@treeBlock_merge 224 16 16 s20Check s20Block224 s20Block240)) (@treeBlock_merge 256 16 32 s20Check s20Block256 (@treeBlock_merge 272 16 16 s20Check s20Block272 s20Block288))) (@treeBlock_merge 304 48 64 s20Check (@treeBlock_merge 304 16 32 s20Check s20Block304 (@treeBlock_merge 320 16 16 s20Check s20Block320 s20Block336)) (@treeBlock_merge 352 32 32 s20Check (@treeBlock_merge 352 16 16 s20Check s20Block352 s20Block368) (@treeBlock_merge 384 16 16 s20Check s20Block384 s20Block400))))) (@treeBlock_merge 416 208 214 s20Check (@treeBlock_merge 416 96 112 s20Check (@treeBlock_merge 416 48 48 s20Check (@treeBlock_merge 416 16 32 s20Check s20Block416 (@treeBlock_merge 432 16 16 s20Check s20Block432 s20Block448)) (@treeBlock_merge 464 16 32 s20Check s20Block464 (@treeBlock_merge 480 16 16 s20Check s20Block480 s20Block496))) (@treeBlock_merge 512 48 64 s20Check (@treeBlock_merge 512 16 32 s20Check s20Block512 (@treeBlock_merge 528 16 16 s20Check s20Block528 s20Block544)) (@treeBlock_merge 560 32 32 s20Check (@treeBlock_merge 560 16 16 s20Check s20Block560 s20Block576) (@treeBlock_merge 592 16 16 s20Check s20Block592 s20Block608)))) (@treeBlock_merge 624 112 102 s20Check (@treeBlock_merge 624 48 64 s20Check (@treeBlock_merge 624 16 32 s20Check s20Block624 (@treeBlock_merge 640 16 16 s20Check s20Block640 s20Block656)) (@treeBlock_merge 672 32 32 s20Check (@treeBlock_merge 672 16 16 s20Check s20Block672 s20Block688) (@treeBlock_merge 704 16 16 s20Check s20Block704 s20Block720))) (@treeBlock_merge 736 48 54 s20Check (@treeBlock_merge 736 16 32 s20Check s20Block736 (@treeBlock_merge 752 16 16 s20Check s20Block752 s20Block768)) (@treeBlock_merge 784 32 22 s20Check (@treeBlock_merge 784 16 16 s20Check s20Block784 s20Block800) (@treeBlock_merge 816 16 6 s20Check s20Block816 s20Block832))))))
theorem s20Known : Known s20Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s19Stock) s16Stock) s15Stock) s13Stock) s8Stock) s7Stock) s12Stock) s6Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 12 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803085220904369 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xfff1ffb11d11fdb1
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s20Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_127422__k12_aux

open PEqualNP.Outside.V_meta_127422__k12_aux in
theorem PEqualNP.Outside.V_meta_127422__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803085220904369 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803085220904369 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
