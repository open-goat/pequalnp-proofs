import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127163__k12_aux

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
def sGoal : Nat := 0x7f4ccccc704c0000

def s0Mask : Nat := 0xaaaa0000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 2, 3]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 6, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [9745, 271895, 534043]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0xe86c3a170986426150e87c3a190e854261b0985c2611, 10)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x55d6d326d355d07dd45315d365d25d365d36d355d 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x13381b4c3801 0x6f1aa601bc629806f18a6013d1f17b5dd534bd0b129094150108007 9 4 5 3 2 4) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4162901100e (i - 0)
def s0Tags := dagTraceTags s0Mask 10 (dagTagBases s0StockWords 0x338ce0c7 0x2b45ab26 10) 5 s0Data
def s0States := dagTrace s0Mask s0StockWords 5 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 4 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0x505000005050000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 3, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 4, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [9232, 271386, 552984]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x70301c06870181906824101d0682418190c0241a, 9)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 9 (dagTagBases s1StockWords 0x7ab903f 0x409daa9 9) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 1 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0xa0a00000a0a0000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [9745, 271899, 553497]
def s2Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xa0a00000a0a0000, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 :=
  dagShiftLower (width := 64) s2Move s1Stock (by decide +kernel)

def s3Mask : Nat := 0x88008800880088
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 4, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 4, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [9751, 271875, 542211]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x66170980c4e170985c4e07198dc4e37, 7)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s3Tags := dagTraceTags s3Mask 7 (dagTagBases s3StockWords 0x15f515 0xeddf 7) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x0 1 i
def s3Check := dagGuidedNode s3Mask s3Goal 1 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0xaa000000aa000000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 2, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [14879, 277017, 553497]
def s4Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x200000002000000, 22), (0x800000008000000, 20), (0x2000000020000000, 10), (0x8000000080000000, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 :=
  dagShiftLower (width := 64) s4Move s3Stock (by decide +kernel)

def s5Mask : Nat := 0xaaaa0000aaaa0000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 2, 3, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 8, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [9745, 271895, 534043, 815641]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x7a371e8c47a171d8dc72351c87c72111987c66150e8fc3a350e85c7a1f1d864663f198d426311d85c721b1e854723f09864661b1985c761f0e85472310985c3a19098447a350e87c72191e8fc763f1d86c6637198c4261b, 39)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x65ddd31dd365d2dd365d35d365d155d6d307ddc5317ddc5317dd453165d5d3065d5d327dd453055d6d326d355d04537dd07dd45315d365d25d365d36d355d 0xdd3479ffb6f3df3c79c7965dd7dffbffb6d3 0xaf8c6646260503020100 5 3 (fun i t =>
  (dagLookupFast 0xa8398884a7c45b15244473483211cb02d001 0x162b6229800553453c54bd72752711924229088cecf4a34c7731c4c6d317544d30bca297095ad95a0405500a40dc3b646d51b1d0bd2a5408551dce7119b804e00f0a29009c80d001c8015af4c7128a4a102cc4cd953454810194029004527731c506d4174e3d00b04290054c7322b427729c486d217444d08f402c10a40250050cac49d107319bc65f113c23c20b062b009c017001020000f 12 5 7 5 2 5) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x34a6211620192c732916345315131413142008100f0 (i - 0)
def s5Tags := dagTraceTags s5Mask 39 (dagTagBases s5StockWords 0xff8f7ba2fdfcf8f1d7e381e0412d008c3e3ca1f 0xd86388226c0a9c5d13e6f7ed674da5aad35c8bd 39) 7 s5Data
def s5States := dagTrace s5Mask s5StockWords 7 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x17d28b649 3 i
def s5Check := dagGuidedNode s5Mask s5Goal 11 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 11 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 11 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 11 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xaaaaaaaa
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 3, 4]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 7, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [9745, 271895, 534043, 796163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 7 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s7Mask : Nat := 0xa000a000a000a000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 4, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 5, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [14879, 277005, 548367]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x7a2d1e87c5e1f0e8345e2d1e8fc5e0f0e87c5e3f, 9)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x17efb5d17ddb6f2fefb5d0b6f7dd 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8f956b290007 4 3 5 2 2 3) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s7Tags := dagTraceTags s7Mask 9 (dagTagBases s7StockWords 0x7775455 0x46596cf 9) 4 s7Data
def s7States := dagTrace s7Mask s7StockWords 4 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x0 1 i
def s7Check := dagGuidedNode s7Mask s7Goal 1 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 1 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0xaa00aa0000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 2, 4]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 5, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [22057, 292415, 548415]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x7a2d1e8fc7229178b456291d8fc5e3f, 7)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xa79fef0ffdb6f2fefa79 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b64520d0007 4 3 5 2 2 3) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s8Tags := dagTraceTags s8Mask 7 (dagTagBases s8StockWords 0x1cb48f 0x8f5a3 7) 4 s8Data
def s8States := dagTrace s8Mask s8StockWords 4 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x0 1 i
def s8Check := dagGuidedNode s8Mask s8Goal 1 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 1 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 1 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s9Mask : Nat := 0xaa00aa00aa00aa00
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 7, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [14879, 277017, 539149, 808459]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s8Fact, s4Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x1d82c722d1787c562d1586c560f0e8fc3a2d1e87c723f158fc761f1582c3a0d1c8647a2d1d86c7229158a43a1f178fc7a3f1783c3a19178b4763f, 26)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x17dda6b1a6b7dd0a6b7dd2ffb65d3fef35d 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x5184c8681 0x16a629405f1561f0564bd010800f 7 3 5 3 2 3) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4163501101e (i - 0)
def s9Tags := dagTraceTags s9Mask 26 (dagTagBases s9StockWords 0xfcfbeef0f5f5523851faf0e2ab 0x53616ccabca7577f51eebbe279 26) 6 s9Data
def s9States := dagTrace s9Mask s9StockWords 6 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x79f 3 i
def s9Check := dagGuidedNode s9Mask s9Goal 4 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 4 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 4 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 4 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s8Stock) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 11, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [9745, 271895, 534043, 796163, 1066499]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s6Fact, s9Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x7a191e83c7a051d8a4760f1c83466291982c5e091780c5625158645617118043a0109884261f098147a1b1d8b476031c8945e1b1581c4e1b098d476351c85456031382c463f0983c5e17158244e15118b446190e8dc7a211e83466190e8c43a250e82c72091588446351380c460f1984456371387c560d1186c46150e81c4e291789472111c87c7a171783446251185c7237178a466211d85c661f0e8a47a151181c76191587c460b098dc26151d82c2601198543a111781c4e05138843a0f0e814722d0e8b43a3f138d44e3f098c472210e8d47a251583c2607138b47a291c8d47a310e85c5e37158b43a09118a45e0b0e86c66351e87c4e0f1787c663f1385c721b118c476371586c46371e8dc46211985c761f0982c723f158fc26191986c3a0d178b47a2d1582c3a151180c4e250e87c7231098444e071c8a45e0f1c86466310e8647a3f1e8d45629178fc26171d8fc66371d86c4e370980c261b, 155)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x555d6d305dd6d32de76d30c537dd15d36dd55d365d355d6d31fdd0633de765d55e7b5d1dd365d1fdda6b265ddd317fb65d15f365d25f365d17ddb6b26d3d5d36d3d5d35d335d065d2d335d325d055d1d335d305d07ddb6f36d395d26d3c5d3b675dd2de335d165d1d3065d1d317ddb67365d5d347dd45327ddb63365355d37dd86737dd96725d325d125d5d3125ddd3025d5d315d325d1ffb65d17ddc535de7b5d27ddc5337dd4533ffb65d56d3c7907dd2d346d335d0de70d356d315d0de72d31de70d3065dffb36d31dd46d31dd01dd6d32de70d326d315d2dd365d02d3de726d31dd17dd06317dd16727dd0632fd365d07ddc53035d6d30fdd86327dda6b0fdda6b07ddb6725dd55317dd55327dd553145d7d307dd55325dd4533de755d37d345d17ddb631b677dd07dda6317dda6317dda6b36d335d27dd86327dda634de335d045d6d327ddb675fef0d33dd365d165ddd3135dde33de335d37d355d15dd9674de755d15ddb6706535dd0ffdc7326dd45316dd4534d670d325dd65327d355d26535dd15dd65305dd6532de72d33de72d307dd86307dda6b07dd65317dd96307dd96307ddb6b17dd86317dd65327dd45327dd9676de70d307dd4532de765d35e7b5d4fef35d17dd45327dd86725536dd15536dd26dd5530c796d335e735d45e735d045d7d315dd45305dd45305dd5531dfb65d2dfb65d27d345d36d305d005d6d326d305d4de72d33de735d4de70d316dd55336d3c7906d315d06d35dd27d365d37d365d6de735d035dde75de72d328677dd115d6d311dd6d31de72d336d315d46d315d015d6d32ffb65d46d3c7908637dd18637dd05537dd15537dd28637dd36d345d26d345d2b677dd17dd86717dd96707dd96707dd8671fdd4530fdd45356d355d255d6d345e7b5d0a6bfdd06d355d16d355d265d5d334537dd24537dd04537dd14537dd0a6b7dd45d365d165d5d318677dd19677dd15d365d09677dd08677dd1453fdd0453fdd4de7b5d5de70d34de735d155d6d3055d6d3065d5d35de735d26d355d35d365d25d365d46d355d36d355d 0xff35d3ffd5d3ffb653ff96d33e30d3fe71ebde71ebfd30e35d30e7dd30efc7925dfef3e7fef3ebdfb6d32eba796d30ebff96536f3de70d347d6fbffda7967dc7967d3eba79dd3479dd36f96f965dfef3dd5d3079de71ddde715dffb6f33e7df36790636d345dfdd5d3fdd5736d35ddfeb2e3ffb5d3ffb6f9de3879fe71ddfdd653dd345ddf355ddf357dfdd6d3ff965dde796bdd355dfdd553ffb6dd7dd679ff3c7935d6797d30e7a7965db5d4537d30ebd630d3d73de7d7db6ffdd453df3c7935d4535d30ebde7ffb5d30e39630d355d67b55d06bfe71e3fd30e75d30efd5d7fb6d30e7d79453c735e76d30e3a630d3c79a6ba79c736d30ef4530ef8630d365d067c7965d679863d79a6fff36d3d5d36fb630d3d79a6bc73de7ff94537d30e3ffb6d3 0x302cdf106c83084228a5155017c7408f8fa11f3e067c515812b09bc081d66e823609b8036c02d03d9015805600eb839555ac0eb89162e26553eb8ad654aad559a8b2495405ed35500be0235f5e5220a202857092e500402b8546a789c31a9a34a06a70f8aa89a10557142e15a851513006583ca014c66a6c4058a1b17362a400056ab1f143f240c055b901900f1c0039987000146029230145368606026934f009e0f3b12700508e320f350cc5c99c2008264025c018002f8004980c388008201200239601a60200fea409fc4808878fc54a5414bc7a00c6b051f349d144228007973629032a26a04c509816b00d6f1ac0383b104204e4083b380687404e964033ad6d00d4b4a1c80380700c8055402aa15500c4009161037336c8601653040a084210d4255843407660e041401c804342120108020b2095a12c41188030075a02bc1d6822d40007eb8016802c014c000128019a8000236ac1c0052a204c0200c9081a9012a02a00438227014c64940920323070046880108380050006000500089023e10780ce819c03363e682020404020806640090018002e10581ca8001160a2c1058a0b80172608480488090071e0238006840c081600281c18983160630240040381020a04040c2818702060c004000701000a00181c1820501080e0c001000009020200100010000 8 7 (fun i t =>
  if Nat.blt i 528 then
    if Nat.blt i 240 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xccd1cb85cb02c692c5c3c503c092bbd3b6d4b34eaae2a78da606a28ea0889fc39c4e990d97479293882a83147f107b10765372506fca699966cb5de45c85585153544c1d4753444c3b643693329028a8219c17a81588130a0d96071a005b0001 0x4002ce0a56102e9e8174b4021fa000ed02c3b82a1c40b8da05c5d03a270000f4000580b429000138020740002a00161000728001f4038e20102100e6c80412400c12011c1000de02d6e40036201181002b602c5a4009c807ce100e6c8163440b1820588100032800154000420001100282807364000020056100282807364002ce0a56100c9e8004b40223a0010d0087e8003b0151c80a47d0263b81a1c4030da0185d02c268180f40004a00014064b203158c0727e0012f0048e02e45c0021e008ff000760301d0178e60906f0482f80e13c008780ac2c0501580009c0002a05a0f051048177d40bb4a05d95012c28165dc13ac60914b0489481743c12212028ef0003f82515c0206a0582c0401480f0940282a0620902ec08185840b2920592902c748183640b19a058810303e8181c4090ca000210120881683c1441205df502eea8177140bb6a05da7048d081765404b0a0597704eb081753c1229205d2f0489481743c12212028ef04c6d8253340290a058770303880f13c0688a0143d02c160250a40284e0001d00a0b8040340280a00609008e08006c40230201cd902c688163040b92205881000328001540004200011002b0800524001d201cd90003280411400c12011c1000df8236e402302004e403e708073640b18205881000328001540004200011031048185840b2920592902c748002740c0fa02455002b08004d4039b200609008e08006c4023020052403e908073640b1a2058c102c40800194000aa00021000088188240bb020616102ca48164a40b1d2060d902c5e8092740c0e20486500410800044022c2010d90366081b284020e2020290380080182402382011a1002b0800524002520010900e6c8093040114206c9c0384c8001c4000b200055000248000d4000520000100307822824003ea059e5002ea80071c04b82005b4044d880069400b2a00187004c08015dc10ac20594c046a48014b010a520050d0027601e3a40c1be080d902c6a0203440b18e060c100a5a8052940b12a0608403a408011b0040ca0045f00c2a8010b40084806c210020b80004c0fac204d4f03ca48014b400a1e06d090027681a37c0e9b204cd5026628182d40c94a068850023a8011b4008ba0043d0021680105400ace07d61026ae8015340027a0052d0008e8014340d1be070d90266a8133140c16a064a500236801174002ce0796100c9e8004b40223a0010d0087e8003b4098ee0687100c368061740b09a0603d00012800054042ce0756100ea68074f403a5a01d1d00e868133fc0e1b201cc500e5381a28c0d10201c7500e368071740989a01c2d0321280059c0dac20193d000968044740021a010fd000768131dc0d0e20186d00c2e8161340c07a000250000a801824023820118100e6c8163040b102000650002a8000840002601964032b180953c07a7e0192f0128f80643c049fe018ec0306d80f3100b986018a700c4201520c0c8e80587301e3780f17c0c09e05c3c0061780609c0302805005000de8005f400ac200149000948003a4041b20088100038800124000720020c0250480475c0139a041c5020db80e6b40234e0099d000cb80063c0b2c6009450209f8004940223e009170007380b3640818e008c1000538022840010a0087700e388091b4048ba0404d0041e8000bc04852000250000a80001c01002011150006c8043040210201c730047b80b3640818e008c1000538022840010a0087702a388171b40b8ba0404d0041e8000b008052000250000b80067c042c20094f000a48014bc002520050f0008480337c039b2058d502c628022d40194a0047700c388011b4008be0004801e2080183c01c12009e5002ea80071400b6a001a5002cb8006440030e00981002ba80337c039b2028d5014628022d40194a0089500643801204008ee01871002368011740089e000490021f8000e40141e05209020fa8096940132a04185004bb81358c072960392902a8780e424011de0009f0021a8050bc078520142500a0a8148240134200981028b080352401a1204cd900e588092840492200c490061080383c09412009f7020f080275404b8a00db5004d28036540130e03981006bb8115840129e0054a000978014a401a1a00cef0027400b36c0219a014c7002568051dc078e20146d00a2e80513c000920143f0081c8030bc0085200c07002008018240238201181002b080052400252000e900e6c81230401102000710002c8001540009200045000148000840003a00001003048047040230200561000a48004a4001d201cd900c60812204000e2000390001a8000a40003a0001100307803824003ea03de5002ea80071c01382005b5000d380268400b2a00185002bb80858407a9e00149002978004a400a1e001090027681137c039b203cd501e6380e3040796a03ca701a508052540290a00474012388010b0040520041700a098000340080e00001000b380c5840229a0313d018968044740021a010fd0007780b3640618e008c1000538022840010a034770143880c1b4060ba02c4d0161e8000bc04852000270040e8000540000e0080100307803824003ea025e5002ea80071400b6a001a5002ca80061c013060017c00cbc8015dc042c20294f000a48014bc002520050d002778003a4029be01cd900a6a8053140296a014a500a4a80521c021020047700c388011bc028d600065002178000a40080e000010110480770403b4201cd900e688073040396201ca1003048047040234201cd900c608062840008a000350000e80003c01c12001c5000d38026840030e009800086c8053140194e004a100643801204008e800c71002378001a4008be00059002278001240087e000380a2b205058027a981313c096960374701b218044fc01c7604d36024988110c006652027280069080f874074380261b0120b80304c0141e01a0b00985001c2400a0a002012222c90fd60876a642d4f214258ecd1c756862003f0ee1d90d8d8826623f3301c5948cb4a0356423d81d1e68e0c806c60c2e1691308d878a602c43c140f80904d02815004002000001f 16 6 8 11 2 6) (i - 0) t
        else
          (dagLookupFast 0xd5cdcce4c8d0c491c012b52cb092aec7a7dc9cec91ec8fc88ccc871781d57e8d7b4d76d272d06ed06b8d636161485e0d5a8e565151d250464dca4acc474e448b3f163b4f380d358a30942ccf298d21221c92185114ce0b66094805ce0389000e 0x44e090678419a11358419490642418e91336418bd091f4187109074000d0383c4a09027dc41e10275425c5036d409a50365409870e6040d773b584094f01528012f014a40d0d033bc04e85f36c10cd053140ca73b27414745e1c4146d05174144f00124143f040e40c2f010a40c05088241de1077042161075241d29073a41cd9072841c9d022341c71071941c59261141c290182411c1046040561005240129003a41cd9263040881001c40065001640049001140029000040609047041181015840149004a400e90736418c1262040071001640055000e40035000a4002100074060f0382401f52479405d50071c09c1016d401a70268405950061405773a584914f00524052f004a4050f0042404ed2537170d92435490c70e30490b52429cfca1052541485011d16c71010fcf83b000d4042c5a0a404270007404173e044040700004060904684019c576640561005240109003a41cd9092840071001a40065000e40035000a400210007401610036410c1042041c71040a410110059c316104534853d214b4111d0043410fd003bc00d92131c08c10029c08a10021488773d1c4846d211742c4d0b0f4002c570a400250005c080d0001c08010183c0e09007d425e50175401c5016d401a50165401870260c017c565e405773a584294f00524052f004a4050d013bc00e90537cf4d90535414c5052d414a5052541487042040474581c4046f001a4045f00154042f000a404270008c001d0101c000099832620b007dc05e73a75c01c73a6dc01a48168ce9947b64c01846360ce9749758c054c9552ce92c8c4ace90c7642ce8ec603a24cdc8f36cf0d73c31c04b46e2cceca46c28c04973b2117480891d208733a1b1a86b3a171985b3a131644b3a0f154390067420d9022040071001240039000840011026740d61025240929023a40cd9032744c7117124583902084081338770e1bf1667ce561025312149014b0c929014314ce90337cc4d91635458c5022d40ca4522040477061c4046d0117c003b000413963145311d4b034b0c52b0343c0cef35370f4db2835ca0c7142dc48a71221c8874191cc0c6f0317c0c3f030bc0c17025fc08af022340877071c45c6d17174404d020f4002f090a4002500054516733584615d185340d3d144b450ed2037c7cd92035480c520214803f3959139631357c214f0b4fc212f0b47c210f34370f0db2735c9cc7132dc44a7211d06073081bc205f0e73c918f015bce1611747440ff1336c38c11729c38a10221c4035160bc3c290f0942417005fc21611053c09490143c0109013b10cd91729408870219c0845010bc18290109404150382409e10774441811633458bd022b40c9d131c45c49160e40821020440a0f1482c39e11075c09d11071c39c1106d45da5026544185025d108db242b45ca72427c388d0221c047d021d12871171bc90651717c90551013c3845020fc0435160bc3c290f09428150277401bd0067420d9022040071000e400110337cdcd91635458c5022d40ca50321404771e1c4046d01174043d010540e09027841dd1106040ce51633458bd022b40c9d131c45c49160e40821020442167375841d3d074b41d1d0743408fd083bcd87d071dc6871071b41c5d16134603d030940c14485911d630e4fc012f0247c010f023fc00ec461d11473241bc905f0e13c043c230b05c2b0009c0015076742161074a41ccd072b41c710382409e11060458cd162f408ad032744c71171240821107345d9d17634417d025b40961103d408d91030440a1020d41829168245dc1165845d49174a45d09172f45c9d091f45871101140035160a4381d0382441a1035840949024a40909032740c7d061c44069001640e0f3582409f44374459c5036d409a5036510583345810949164b0c1290343c98bc0b2746077191c4446d0517100483f08ccd610853cad49084bcc9091f3b420df1d36420d50831460b51f2142075141b47c3d1f59ccd6108574214d084f4212d0347420df1c36420d50831460b5141b42167325841d3d074b41d1d074341c771a1c41c6d0717cc5643d58c1d4f074fc1d2f0747c1d0f303f0f0db07310bcc307290ec83201d05873071bc1c5f26130102f2f0940609016b4019d04604017d015840149004a400e9083645881001c400650008400110182401ed16734019d016340171015840149004a420d9001c40065000e4020c3982411d7027345dc5176dc91ad0461c097d005dc016c385845d3f2e41410ff023dc2cd91731c08c10029c08a1002145877071c45c6d17174244d090f4002f090a400270207400150001cb9bf08584094f00524052f004a404ed0337c1cd9173545cc5022540c85011d0887101134043f0007401672d5845d3d174b410fd003b458772a1c45c6d17174784d1e0f4002f230a400270207400150182411c1006c41181015b404e50736458d11630458810019400550008400110183c0e091779405d50071c09c1016dc01b10069c09a300670d599016540185015d458df073645cd7243445cc7243045cb51729c90a1152580085011d084710113c0045010fc0035010b0d0290109c001d0105c000d0277401bd0067420d9022040071000e400110337cacd91635458c5022d40ca5032140477291c4046d0117cb049010f40415038241dd1166f44181162f40c9d131c45c490208421672b5841d3f2a4d41d2d074741d0d023f41c771a1c41c6d07174584d0309 16 6 8 8 2 6) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0xc84cc4cebc23ba47b515aa2ca64fa34c9f509d8798d3950f8a6b822181047e4b7c487b837949741573436cda6bc4698961df5f895ad356d0560354c553c4510b4b96494940e23d0f32e92e132d0429101ded1acc174e0e640c480a4802de000b 0x1088241ddd077041db1076841cd9073441cc1072c41ca1031140c1d0182411c1006c411a1015b404e50736418d10630418a100114003500074000d0183d22090279405d50071c01bd016d401a70268405970064401870260405750337238d930354bcc5022dc38b10329c04a1022540c870120404748d1c4046f001a4045f00164044f00124043f000e46d611b36470c11c2046c711b0a41c010182411c1046040561005240129003a41cd90930408811c1f22c79001c40069001940039000d4002900044000d0000482d100a240679009a406590092402292082405f10174405b1016440571075841559055241539054a41509053a404d101331acc90130404bc692e404b1012b168a901284049c5826404490111c0041010e40434090c4042101072281901044040f0002406090470401b104684c924784841cd90634418c1062c418a100114003500074000d0182411c1006c411a10736418d10630418a100114003500074000d0182411a1046040561005240109003a41cd9372844c81001940059001240045000a400010458410d91b2846c81041c420291c00406090468411810158401490042400e90736418a11b2721499092040071001640055001240035000a400010182411810158401490042400e9073640081001c4006500164004900114002900004060f4782401f50679405d50071c25c1016d1f9b10069191a1016540185015dd1961065322149014b1dd29014318509013b21ce91337c68d906351bcd10631c3cc1062d418a45e284149505214044f06114043c860d404248407404148303404050083c02090475c09cd1071441b70e6b411a70267401970063c3161104f4111d043fc08f70b36440c70230400a7022840085021dc1c71091b4245d10134083d000bc2429000940015000147cd90830420a11f1c41ddd035f42161075241d09073a41cd9073441c650311200410158401490042400e907361f4c90419400450036410c10420c2cdb4530400a7452840085000b1f429000940017006fd11610253c0149014bc0129013bc00e903371fcd9173545cc47c2a408950321404747e1cc006901134043f02074d96131364d40d3259d0d6102574c94d334f4c92d33474c90d333f4c8ed03371e8d934354d0c5022dc38b10329408970e2440c85321d1e071321b4c85d32134c83d32584c4d90634418b10182411c106511e141014141cd9063040045000d4060f0382409e50175401c5016d401a702684059500614057701511e5433a3940cdf07364c0d52f31408b50329c04a1022540c85011d1dc71011bc00690117c005901134043f0b58c09290043c0909003b4002c720a4002500054096714584415d10534b91d0243440fd023b408df4236c38c1102d4b8a70e28408852d0b1c4290f09424150259c516110534b11d0243440fd023bc4cdb0e304b0a70e28408852b0bd0429090942415005841129043a44d611336418c106204a83529584a4d928304a08113821c9c9135841948715041929063a4189d001f1c079270d40a0f1482441f47572425a5026544185025dc4d630e521d1430e4a4550f0e42408ef24271cc9b011f4142c6f0a41425050545209027045161035240d291336458d1073040c490383c4a09027d409d5097140db50269c39a1036540985035dc45610253c054a004bc05290343c0509033b1b4d9053140c873b1f414770f1c4146f241a40c5f00164144d050f40c2c3f0a40c050182411c1015840149004a400e90736458c1001c40059001540039000d4002100074060f0382401f50f79405d50071c09c1016d401a5016540185015dc21610f53c0149014bc01290143c0109013b444df4036400d50f31c90c10f2d43ca5052541485011dc0071010fc003b000d4042c6b0a404270007404170004404050182411c1046040561005240129003a41cd900331a0c9003042481001c400690019400490011400110003401610036410c10420401670c584114d04474010d043f400ef0b36c08c10029c08a100214002c680a4002500054060f0382401f50979405d50071c09c1016d401a702684059500614057708584294f00524052f004a4050f0042404ed0537c1cd90535414c70430414b7002b19ca90129c00a1052541485011d1a4710113cf849010fc0035010b06c290109cf823000740405007b409cd006f405ad005c40561005240129003a420d90220400710473419ad045f4016d0058411450049411150039400d9043041081071c410290083411d70273441c5106dc39ad0469c099d0065c018c6558c0945104fc01250447c0915043fc08f70036440c70230400a7022840085021dcf471091b4245d10134083d000b190290009400150001c0801088241db1076841d25073641cb1072840c1d0182401b10468405250736418a100074000d0183c0e090279405d50071405b50069405970064401870260405773a4140cdc6236428d50a31408b50329408950321c0481011d18471011b4045d0113c0049010fc00391482409a1026045161035240d09133641cb10928424910308 16 6 8 8 2 6) (i - 96) t
        else
          if Nat.blt i 192 then
            (dagLookupFast 0xd10dcf47ce83cdc3c9d0c552c28bbe51b6deb195ad90aa0ea2dd9ed09a13955390d28f078a1486108486814d7f877b517987751270926bd36ac4694667c6611b5e8a5a12564f4a313faa38db2fa52722231019e5174a10da0e0b0bc9090b0024 0x10182411c1006c41181015840149004a400e9001940055000a4002100044016133274cc7cbc1e41c71470e41029463651471440a40160bc2e410290059cb56104534111d0043410fd003bd40d8bd30400a500212ec81000b1a029000940014c559311630253c091f0043c08ff003b30cd8c130c00a4bf28c0084be0b2e82b0009c0017000119c010182411a10158401490042400e9073640071000a40021000740609046040561005240129003a41cd902204707c8b1e40071000e40035000a400110003400010183c0e09007d405d50071405b50069405950061c0981015dce9610253c0149014bc01290143404ef003acf4d9053140ca5011d2e071011b4045d010bc002901012dc010182411c1046040561005240129003a41cd90930424811c1f22c79001c40069001940039000d4002900044000d000046e091c78471a11c6446d611c52471091c3a46cd91c34470cd091f46c711c0a4241d0800406090470405610052401290736498c1002b40071001240045000a4001d0000482d100a240249018e402292082405f1017440591015c41d6105524151901452d5110142414e91c392d0e10136404d1013340481011fc0079011c40439010d2cc312082401e1006842161395240d091b41289010136404d10133404a10127404710116404550182411c104604c905073650cc1432c4109102204707ca01e40071001a40065000e40035000a40011000342209077841da1085841d49074241ce9073641cd1073341ca107274248d071c41c59071541c29070741c110082411cd096b4119d045c4016d005840105043d400d9043041081071c47035040a410110403410010058410e9071c47035040a410110403406090470401bcad6e411810139298e10736504c102204707ca11e40071001a40065000e40035000a4001100034160942704e5614352505293f3a424d9091f42471091a42465090d4242926044480d0900401610036410c1071c4102904004060901584014907364707d001c40039000d2a831000a400110003400010058400d9043041081071c41029040040609047040561005240129003a41cd940304707d001c40039000d2a031000a4001100034000101584013507364707d001c40069000a40609007c411c1046040524a6484050507364fcc102204707ca01e40071001940039000d40029000440e090278471d1106040d61025240929023a40cd90933424bd3c2b40c9d061c42439020a40811020046e091c78471a11c6446d611c52471091c3a46cd91c34470cd1b2846c9d091f46c711b1646c551c0a420010458410d9041c420291b58471351b1c470691b0a41c011b584f89d1b1c46c293d0741c011b59d3d611c534713d1c4b4711d1c434f0fd1b3b288d91c31284c11c294ec84a02046c74851c4706d1c174244d090f46c2c1c0a4f0253b054ec074e00401610036410c1042041c711c0d4102904044100d04004060904604017c9e5e40561005240109003a41cd91b2742481001c400590015400490011400290000406090470405610052401290736448c11b2740071001640055001240045000a400010183c8a09007d425e50175401c4ae70405b50069405950061c0981015d2c5610a532c149014b2b1290143404eca53a414dcaf36414d505312acc1052d414a5002541484a42028c7c9f1e40474841c4046ca91a29c6501174043f000e27435010b06c29010516c109c034040700003de0cf682c01f70479ce9d700713a5c33a6dc01a73a65c0184d460ce974f558d354cf252ce92ce54ace90f3a3b324e8ee373b0db3c35cf0c4e330cf0b73c29cf094c6232e48b3a212d880e21d36c733a1b36468d819ce82c660a2c8049b0040ea501a1406670c9840644659048209017c405d1016c40591015c42161024e40d29034240ce90136404d10130404b1012840481010e048310104c000b4c8240df74b7c481d74874481b7036c481970364481751459cdd613a574e94d034fc5139144bc492903474510f1242450ed2037d1cd92035c0cd12031c0cc1202dc0cb12029c0ca120214803f030d4801703034820f4c8240e05207d405e52075405c70b70481b7446c405a700684819514592496139574e54d034fc4d39144bc452903474510f3b42480df4636480d70834480c70830480b73a2c480a73a2842209077041db107684c5247a48450e5073641cd1073041cb1072840c45030d40c1d03034060f4b82409e50175401c5016d401a70268405970064401870260405774a411e5010337258d938354e0c5022dc38b10329c04a10225c38910321c0481011d22071011bc00690117c00590113c0049010fc0039038244181035840949024a408e9031f4187110124003914b441e99029a40e59029240a29148240df1037440db103644154514491b521144117d011336444d10530494b10528414910312c04410308250191f82421e10874421c1085842159085242139084a450ad141942209077041db1076841cd9073441cc1072c41ca11482409c1026045161035240d29133641cd109304249103084220f378241df5077941dd50771c1dc1076d1fdb10769cf5a1076540d84925841d4c8e5241d2f074a41d0c6242244e90737c68d90735d00d10731c1cc1072d170b10729cf4a105254504c9011450274907 16 6 8 8 2 6) (i - 144) t
          else
            (dagLookupFast 0xc758c09bb7e3b391b00ea7e1a685a2519e5095a391cf88e4819d80457c1178cd754e720d6e8e636d608b58a04fa44b90488c454d3c253bc13a463a4036ce360331533140310130042b9223611fce1bd0136210ca0d4e0a8b094504150304000c 0x13ab441e9909a242649098a4e6090a7c3a1d0d264415476350415250741cf501053654cd1513341490f0224147105124142905083bc190859db561075341d3d074b41d1d07434f0fd083bda4d90731d38c107294ec874e20420776c1c41c6d08174244d090f4202f310a4ec253b054ec048b004220f378241df50779da1e1077541dc5076d41da73d6841d950961dad610753cf549074b41d0f3d42cf4e90737c68d90735d70d35a33414976a2341c77071c4144d070b2bc290509da42349073b4190182405ad016341181005f40561005240109003a420d9002b42481001c40049000a40021000740609007b415cd006f401710158401490042420d9002b40071000e4002900044020ceb82411d70273509c5096dc11ad0469d659d00653a961424f4111f0041410ff2e39c00d94131c08c1002940087022042477681c4246d09174244f02114003d000bc082900012b8011ea0505410740504890206401672d5855d3d1e4b4111d004347877671c4786d1e174784f02114003d000bc082900012b4010182411a104604056d013941cd9002b300a9002850481001c40049000d4002900084001d0183c0e0a0079405d50071c09c3006f39db9016d401a5016540187026040574e837cf4da00354bcc76130800b600298009700232fc890121c0081011d39871011bd586b55194042f000a40404ac004160942604e56143524fd09563a424d9092b42481091f42471091242435090a424210583d9a093f7d415d50971d89c1056d425a5056542585055dd95610a53d91490a4bd85292f434bcef573ad8cd90529c108d052141474e41c4146f601ad7c6505174144f04114143d050bc102905012ac0120b440289019e40249008a48209017c405d1016440571075841559055240514be4440509053a404d10133368c9011c40449010e40434b30c4042901084041f000640161332741c71470e410290182411a104604c925073650cd1552c400ace12a400a1432040071001240035000a400210007406090468411810736400acbb2a400a109204007100124002900084001d058250981395850548d142424e90936424cd092b4247129124242909084241d0182411a1015840149004241cd90033550a1001c400690019400290000406090470405ad015840149004a400e90736424c1001c4002900044000d00004060f2282401f50979405d50071405b50069355a10165401875e604057746584294ce0524052d014334109013b37ce90537c68d90535414c5052d31cacba2a404a4b82841495052137881011d1a4710113d7449010f37435010b210290109d7420dc0740405018240561005241cd9002b40071000e40035000a4002100074060f0382401f55279405d50071405b500694059500614057708585494f56524052d0143404ed5337d70d90035548c5242d490a55225d588d012140477561c4042cda0a40404a9004060f0382401f54079405d50071d65c1016d401a5016540185015dd6d614053d5549014bd55290143404ef553a544df5a36400d54031d60c1052d414a54025d548d012140477551c4042f000a40404a70040609016b4058d04604017d015840149004a400e9083640881001c40039000a40011040040609007b405cd005c40561005240129083640071000e400290004402090473401ad00634117d005840105043d400d9043041081071c41029008335e090475c09cd4271401b7006b411a50065c018d046140177005b35961424f4111f2e41410ff0039c00d94131c08c10029c08a10021424773d1c4246d09174244d090f4002cd50a400250005400070200334014e9054141074034c88cc0a408190182411a1006733d99046041cd9002b400a0d1204007100124002900084001d005841c71040a401672d5853d3d004b4111d0043410fd003b538773d1c5386d4e175384d4e0f4002ccf0a400250001c0800cd2246d611b1c46c29070040609047041181015b404e4cc3741cd93f30408811c1f32c79001c40065000e40035000a4001100034060f0382801e50175401c70270405b50069405950061c0983005f33979015d348df3d36800d52f31d5cc2002d800a60025c008d0121c0081011d34071011bd5465010bc0029010132801088241de1076841d91085841d49074241cd9073441ccd071c41c290808d38190182411a10064411810158401490042400e9073642481001c40049000d4002900084001d0183c0e09007d405d50071c09c1016d401a5016540187026040577005cce9620053c0149014bc01290143404ef003a320d90531c10c1052940474c71c4046f561ad5465010bc002901012d401006f4019d015840149004a400e9001c40039000a400135458d4d49014bc31290143404ed011dcb471011b4045d010f4042f0c0a404150159d5161004f4052d00474050d011dd4071011b4042f0b0a42161312741c714d1141c290059d4d614b4f4012d04474010d043f400ef511f53074c21c52c6d4b17d485949135203d000b2f42900094000702004016100394007d040a401670c584111f02454010d043f400ed000b300290009400070200 16 6 8 8 2 6) (i - 192) t
    else
      if Nat.blt i 384 then
        if Nat.blt i 288 then
          (dagLookupFast 0xff88fb51f225e9a2e64de0d6d8e0d19dc961c415bc5fb51daf18a6639fda981f939289a885907a6d778b705d699b670a638e604d5e485c4858115686530e4f4f4e054b0c474f448b41cb37a92e26275b1e64162114c50f9506a40602034b000d 0x1012c202364205e99c8d010e2101640c1484001014121070404b08414908252104923c9084109011b210304205e99c8d010e2100e4041a81829080020383c6b04809f5013aa0971406da809a501b2a026125ac080d749fac2025327ca44ed2c99a52034340676480eb249b2053125e5680ca50190e012023e3e81474990e2051b40a2e8084c8e892050fc001c80c2c1f85203012cd065960b00bee0175c08e38edb700b4e3b65c02c251d831dae96458c02a658d48afa59554ac76878ececa21d16236c786252caca90e94d1cc78378f05f1e0994112c761e2d83b1d8586c0a28002470010037a0067400be8056100292004a40074820d92a902001c4002a800290200225a9403438328100cca019144104805f100ba2016c402b8821612aa92253a4026c804808d0f2011c4022c8045500872010a402099c60912bee4b7c440eb80dd11036e486c440ca881752dace3758402ae8954f3b292254f44a968e91d1d21a5b3b4406f80cd91010e031f4403b91c71100be0316c062a8803d1005e030a4400a8820f38c122581440fa805e7003c22075402e2881b500b4a20654b6b39ad6100aba2553ceaa48953d12a5a394747286880df1d1b2201d20e388805f040b65b15440178202900c1e4b82448f2805d50038e0270402da801a500b2a0061402bb8e924882464a3944a6f8f4d9001ae0234448639b8c11216a24294704a8e085008ee001c40216418290082e5604caa0680407000025bb440f4c97a89124525b8244af8979d130b622551ce8a08952502a0a5b3640249800892d8e253164a22a89049088520508411078de0903bea0779c7af081dd503b8a076d40ed281d9512b0e6b5840ea78f54903a5e3d4a40e878f4e9039b90c3640e4b8f48d038e9051c40e2f9705b2d0aa251340e17900290284e0c58408ae9913d0223a043fcf272800df001b204354c863808c10216a0029c0450810950010a5e1dc7a389906d320ba09134121e8002c8205200094000b9640d0000e0200c18b09893d0223a043fcf273800d93118e023040053808a10010a5d1dc7a389886d310ba09134121e8002c8185200094000b9e80d0000e02004010780209023ae0274c04e644dc90238a646dc04d99b9ac893560c584c89e8111d021fe7939c006c990c7011820029c0450800852f0ee3d1c4c8369905d0489a090f40016408290004a0005cb20680007010020159c96b09915d00a9a004f402968011d00a1a003f40276978df3c1b200354c862990b53214a66254ca4280477000e2010b20214804172a81a0101c00008060f01c16007c4c8f2805d50038e0270402da801a500b2a0061402bb9dd44882825e37c7a6c800d53218e6e304c85a990a53192c00214023b8007100859000a4020b9540d0080e00004b90481dd12cb025c584aaa4955292a9d25c364aa66974ad00102081f4b8389445508092160a41210964012ac1e76824b2fa965d7013a25971cdce0965b52cb4a5965412c2955773aac25953cdca49652f372525943cdc85000ef3a1b66e2b4b2539cc8d0290a551d21c389646f370ca591740a27810450287a550b1fe14890250282e580340a0389001044120768410b081d4903a12073a40e6c81cc10397a072c40e5681c71038d2071940e149701d00c1e0382400fa895e500baa0071402da801a500b2a0061c04c0805771d2c22553c00a48052f00252014340277800e92d9b90c3644a6a894c50296a052944a4a8048700102011d106388046d008be5616caa2a8044f00096001140217800290084e0008c000e80407000020182408e08056d009ca07364aa608007100072000d400148001100c1e48824c0f2805d50038e0270402da801a70033a0165400c280575309be3d364006a980c737182602d4c05297c960010a011dc00388042c850520105caa06804070000220b4401448026900cb2008a44104805f100ba2016c402b881d612aa92254e44a94894e9009b201204023e16c79008b201151b42880429008420107c000c80411104120078410b097149009b201284024e80471008ca011640304811c100a4901484648281cd9021a2553040038800390006a000a4000e80011044120778410b081d4903a12073a40e6c81ca10393a072340e3881c65038b2005840082800d902182042040e388102902022005840082800d902182042040e3881029140220082408e8811cc82392046c4aad640da9022e2005b400b080105001b204304084081c71020520404402b081cd9000e2000e400148001100c12007c408e09794480a8201391fc7081cd92a982001c4001c800350005200044b904811d12ab825c584aaa4955292a9d25c364ba569707d2e0e209194261a8582913022015840e6c8007100052000740304811c100a48fe4840e6c954c1000e2000e4001a800290003a000440304811a1023020158400a480109001d207364a85084c81000e2001a4003280029000020182402c68056100292003a40e6c8007100072000d400148000100c120470402b08014900252003a40e6c898c1000e2000a400008060f23c12007d44af2805d5003890270402da801a500b2a0061402ba41d6112a990652402964012900a1a013b1fa7496cdc829b2003544a623fcc10296a052944a4a96c85008e8831c4021e3e8387e06a010b0d614804247d83a01051f408804048cc191882c00fb9c9e71d3ae0071222e18e9b70034e3a65c00c38e9748bac6725322ca58e92c87a563a43212858e8ec8a9b91436c006b9c8c486986722dce4538f0971e10e3a1d216384202c7c8563a051b2083600f1d0086a0040b52806847550201994032235a4110412017c402e88059100ae2085840aa48051462a22014240a74804d9009a201334024180079008e2010e40214804130001671824b4fb92df1103ae0374440da8819701b22205d474b38dd611d2ba3a53ccca48e93d1d25a3a47c068a311111021e034247476880df111b22035c066980ccd1010e031f4403b80c711007a200bc4414880170181a2083ce3048e605103ea0179c00f0881d500b8a206d402d3801a11032a3959cd6b08e55d1ca9e65524729e8e52d1ca3e3a45186888810f1d2122037c8c6c880d7041a65b334403b8207110058b10a410b08c49d038e24d1140e148016729ac24b4f400968111d0021a043f400779c07d260e8f41c4963692c5f290b243134861e8002c708520009400038080100c1e4b82486f2805d50038e0270402da801a500b2a0061c04c0805772520a3837c7a6c8e0d51c18e64304705b9bcb11c14a3825cdc498008c799120121c004080474700e2011bcac35954650085e000a402022c0012bb72585040b04909c11cac241521e29434ce90497a091c452328242904802038240ee88418101ac2025240494808e90497a03274103e81871010520200 16 6 8 9 2 6) (i - 240) t
        else
          if Nat.blt i 336 then
            (dagLookupFast 0xf599ca87550635dbe236e3ac074fe19b912a3622cbfd277a0c89d68a2a8a4e1c9b05321244847848d09180a282430885050611d0f339a601cb62940b241034505e28bc017022c085608a81150029044c1898012821b28168000b 0x86a09033021a58426a484d09099ea133a4346c9accd098e2020a40c0084e0f45c12067d40cea819c50336a0669290d08199504b0a135dd14b08194ca8a92064b40c8651909029d9503ad126da18cd0290a061dc1e388144d0287a060b2641481424a783a130529c068140535ace88584d0ae9a14d3427a684b4048e9ad0d341fe813e4d6769acdf439b268354d063a00c13416a03294d04a9ac87401026b1dd0c389cc6d390ba6813cfa249ac3d0185e850a4d6024c40135c1e88824d0fa9a1c53436a02694d6ca9a18740b026b5dd0eb1a0148a6282684bd009480d0d359de803a4d63ba1871388da05174d0279f4493587a030bd0a149ac04978020382404e680d8d08302025f406b08094901252023a4066c9a0ad01102131c420248003901052100040704809ed2ab7a016b404b880d6101292024a4066c9a0ad01102131c404148081109c12067340cd68117d09ada135840c9281905099b2063040c4084c71340ca060a4050652a09083ae0e73420db839ad2134e6e67404cb8018d0830a025d292b1a11252123a103fd0473804d90818e0e304de53838a10110e831c4122fa04450107a090b29014824250482a0201c1c0084e090334213364d666818710305200074260680e090830203394066c9a0ad01102031f40c388404900072020a404088080d01c1e1282404ea825c501b6a0269406ca8098707302035dc926c814c74015a051d28c388146d028ba0513cdc2480c3f00072030bc021480c04a28025c8240cd8965812e2c255524aa94954e92e1b255304d056800812e0e26e1542024818450b05200084b200972092ab825c584aaa4955292a9d25c364aa609a0ad2a9025c1c40032808390986a160a44a089560f3b412597d4b2ea965c737382596d4b2d2965973fb2209614aabb9d5612ca9e6e524b2979b9292ca1e6e42800779d0d92c98e6e304b2539f8a33e91a05214aa3a50c711209e001140a1e9542ca1052240940a0b9f00d0280e24004296880a4901c72028a4290480df101ba20364406b88516135a6a033a428738ece1031b2052c406508089102902031c42904809a10a2c26b4d4068485105099b2022c4025080c7101c1210604068280ce4961c203364d2589a0ad01102031f40c388404900072020a256804a9889e8621e98252b484089000f13c1c4d830840410006128382723849d009c0612626270dc495009cd01246226a644dc3091a01223826a1480e089d37a106040672484e1019b2682b4044080c7c9b0ea061c268348404900072020a42704819a109ac2065240c84818e9099b26b3340c508189d030e200074b8069ad61339f26b364d0609a081358e267124d6b09acd93418268204d6389ae0933b026b584d0a44c54134252683a4d63e4c079358e26712404b0808d90818210284043899c4503052100040504841d1083992e72420d8841ad0833a1064400c79ed89082e2025b404b0808d90818210284043899c45030521000406b080cd934962061c404144ac30950e2101024e384983093261277624664494309185203582509a80cd93415a031f2483a81870910d210124041480e09013e21060404a24b14094a4921484068280cd93415a02204063e8187108092000e4041485209013421458406a480d09019d206364785880c71018520300 15 6 8 9 2 6) (i - 288) t
          else
            (dagLookupFast 0x94ce918d8f888e458b4c859783497f8f7d88781677437548728b724170c66e896b4d6a44694465505f97599857c7540f4ed5479d4159399f321e31c13046282124cd244224012382210a21001e4b1e011c47159b13c7104e086005ca03c8000f 0x25c824aae0965812e2c255524aa94954e9438f97b1e41232800550b0520908412088060902382296c408c08056100292004a4007480065148aa000a40010800113f2c2643e4fc6c978c12f102861545a149a01142ac2853648e6091c81238527a82504c09e9612f2917c5050894a04e9261797b2e4122aa0c29340223ab43014882669034b2098a47304979f0bfbd28174500d8815712aa497e48402725f4e13593a7a1f2f43c81465028aa050a40a1081413282c1744a40086800ecb89d2000b0e414800250002a138240cf8819e0b9a4206414fc725c0e1099b2062340c408007cb60f26b154fc1a8182909ac2133640c609ac553f06a060a4bc0e8400109ace8b5840cae8194d0323a06434bc7e84ced099be8a362e660818b50314a06254fc425d883430ae970d40c161c4290484a5b054668281c7102052135840c9c84cd903102131c4d62a9f8350305213822e8e4819c0b9a827f414003e5b479098e26b154fa1a818290205213584266c9ac553f06a060a4bc0e84e08b8b9170504003e5b079358aa7d0d40c149f01d00c120468452c88118100ac2005240084800e9000e2001a4522c8004900072295848c4e9ec71140522958450148a01d140022959d2cb08a14d1423a29434507e8a4ef4a9b16d30452528a484b6102290b0e0148a4251482a1383d1704819f4bc392066940cca8258509aee8a582eea45d540b9252064340a765bce8b70f96b1ed0c2ba5035030586f0a40a1281414d4419a682c1cfa68dcb0234e0165c1cc380574d2ac1a252336a06552b49a198e42c02766309cc09314b0d2f2165a82b1e04e3c05c02021b801011b2103042050808713388a060a420008097d01ac2025240494808f5011d203364d05684c712c89202112d0208003901052100040b4280e6501c8949904290480df101ba20364406b88516135a6a033a4266c954b10094205204063880c390185203042ce05a4a0901bee127c802eba31d10a36a1465c24c885177482c23a53d109a850ed1d1be8b364746a8e8c51d16e762c4285380ca11d10a141dc24388503d0a05e350a4280b8480d0a41e9282406fa8e5e50a3aa0371428da80da700b421465d1eb08e54f43a6a3937d146c8e4d51c98a392dcea58850a71d142141dc22388502c9f8520383c2504809e5013aa4171406da809a501b2a0261c1cc080d771da0a0337c926c828d50518a022dd2259a00ad050e9511c414368285d0509e6e124061f800390185e010a406024f8010a41e9082406fa825e50a3aa0371428da80da741b421465d1eb10854f24a92144b4288792509029be893640a6a814c50296e742c428538f4a10a0e86d1cc76248502f248563b0827a14954a900131610c27814800190101401b48014480a7920cd40099d1d309be2a10ac40052414949a114aa1b4002b8004e964920011e6e224024080c7f000f1601c85c3482867468c400154b2249e44737082010e4061b80032000513b0082b05001d12cb02005c8426c9a0acae8e43d1a8002a9644900074000a27400570309c851380a2b8dc4dc28aed0278844eab455cc92a95200262b6184d82900032020242704819a13bada76394266c9accd030e1590d40c148001d09819350a853050f59e109b42e1c2ae14800109a0020383d1904809d6003895e6f406da809a501b2a0261c1cc080d77249b40031d005656874ac0e4001b2ac350005e0009e6e124061f800390185e010a406024cc010f502755a4d864954a90013200064040480e09083020358404a480929011ea023a4066c9a0ad098e259124042280829080023ab44134481a7904c92098a47304829f0aa3a2056440ab88156102a926b4d40a74814cd0297a552c40a56508a90094206271704c8147102892050e40a14814210083e0006406089700ca9812138240cd081925099b269344d666818710305200074260684e090334213364d66681871030520007426068060902382745c402b08014900252003a40e6c824c13a102001c4003280029000220000 16 6 8 9 2 6) (i - 336) t
      else
        if Nat.blt i 432 then
          (dagLookupFast 0xac44a9caa1e09923968a944990118c108696829081067e4b771d750871cd6d136853660960d55b17580c50dd50034e474b4c449b42c73e523dc23bc83ac4384a33d2304e2821258a220e1f0c19d51885154d118f10450f830b5106d204890012 0x23258466948c4d94b9a20182400d8811a103289ae504028281cd9031420007400068060cd94120279402ea801c500b6a0069402cb801910030e0260402bb80544d82863a394066e6bcd9181aa2f314045a80ca50112a0321c024080474d68e2011b4022e8044f00092010fc001c76a0cecc160179c74eb801c71d36e0069c74ca6e19300309b560c74ba75d44e7a81cc373966da94d75218e012dc7653804971d909442038e3a6fc731d0de3a17c74266cc4b1d078c90ec74161d82b1d009ac004bcde8099d01ac2025240494808e9098e200124aa1c8082901ac20252342a080929011d2131c50424808293402205994052280e09013e1a07a404e8809b1012e25549316906a8e135939a91e4263881439010520204d3ab1a71494b25e9a4a4068680ced4a0ee8b1c52a368145d0109a940f40617a8c290184a0305d3b05851f0cfbd69c74500dba69b101b2a035dcec9262923091c9a738d104fa887d1d0ee8b1c474368e85d1d07a030bc281480c1501c1e9d82348f48e5c501b6a0269406cb9d524c4a4687274723ba28711c8da39174061784c29008ee501c402368045d0085e0b0a348b06692b002199442c00766002cbc0560009c000b800043a8020283c2905839f1083ce0e78420ea991a50132a1061404ba665233ba099340c0272808df009b2102dc0456990a7071466e2730c4da00352f059770a44813000150100e0e00526aa80cd90118202204263899049010526804404fe979bd0133a0358404a480929011d26b273423c84c712f072020a4040880d674eac69c524049e9792f4d25202474068680cef4413ea21f4fc3ba2c71128da05174fc1e80c2f0a0520305406b3a75612f27a034b4048e80d0d011fa033bd0e4e9f877450e2251b4722e9784f0088a030f40617908290184a13584ee7284cd90318206204fc3e9ac553f06a060a404b3a6961082ba10534c88fa7d150121a103f40476808df009b60e304204a808874006a5e0b33a15000260002a0201c1c0068164cfac60e57c1ca79dd1f00a1e0e3fc0277804dccf1b19930c1c5b9dca4ce1460e25c024253034bf859750ace41381017008087400ca27280874cc0e2921b5242e8083d00059740a40012800150000e0200404b3a7161082ba10534209fa85390825a644740486840fd011da0237c026c840b53214e0e284043a65c71320de77194c82e8083f4006a5e0b2e614890252182a0201c1c008c505038e2070a406b0840f901182131c4c82480829010220382330e484180cba8291414aa5fa0cb9018fa131c5042480829010220283d3904669c90838ea170420daa09a50132a1061404ba665434d9ce6e273104c80874cb0e2821bd4032a085d0107e800d502165c8294684a380540403838030115a000b32414800250002a0001c0400809674d2c21057420a69911f4fa2a02434207e808ed011be0136d001a9782cc885400098000a808070700200394081484d613b9ca133640c408007d358aa7e0d40c148a561149ca461f4501484e08c9392775b322a09d8e5000f9901e4d62aa3c35030520283d3504651c931b4e9e67404ca84185012e99350cdc4e6189b4006a800b31e15000260002a0201c1c00972092ab82066c4b2c0971612aa92554a4aa74a1c7d458ca091542c1482421000225583ced04965f52cb8e6e704b2db839b12cb4e6e684b2ca825852aaee7558cdca49652f372525943cdc848bced2a8e97e1c40a27a60450287e040d4aa16634290284e040740a0b8000d0280e2400516de8099d01ac2025240494808e9098e28b0e40414808134eac69c5251697a692901a1a033b5143ba2c71028da05175141e80c2f0a0520305406b3a756145a7a034b4048e80d0d450ee8a1c472368e45d0185e130a404b3a71610827a104b5108e8090d081fa023bd363e80877418e2881bca432a205d0107a8b0b30814a34252182a0201c1c0084d613b9ca8a1f5121a81829012ce9a585108fa61150121a103f40476a2c2cc38523f0947e0a80807070028a82516e0819b1443028a58516a4a2d29459d28c1f2f63c82465048aa2b0a412108241109ac27f2742638a24350305213585121a8182909ace8b5840ca68191d0321a8b3f42677a28d8c218206295144260c834c86a060bc821482425048298b59314b18394f4c23e0143c1c7f804ecc49b18830d3052618a300909850b30415810270202e01010e60080609003a2006c400b880065000aa000a40010800113f4125e7040cd8991813f2c25e5240c9c97929081f25e3a4d64e9f87cbe0f225194122a8b429048422504 16 6 8 9 2 6) (i - 384) t
        else
          if Nat.blt i 480 then
            (dagLookupFast 0xc04ab8deb317b108ac53a55ca150962d928e8c988ac784997d9c7acb739d6bdf690b680463535c9b57165604534b4b9f475146c244c83d9d3c843ac7388930612f442c0d281027822645250521101e8a1c0a155b13090c1c09c90885021a0008 0x8056100292004a4007481cd92a98200194002a80029000263a584b2a78014900a5e004a4028780109009da5537c7a6c964d52c98e6e304b25a964a50292a05214023a77c710089e00114021f8003500859de0a40212804170001a0101c00007d5bcf5b39ff58c02a67f14b1d259f34ac74866e108fc9b9f736cea6b9d4c70096e3b293c0447c474f60e63a1bc742e7744b1d0587b0a400be820d901102001c4002480039000520400407528068500cca019136f2080deceb3d208584068480ce9009b2012c4025080481008e2010e4021480410ed816127b3aaf4851671bac2a75754ca680d3d0a25a034742887849090a1da2037c8e6c880d51018a202dc0658880a70194220214403b80c711007a200b36414880170181a1482407008c5f101b62a055522a2a45350a24a91454288284cd9018e203124061a80c29018420383c250580601013ee517c404f2809d551b8a036d404d280d9700b220261406ba739635ba6aa34bd6c93a6d1501a1e3b41d367a80cef1d9ca03373b06ca8cd55198a022dc1c59ad4ad0194a0225c024680c85500e9c61c54636a805e0009c000f40617804290180e0100406fe8c9dd1937a326746cb0a793901232033a4646c8c881190e2320e464148c8110a2ceb458468ae8d14d01a7eb14e4289680d1f4e232144342876a88df561b2a23554462a88b55114aa2215443b90c715107aa20bd4e14a881501ac2022b52e48a708d098e2020a420008520901c02317c406d8809811a2aa34514049c80d375726214494048c80d14cba2214414266ca84911a102031c4062480c3901869d40c4061480c211b2ceb458462ae8c54d18a7a314bd54948c51d18a1a033f46c768c4df551b23135462628c4b51894a34254cc428c4743d0e214134281facc3518859b10a4281285015010eeaa1c52436a485d0107a330b38a148cc251982a3301d6400a796758ac2975752ea7a9944e8a82104fd5e9ca792d4ba3a9e4352e7ea78ed4f1beb03652e5aa78a753142021dd5c38a946d528ba020f53c16710294f04a9e0553c03a9800eb2c9d558c02af9294f28a7e4a4bca28f9290cde216513fc947674cdce91b6ad35d5a63804b4e81663b29c024a664931d909ca1d386399286f250be4a13c941f9282c3c8564a01360008520901b6202604049c80d35099b2a32440638a904901852a408546f480089010f0d30c4296881e9901cb2029240514739e92828a14494288392501099b25e2c1a45073491018e203124061480c23008320883c6f0481de503baa077140edb8f5b103b4e3d6840eca80d85039be1a3640e6a81cc50396e3d2c40e538f4a21092a071dc0e388504d03859af0a428139241d514123378464e88c9b119b023158468ac8d1494f2725e465427c8d0e91919a322f464568c89d190e232124641c8c829190423204540f43449900032020240304811c10230207364bc6080881000ca001240022800290000220b4401448067900cb2009240114a81ece53d2075853eac8bd4902a11c93a40266804bd00962012b36854804a100938d026402388044900872010a402108041f000320104402067200909c120680466f8819b109ac27f4d40c929fd150320a7f3d5367284cd9031a2063340c568187103052311c53414a79614ba89c55053a9ca78d94b9029c1c52e148c967562c20657464a68cd3d19259ba4a4668e8c90d199fa323b4266faa8d9031a9c43440c62818b4b996206294684a99885190e8781c464268c83d19059ae0a464128c8154dbd27e144002084c3100c12047040e6c824c1000e2000a400088060902342046040e6c9f8a109902001c400348000100c1e478240cf2805d50038a016d372d8801a4db3420165400c280574e3289c3504266f868d9031aa063140c5a818a4a31423f2538442804743b8e201134021e8042cd685201093820e80414e001a3133404468c47118856ab2b4043a6f8712c8da5917420268083d19859bb0a466128cc151980eab00ca29baa4f5019beaa364b26a964c707161bd2a4044a80c85190e9ba1c464268c83d1900e510046238a682919a2a313640c686ecc919852006740ca26e941039b2000ac00df9e57f00a89bc504066f8f4d92c9aa59314044a80c85008e9b91c402268043d0080e000040304809cd0037a016b400b8820d94c902001c400148001100412066b408be8016d002c2004940082800e5038e2040a40107802090838a106dc1cd6811a70133a0065c00c66dd610827ea8494088f809173c9ca021dc7a388246d048ba10134041e8002cdb05200094000a80007010020182408e081cd92a982001c4001c800350005200044030780e09323ca0175400e3809c100b6a0069402ca8018500aea5e37c7a6c800d53218e6e304c85a990a50292a05214023b8007100859b40a4020b9540d0080e0000406f7a9de91031a085840684804d9009620128402068d96118a5231364061a80c0d192cea758404ae8c94d19a7a324b4668e8c90f28a12333f4647680cdcd89b2983553062808b75316203294044a80c85190e9ae1c464368c85d1909a320f4110481db103b42074140e6c81cb1039420307 16 6 8 9 2 6) (i - 432) t
          else
            (dagLookupFast 0x9c8c959c91908d12852081cd7f4a7b8f7a45774c748b70906e8866a05e615a5058c6550f50534e094b8a47cf43d03ed43c0b349e33062f102c4b26d625c423c82285200a1b1413dd124611830e4d0dc20c0709c90885080207820549028b000a 0x400824ae7420f724066b4045f4005b4005840041400394001f4071c4040a40083c0082cc17421072410714106dc0e6b40469c026740065c0063cc2584104f40447c0245c79394021dc3d1c4ac1b43f17410134020f4000b20e0a400094000540001c020040182404704046040158400524004a4003a4073640030409204001c4001540412404114000a400084018240470401634046040158400524004a4003a4073645e30402204001c4001940412404114000a4000440000401b4400a54059d4049a4009910298400964019520c944048a40089c0288400864018520b844018240470401634046040158400524004a4003a4073640934409304092040019400154000a4000840004401824016b404604005f4015840052400424003a40836413204001c400084000440082400634064920648400364062f404234001f4071c4040a4138240678406704066341358406524064a4063a413364682b409234131c404114130d4060a4335843341433364311c49a0a4008249a74206724066f4066b4045f4005b4005840041433274071c4040a40082404734096b400584003640430404204071c4040a4040440400401824016b40468404604015840052400424003a4073647e28413204001c4001a4000e4000a40000400824066b4045f4005b40058400414071c4040a40083209824047520873406714066d2076b404612045f4005d2035bc29584064fcba414043fc503640631205304002940021202204131dc1a1c4061b40617409134090f4000bc090a400094000540001c008321d82c027521b73c0e71c0e6d2186bc026911167c00652116321c58c0e4fc02471eb3921a36c0e3121630c002920d28c00212141d2131cc041bc0417c0e13c010f20a0b2010ac0009c0005c000108100c3a77cbc6f41459c6b5845c5745c534034f4144b1ea4442037c46364203542031c3a2c4201dc441c4074d4023d431271be264071c4070ac4545cb91f1bd1e4021d1fe1c4591b45917410134020f4000b1f00a400094000540001c4500c006fc7967c4a411bc4040337c3d3645535455314022d40329c0e241fd224011d1ef1c4011b40117c00124010bc000a4027b4ab6f4026740358402524024a402424061c4020a40358402524024a402424592f4031f4061c4591a455164020045ca1403991fb88414824037c403744036c45c5141449413364552c455244031c403121fa06cc03640831c693040329c692841f2141f1dcbf1c4591b455174081341f0f403094030541f0108000c3d77cbb6fcbe5fc6b5840753c3d524074bc3d4ac3d3a40737c1a364073540731c3d2c45c254071d07f1c41413c49071f806420824017c401744016c4015c408584a93a4012f4011c4011240107401831f6824007dc007b4557945575cbd7340069c796740165c3a5845553c00524014bc004a40143c004245c37c3d3645535455314aa2d4aa294011d1f21c4011b40117c00154010bc000a4006f40139407361e72a4001c40007c006fc796740337c3d3645535455314022d403291e6224011d1f41c4011b40117c00124010bc000a4007b4a9734006f40158400524004a4003a407364001c4000e40007401a11f2a040199420824017c401744016c4015c4075845c5645c521e54445c3a401334012f4012c1de2a4011c401124010e40107c0006433271bb264071c4040a4006f432491ba48407364062c1f02a4001c400074006f407361e22a4001c4000740158400524004a4003a407364553040019400154000a40004cba6fc4658406531ef524014b1b94a4013b1ee3a41337c1a3640635406311e12a45c254a8214011d07e1c401134010f1ed0740183cbc824007dc797b4027940275c827340071c796f4016dcbc5840253c79524014bc794a40143c794240337cbb3640535405314022d403294011dcba1c4011b401174010bc000a4011dc501c4011b401174010bc0b0a431274071c4070acb91f4021d1e91c4591b45917410134020f4000b1e40a400094000540001c45004001f4040ac45454000b1e70a400094000540001c450040158400524004a4003a40019400154000a4000840004433274331f1e31e4071c4040a4451c4440a1e32e4040ac50361e43040029400211e2204000b07d0a40009400051ea361e830cb8291e628cb8211e50b1e10acb809cb805cb80107c0040158400524004a4003a4073645520400154000a4000840004 16 6 8 10 2 6) (i - 480) t
  else
    if Nat.blt i 816 then
      if Nat.blt i 672 then
        if Nat.blt i 576 then
          (dagLookupFast 0xcc8cca0ac592c445c14cbc54b98bb0a4accfa98da8c3a4d0a346a1099d109c829a4990688d4c8aca8985855183097f4f7568734871876fc76d4a6a0d684762d65c5a53644b9f445d3e19399231222b96245d210d1c14155b111107e501d80007 0x4b68245c684b6584a84a4a842419364b3304072c41a28409244a8124a8084a882455604a8364b5334892b4181c47e16400124130e4550045c82455734556b40467406634045f45c5b45c584554945c3945c36455304552045c1c481194160a426044590040058400414071c4040a428044a882455604a83647d334892b4181c454164001245c1123b104130e4550040182404704016b4006440158400524004a4003a40736409304b4284001c400114290e4000d22a0c4000a42904400034000045c824557045c58455524554a4553a4552f40019406154160a426044a883ccc8245c7d45c75409714a86d45c694a86545c6123c604a85dccb5845c5323f521c24b4a84323d424a83b23a3a23e36c943340531c992b4051dc171c4051b4b2172291640513239124a80f14e0e45c0b2200a45c012380040182404704016b2346a4324923248432414073640634443304432c4001c4000a4000440003420824017c401744015c40758406564aa52401364011c4010a40104401034010043241407364000acca584065323452401434013b22f3a41337cc9364062d406294552545c214010bc060a401094010543258431364972c4331c4330a44604401824047049b512325040736409304001c4000a40004405824427043958441524094a47c3a409364712b409234091c400194001145c0d4090a4090440900407364000a40182404704016b22f6a4073647c304001c4000a4000440183c47824007d409794017540071204704016d2356b2336a4006940165400614015dc465840a53236524014b2314a401434013b22e3a40537c1a364053540531230304052d4052940525405214011d0581c4010bc060a40105c5d042280340101c000040182404684046043249407364542842524413204001c4001a40019400004018240468404604073645428413204001c4001a4001940000429584293642830428204280a4b382426684b358454524544247e3a4b33647a33454234371c4291a454194260a454084290722a0642600401824016b400644015840052407364001c4000a4000040082404734066b400634045f4005b4005840041400394003640430404204071c4040a4040040183c47824007d45b7940175400714016d40069c5e684016540061227604015dc465845b5322c524014b4014322b424013b1c03a4b237c1a36405354053145b2d4b2292292845b254b22114e204011d0861c4011bc5d1a228194010b05b0a4010105a00408824077840768407334072f4071c4071a407164556b40467400634043d4071c4040a4040445c824557045c1f40919400154160a42604401824047040736455304001c4000e4000d4000a4000740004401824046840460407364002b40028409204001c400124000d4000a400084000745c82459604552f409154160a4000840204c228240071224704006940061c02602253645531223304052945c21220204011b2221940117221154010b0140a40109c00084010505b04293592925828f532884f2854b201471ec4325d3f25a3b28c3627d3126f301bf2925521245202691d2641c16a1b14d17240132370f0820b0130a22d092260521f01c0382402794007140069cbc6340061c0260c005fc3a5840253c00524014bc004a401434013bc003a40337c6b3640535405314022d403294022540321c01204011d2091c4011b4011740113c00124010fc000e4010bc000a4000140183c03824007dc0c7b4027940275c147340071c0c6f4016dc036bc0c5ccc85840253c53524014bcc24a4014340337c373640535405314022d403294011dc291c4011b401174010bc0c0ac0c04c0c824107140469c795bc0e4921748c00412104040037c00364103541031c0e2f4042dc022b40029c00274021dc3d1c4ac1b43f17410134020f4000b2080a400094000540001c020040183c3a824027940275c017340071c006f4016dc3a6bcc858402574004fcbc4140337c6b3643935439314022d403294011dc501c4011b401174010bc0b0a4038240278403634106040358402524024a4023a403364092f4682b402204031f4131c410124000e4020a41000c1482c0e7841071c0e704096941061c825bc015841053c0e524104bc0e4a46f43c0e424023b2153640529c0427c7d23402214021d2191c4051bc6e1940217c0015410134020f4050b2070a405094050540201c0e00cc7584104f49a47ca93943337c5136410354103149a2d433294021dcaa1c4431b44317410134020f4330b2060a433094330543301cb20040083c0082cb2742177241071c0e6f4106dc0e6b40469c026740065c0063c53584104f40447c7939c511f4021dc3d1c4431b44317410134020f4000b2050a400094000540001c020040382403634106040358402524024a40336455334072f410244131c4020a40208403b4402a54029e2159c45e99405954108ac0e8840382403634106040358402524024a4092f403274131c409124020a4020840883c6b8240775c3d7340771c3d6f4076dc3d6b40261c835fc37584074fcbb414023fc6b3640731c3d3040729c3d204071dc1a1c4071b40717409134070bc070a4030940182404704046040158400524004a4003a4073640930402204001c400194000e4000d4000a4000440000c03824097940071c027040069c026840061c3a5840a53c00524014bc004a40143c00424013b40537c3d364053540531c04304052d40129c002840525405214011d20c1c40113c55114010f4010b2120a4010940105c000340101c0000cc6584ad4f40447c0245cc3394b137cc5364ad354ad314042dc022b400294b11dcc41c4ac1b43f174ad134b10f4000b20f0a40009400054b101cc1004b0584ae414af394b0364001f4b01c4ae0a 16 6 8 10 2 6) (i - 528) t
        else
          if Nat.blt i 624 then
            (dagLookupFast 0x87c5850b824b7f0d7c0c7696740a704f6d0d6a8a659462cb604a5bd25a46570d52924a224847458b41123f083e043b8a390a30a22e882b4d2a8329452805260822cd204a1f441e441d051a0c198216cb144a0fd20d890bc708cc07c40313000c 0x4085840742407334072b4071c41a82413784066041349413334132f45c2b4a8274131c4061245c084067340667406634555f45c5b41358406414133640630406204060a413824067041358406524064a4063a4062f406274091f4061c409114000d4060a4a882455684a85845c5245c4245c3a4a8274a81f4181c4091a400164540e41a83cd3824137d26e74413714136d45c6941a6526c60cd25826d524134b4a84324f42c892f23e274131dc191c4051b4b21726b1226a08408774086f41a6741f584084a408424083a40836408204080ecd158408534084bccf4accf4241f3b40837c1d36408354083141a2d41f214081d4b61b41f0f41f59cd15840857408534084f4084b41a4740837c1c36408354083141a2d4b61b40859ccf584074f4074b40747407434071dc1a1c4071b407172685926758c1a53c1a4fc1a4bc1a47c1a43c893f26636c1a31c1a2924e2826520c1a1d0161cc1a1bc1a17c89132250bcd0094005f4015840052400424003a4083645c204001c40016400124000e400824554926048400364552f4042b400274071c4040a4040445c82455784557045c58455524554a4553a45c364092b44d2345c1c40419406154041145c0d4160a42604459004335843336433274311c49a0a444044008249a74260724556f4556b40467400634005840039433274071c4040a404044018240470404684015b40158400524004a400424003a4073640930406284001c400114000a40007400034000040083263824047526273455714556d2616b40469204674006525e63c29584554f40447c2939c50364553125f3040029400212592045c1dc1a1c4091b409174551345c0f4000bc090a4000940005c5e0440001c020041377400674324940736406244001c4001240158400524004a4003a40736406304001c400114000d4000a40003c2967c46584135325c524014b401432584241a37c1a36413354133145c2d4a8294011dc061c4011b4011725b12400824556b4046740063400584071c4040a404044005f407364001c4001a400824556b40467400634005840049400394071c4040a4040440182404704016b40736409304092c4001c4000a400044000340183c478245c7940175400714016d4006925968401652586440061257604015d4a837c1a36405354053145c2d2412c4a82923d2845c254a82123a204011dc061c4011b22e1a4011722b1640113256124010f1c00e413774006f4006740836413204001c4000e4000441a37ccf36413354133145c2d4a82941a214011dc1b1c4011b401174010f4010541358413364060a252724066345c5b413584060a4005f4073640419404114000a41a8240774406604132f4a8274131c4061245c0840859ccf584074f4074b40747407434133f4071dc1a1c4071b40717413134a809400824556b40467400634005840049400394071c4040a4040440067407364001c4001245c82400274890d4160a40058400414071c4040a428044a882455604a83647d334892b4181c47e164001245c1124a104130e45500407364000a40182404704016b2486a4073647c3047c2c4001c4000a40004400034018240468404604073647e28413204001c4001a400194000025459253582514f2504b202471ee4324d3f24c3b24f1d24e1c16f1b1501724b132490f0870b0150a247092460545c824557c4557843f4145c364062b400274890d4160a45c8247f414002745c1c4470e4890d4160a401824006c404684015840052400424003a4001c400114000a400074000345c82400274890d4160a45c83cce824557d4096945c654556145c5dccd58244522434a43f4345c3b2413a24227c990d4050bc180a4050945b054a8824556049b494a836441334472c4892b4181c45416400124130e45500 16 6 8 10 2 6) (i - 576) t
          else
            (dagLookupFast 0x9e909acf9985964d930d882c7d6b7b8778cb75cc72cc6d1767d5664664c661cc5fc85c8d5812558a524d4f8b4bcf490b464b428f40c73f463c8b390e37c53391314928e22689230e200c1e861acf1652154413c60ed40c4a09ca084604ce0013 0x4088240778407684085840752407424073a4073640733407304072c4072b454234071c4070a4030740082404734266b40467404644045f40058400414043d4003640430404204071c4040a4040040058404424071c4040a4040040182404704006f29c6e404604073642630402204001940012400114000a40000454824267045458426524264a45e3a454364541c4091942312426114120a4230040183c22824007d42579401754007129d704016d400694016540061c02604015d2a0584255329f524014b29b4a401434013b1c83a45b3729e36425354253129a304052d405294252545b21153204011d0fc1c4011b0fa19401170b31640113c00120fa114010b0090a40101c000030483303823017d2fd792fb752eb712e3702e16d2de6c20a691f1652c4612c2602c05d300582f9532f3522dc4b2d54a1c7432be3b2b23a2f1372ec362d4352d0342ce312c6301792d152292b1252ae212a6201081b0f9190e2170db150890b01a0a2a4092a3082a1052990440836413204001c400124000e400084000441a5841352413424133a41a36413334131c406124130e45c0845c044006f4005f4015840052400424003a40836413204001c400084000440400400674005f4015840052400424003a4083645c204001c40016400124000ecd577c296fc296728e584135327c524014b40143254422973a41a3726836413354133145c2d4a829296204011dc061c4011b401172950e2940428d58c8b5327b52c474bc474325342c473bcd33726736c8b35c8b31cce2dccc29cd621c471d0191cc471bc4717c470fc220bc470540058406494043d400394071c4040a4554940445400414071c4040a404042912b290234131dc1a1c4061b406174551345c0f4000bc090a400094000541a7f401774016f41f5841a3a40136401204010e4b759cd15841a5741a534a84f4b64b4b73b42037c1f364203542031420214200f28e5928d58c8a57c4653c504fc464bc5047c4643cd23726636c8a35c8a31ccd2dccb29c461d0181cc461bc4617413824064145c3925238413364062b406274552345c1f4060a41382406704066841358406524064a406424063a4061c45b0d4060a40007413034a88245568455604a85845c5245c4245c3a4181c45b16400124130e28b7328a632895bcd558406474553fc8a36284304062945c21251204060bc0f0a4090945b0540058404524044a4043a400364062f404234001f4071c406164040a40058404524044a4043a4552f4042b400274071c4550e4040a40404c46584065328352401434013b2503a26e364062945c2128719286114010bc060a40109401054066345c5b41358406274131c406194060a4066f433414042b404234071c4040a4138240667406634555f45c5b4135840649413394131c406194060a41a8241378407744066041349413334132f45c2b4a8274131c406124130e45c0845c044295847b1c4280a42807428004138240678406734067040651406414133640623406204001f2801e4131c4691646b154410d4060a4410745c824557845c364062b4002745c1c4470e4890d4160a41383c8b8228478406752837440671282704066d4066940665455614135d1c64126d361722b40629151272432345c2123f1f4131d2811c4061b27f1940617146154551327e1145c0f23a0d4060bc0f0a40a0945b05413774006f400674324940836413204001c4000e40004cac4941a37ccf36413354133145c2d4a82941a214011dc1e1c4011b401174010f401054138240667406634555f45c5b413584064941339406274131c406194060a40677432414073640419404114000a41a824137840774406604134941a39413334132f45c2b4a8274131c406124130e45c0845c0440859ccf584074f4074b40747407434133f4083bcaa2fcd41f4071dc1a1c4071b407174131341a0f4a8094a805433411c5404071c4040a429584462747b1c4280a428074280041382406784067327672406704065117350406411c4404133640623406204001f2751e4131c4691646b154430d4060a44307413824066840649413364693446b334061c4060a400074130345c82455784344145c364062b4002745c1c4470e4890d4160a4005840041433274071c4040a428044a88245560466494a836443334472c4892b4181c454164001245c11271104130e4550027c5927b5827a4f2794b205471ef4325f3f25c3b1c3272781d2771c2741b27317272132700f0880b0170a2360922c05 16 6 8 10 2 6) (i - 624) t
      else
        if Nat.blt i 720 then
          (dagLookupFast 0xb058ae09ab4ba8caa50fa404a0cd9cd09423918a8b5989c681627fc67b13788a7355700d6e476b4c6a4467ca6703664360195f435e055b4b52644d544a8b48c7425a40093d4b3a8b378c350a3386300e2724238e1bdf112b0dcd069d038c000e 0x45cb4455a24559e4559a4598a45c824557c455744556c4555c45c58455552cf544553a45c392a9384252b4052745c1c40519401154160a40508425044a88245c784a8584a8414a836439334012f4181c4541645c82455704a44145c364592445c1f45c1c4b819400154160a426044a88245c784a85845c5245c42409334072f455244181c4541645c82455734556b45e674006345c584554945c414553d45c36455304552045c1c4160a4260445c5845c1c4160a4bd0445c82455704556f2c96e45c3645c1f45c1c441194001545912455114160a426044058245e70439584b85245e4a47c3a40936455304bc2847a1f4091c4090e4000d4090a409074090445c83cce824557d45575455712ca704556d4096945c654556145c5d2cd58455532cc524554b2c84a42f4345c3b2b33a2cb364052945c212b01f45c1d26a1c4051b2c719405170b8154050bc180a4050945b0529a04455014008240058400414003640430404204071c4040a4040440400401b4400a54559d400914018d40182404704006f2c56e4015b2c15a40158400524004a4003a407364553445530459244552040019400154000a40008400044556b40467400634071c4040a404044008340475c0273459714596dc6e6b40461c025f4005dc005bc2d584594f40447c02454043fc003645931c023040029c0228400214551dc3d1c4591b45917409134090f4000b2c30a4000940005c5e0340001c020040163401584005240736404124000a401912c190420824017c40174401644075845c5645c524554645c42401334012f40024224224011c4011a401164011242082401774006840164407584554645c424011c4011a40116420b4400a24019e400924018e4008a420732bf724075845c5645c524554645c4245c3a401334012f4011c4011a40116401124010e40882407784077440768407512b850407334072f45c234071c4071a4071645c0740058400414043d400364071c4040a4040440082404742bc724556b404674006340058400414043d4071c4040a404044073640019404114000a4208240078401744016f4075845556455524012b401274010a40858407554071c40158407364000a40159c475845557401534004f2b74d4014b40047401434003f4013b45c372b83645535455314bb2d475294552545c214011b401174010b01f0a40109401054ba584ba364b90a45c822b5504092745c1f4160a45c824557045c3645c1f45c1c47c194001545912455114160a45e0440183c22824557940175400712bb704016d2ba6c400694016540061c02604015d2b9492b64845c372bd36455352b434455312b3304052d405294552545c212a7204011b0fd19401170df154010b01e0a40109c0008401051c80445cb44559a455964598a4558645c824557c455744556c4555c45549223484014145c1f2af1e42519405154160a40508425044a8824a85845c5245c4245c3a4a83647a334181c454164550a455004858248558447524474a4473a4552f4470a4a8b445ca245c9e4559245c8e4558a4a88245c7c45c7445c6445c5c4a85845c5245c512b05047a4d45c452af4445b334052f4181c4051a45b164011245c0e455004a882455684a85845c5147a4d4392f4181c4011a4031645c82459604a04145c36455344552f4412b441154160a40008402044a882455684a85845c5245c424092f4181c4071a403164091245c0845c824556f4596045c364552f4842b0d11545912455114160a400084020445c8245c58455524554a4553a45c364092745c1c4b8194160a4a882455604181c45416400124130e45c824596045c364552f4812b4091545912455114160a4000845507cd806402044590045c83cd7824557d45575455714556d4096945c6545561c6e6045c5d2ad58455532ac524554b2aa4a1c94345c3b2a73a2ab36455312a92f17a2b4052945c1d2a81c4251b405170de154050b01d0a40509c000845c051530445501420824017c401744015c4075845556455524593e4553a4012b401274010a4010840104420b4400a24019e4009a420952a5944008a40186420824017c401744016c4015c4075840556405524054a4053e4053a401304012f2212e4012c4012b0fb2a401274011c4010a40104401032a20240183c03824007d4097940175400714016d40069c026840165c3a63400614015dc3a5840a53c00524014bc004a40143c00424013b40537c3d3640535405314052d40529c042840525405214011d0dc1c40117c0016c5d1540113c00124010fc5d0d4010bc000a40101c0000401824006c401634015840052407364001c400164001540012400114000a40000420b4400a24019e400924018e4008a420824017c40174401644015c4075845b5645b524254645b4245c3a40133401304012f0dd2e4012440123222224011c4011a401192a2184010042082400784006840858454524034240133401304012c4012b4011c4010a4018240470404604324140736426304242440220400194001640012400114000a40000 16 6 8 10 2 6) (i - 672) t
        else
          if Nat.blt i 768 then
            (dagLookupFast 0xb90bb492b1cbad91aa8ca0a89ccf998d9845948f909087a484cb7e997b4d788b7649738b6ae36499618c5e8c5c0a581054cd518d4d9044e343463ed23d463a8b3612338a2e552ace274e244c23831f121c4b13640e930bcb098906cb02130008 0x45c82455704596045c58455524554a4553a409154160a4000840204455a5455952ff944058d45c852fe8445c82455704596045c58455524554a4553a42519409154160a409084250440058404524044a4043a4552f4042b400274071c4550e4040a40404420824007c4016c4015c407584554a4553a400332fc324002b40023c022240119401154010a401084010445c824557845c364042b409274552045c1f45c1c48119455114550e4160a45cb4455aa400a6455a24559a406964598a4a06345c584554d2d24c4554a455492cc484814540a414553d4553a45c392ac3845c3645534455332fa32455304552f2c82e40a2b405274592445523c6e224552045c1f2a71e4251940a154160a40a084250440882407784077440768431494a839407334072f45c234a81f4071c4071a4071645c0745c0345c82455784344145c364042b443274552045c1f45c1c44319455114550e4160a45c584be2745c1c4160a4bd0445c82455704556f2f66e4344145c364592445c1f45c1c443194001545912455114160a4260445c82459604344145c36455344552f4432b4431545912455114160a4000845507cd806402044590040183cdb824557940175400712e6704016d2e06c400694016540061c02604015d1ca4145c372f836455352f734455312f5304382d4382945525c6e2445c212f4204011b10619401170e0154010b0230a40109c00084010529f0445c824596045c58455524554a4553a45c1f409154160a40908400044a8b4407a645ca24139e455924558a4a88245c7c45c7445c6445c512cb50405494a8412ab4045b334052f45524238224181c4051a45b164051245c082f20641f824087c4086c4086440855408514a84541f394083640834408304a81941f0d41f82408804087c4087040855408514a8454083640834408304a81940882407784077440768407334072f4071c4071a407164a88245c784a85845c5245c42407334132f4181c454164091245c08408832f0824077d407792e57840775c1a74407714076d40769c3d684076545c612ef58407532db524074b407432bd422ee3a407351053340731c1a2f45c252ed234071dc201c4071bc3d1a4071729e16405134a809cda07401b4400a54559d400914018d401824016b2e26a40163404604005fc025e40158400524004a4003a4073645534455304552040019400154000a40008400044007b45c734006f4016b4005c401584005240042408364001c400164000e400824006340041400392bc38400364552f4042b400274071c4040a404044018245c734006f4016b401584014940045408364001c4001645c8245578455704a96345c58455524554a4553a45c364092745c1f45c1c40919400154160a42604400824556f4556b4046740063400584554d400414043d433274071c4040a4040440882407734076f4076b45c5f4085840749407454083640728407204071c4071640182404704046840158400524004a400424003a40736409344002b400284001c4000d4000a400074008329482404752e973455714556d2e76b4046910267400652e4632ea584554f404471f2414043f2c53d2e836455312e63040029400212bb2045c1d2e51c4091b409174551345c0f4000bc090a400094000529d0440001401584005240736404114000a40004401a12e2a0420824017c401744015c4075845556455524553a4012b401274011940011c02104010a401084010443241407364063440019404114000a40158400524004a4003a40736406304001c404114000d4000a40007c4658406532e052401434013b2ba3a41337c1a364062d406294552545c212df192c3114010b0220a4010940105401824073645534455304552040019400154000a4000840004420b4400a24019e4009a401992dd984008a4205b2b95a4075845556455524554a4553a4012b4012740119401154010a40108401044088240778407772d87640768407412b840407334072f45c234071c4071a4071645c07400824556b4046740063400584554d4004940445400414043d400394071c4040a4040440182401392b7384073645534455304552040019400154000a4000840004408584071c4071640059c29584554f4554b40447400434003b45c1d2d81c41e1b41e174551345c0f4000bc230a400094000529c044018240470407364553046c284001c4000e4000d4000a400074000440183c47824557940175400712da702d96f2d76e4016d400694016540061c02604015d2bf392b63845c372db3645535455312c8304802d154294552545c212aa204011b2d619401170d0154010b0210a40109c00084010529b0445cb44559a455964598a45c824557c455744556c4555c4054145c39220384552f2cf2e42519405154160a405084250445c824557849f4145c392b53845c364042b49f274552045c1f4160a45c824a0414412745c1f45c1c44119455114550e4160a4058244268439584415249f424093a4091c45b0d4090a400074130345c83cd9824557d4096945c654556145c5dccd582d3522d24a49f4345c3b2b43a2d1272a81f4050b0200a4050945b0545c8245c58455524554a4553a45c1f4b8194160a 16 6 8 10 2 6) (i - 720) t
          else
            (dagLookupFast 0xe725e1d5df89dc0ed792d40ed18acbd7c989c398c206be4fbb8bb41eaed5a956a1de9b5a93608b9f88cb821b7b1c769272cf6a626650628f5b9c5655538b4fcf4c4e4a8748c7450f424b3ece35662b6822a31fcb195a10640ec60b4e02e2000b 0x40183c4882800794017540071c0270c006f33b6e4016d400694016540061c0260c005f3375e4015d33d37c3d368003542f31c57308002d8002980025c00233352240121c00204011d3391c4011bc561ac55194010bc000a4010132f0038859386583854f3844b37a47375453744320d3f1f33b37f1d37d1c3731b3701718e131550f35b0b3420a33f0932e0508c01027004556f45c58455524554a4553a45c1c4160a4000840904455994059145c824557c455744556c4555c4054132c384552f45c1c4550e4160a40504ce982c767cc76744556dc766c4a76545c5dc6641cd739c762f45c1dcd91c4251b43a1745c0f43a0bc280a43a0545c83ce982455714556d4396945c65c6541c752f45c1dccd1c4251b439174390bc270a45c82459604a7414552f45c1c45912455114160a400084300445583c768245979c6e784597545969459654ac614555dca53945537328364ac25c022343021ca51fc6e154550b2d30a424098000543001c240045c824a0414412745c1f45c1c455114550e4160a4410845583c7682459714596d4596945965441614555dcb739c611f4551d3261c45917c7e16c6e1540a13c611140a0f4550b2d20a4240940a0540a01c240045c8245c5b45c3949f2745c1f4160a45583c768245969c6e67459654ac614555dca51fc6e154550b3240a800098000543001c2400405824426043958441524304a4303a4091f4091c40f1a410124000e40583c66824307d409714056d409694056540961c62604055dc6558c61528004bca54a4a7434a73bca53a4051d2d11c4051bcea1a4051740513c6e124050fc000e4050bc040a405013220032b8332a82c6e7dc6e69c6e65c0461c755d32958327523254ac6e4332342ca53b3211f318152d40b2d00ac7209c3c05c3c0102600455a145599316984059145c824557c455744556c4555c45c58455554553a45c36405274552045c1c40519401154550ec750c4160a40504ce9824557dce87c45575ce5744556dc766c4a66545c5dce758c765543a4345c3b45c37cce364252d43a29c662745c2145c1dcd91c43a1bc661943a17c031545c0fcd70d43a0bc280a43a0545c83ce9824557d455794557545571c75704556d4396945c65cda58c75554394345c372cd364252d43929c652745c1d3101c4391bc651943917c3a154390bc270a45583ce8824597945975459714596d45969c6e6845965443614555dcb63945537c743645935c7e34c6e3343825438214551d2cc1c424134380fc640d4550b30f0a43809cde0743805c000343801c240045c83ce7824557d455794557545571c74704556d4096945c65cda5845553c74524554bc744a4504345c372cb364252d40529c6327ce62445c1dcda1c4051bc631940517c3d15ce6124050bc260a45c824557045c5b45c3945c3645c1f45c1c4c719400154160a43f0445583ce5824597545971c6e6f4596d45969c6e684596543f614555dc7436c6e33800214551d31a1c42f1342f0fc570d4550b30e0a4bf09cdf0742f05c000342f01c240045583c76824597d459714596dc7e6c4596945965409614555dc7558c6e524594bc6e4a45943c6e4242f3b4551d2cf1c424134050f4550bce00a40509cde074050540501c250045c82455734556b45c63459604555f45c58455524554a4553a45c364552045c1c409154160a40908400044590045c824557b45e67401634555c45c58455524554a45c364552045c1c409154550e4160a4c504455833178245975c6e734596dc6e6b459694596546461c775f4095dc005b31658ce44945947ce3414423fc7539c753645931c6e3045929c6e2843f21c741c459174090f4550b2ca0a4240940905c620340901c240045559ce2584594b45947459434c63f4c53bc741c40b0f4550b2c90a4c5094c505ce1034c501c240045c824596045c5b45c3945c36455334552045c1f45c1c441154550e45c0d4160a441084000445583c768245975459714596d45969c6e68c6e673146645965441614555dc7436c6e3340a214551d2c81c4241340a0fc610d4550b3130a40a09c610740a05c000340a01c240045cb44559a455964598a45c824557c455744556c4555c45c58455554553a45c392a93845c364052740519405154160a40508405044a882455684a85845c5545c424a8414a8364392f4181c4391a4011645c82459604a4414a43930d3845c3645534455334552045c1f45c1c443154160a443084000445c824556f459604c43930c3845c36455334552045c1f45c1c43f154160a43f084000443258431364c3344331c446154330a433044c2584554d4c2364c1334c01f4ae1c4b10a45c82459604555130d504554930c4845c36455334552045c1f45c1c456154160a40908400044a8824a85845c5245c4245c3a4a8364092f4181c4091a4550a45500401824046040158400524004a4003a4073640228402204001c40016400124000a4000045c83cd9824557d45575455714556d4096945c6545561c6e6045c5d310584555330f524554b30e4a42f4345c3b30b3acda36ce033455314052945c212202030a1f45c1d26a1c4251b405170e4154050b0250a40509c040840505309044550140583c66824bf7d4057540971c77704056d4096940565409614055dc655840a53cde524bf4bc774a4bf43cdf4242f3bc633640531c6e30cde2b4052940521cdd204051dc041c4051bc001940517c04164050b2c70a4050940505c6004c5f0340501c040031f8331e82c6e7dc6e75c6e71c6e6dc6e6931568c6e65c0461c755d31d58c6e5331c52c6e4b3194ac6e4331242ca43b31b3631833c3c212ce1d2c61cc7213c3c0f0e30d3110b3080ac3c0930707c3c050b603c3c01024004005f40158400524004a4003a4083645520400154000a400084000445ca9401a12eaa04019940191c2d90420824017c40174401644015c4085845c5645c5245c4245c3a401334012f401202631e4011c4011a401164010e4010430502cdc8245c7dcdb7c42075c47744206d42065c22644205d4a8592f05845c57cd95645c53cce5243a4f43a4b45c474a843cd7424a83b42035c473342031c222f42021c471f4201dc221c4201bc031a42017c22164200f42005c22034554940445400414071c4040a404044004d3024c400454003dc023c4073645534455304552040019400154000a400084000442083cdc8245c814207d401792e87842075c4674401714206d40169c0068420654a8592ef5845c57ccd5645c532cd524394f4394b45c474a8432ad42420351073342031c462f4201dc211c4201bc3a1a420172a01645c82455704596045c58455524554a4553a42519400154160a42504 16 6 8 10 2 6) (i - 768) t
    else
      if Nat.blt i 960 then
        if Nat.blt i 864 then
          (dagLookupFast 0xe197bd1b5c7e1a8be936e3ed0358c5ac954a3e8a2ce4c990f243a3e2c1998204ff15f623c897318e30dba337406e02ce399a0b00d5628a8113669f1f3d82741ce609891310050489820e141a082830500098213001c282c30016 0x45c824556f4596045c364552f4802b33a154160a40008402044590040058404424071c15c164040a4040040182404704006f35d6e404604073643f3015b2840220400194001640012400114000a4000040183c478245579401754007136e7036d6f36a6e4016d3696c400694016540061c02604015d3645b3625a35f392b63845c3736f36455353683445531366304802d15a294552545c2135e204011b3401940117339154010b02b0a40109c00084010535c04413774006f400674014140836413204001c4000e40004c474141a37ccf36413354133145c2d4a82941a214011dc291c4011b401174010f40105c29044066345c5b413584133945c1f4060a401394073640419404114000a41a82407744cb63406604a8414132f4a8274131c4061245c0840859ccf584074f4074b4074740743cc9414133fceb274071dc1a1c4071b40717413134a809400584af39400364071c4040a4008240474354724556b404674006340058400394001f4071c4040a40404413774006f4006740141407364001c40012350414cb37cc936477354773145c2d4a829477254011d02a1c4011b4011740113c2900407584a84a40136401344010a40159c475845c57401534004f4014b4004740143350414003f4013b4a837ceb36476354763145c2d4a82945c254a8214011d0291c4011b40117401134010f400394040a45c5845c3945c364890d4160a40058400394001f4040a45c8234e7245c5b34d5045c394002734c264890d4160a4a8824a863455604a8414a83648f334892b4181c34416400124130e4550040139407364000a4b0584af394b0364ae1c4ae0a400033471c40182404704016b3496a4015b40149348484013940736346304001c4000a4000440003428064018240468401634046040141407361593034428413204001c4001a400194000035a59359583584f3574b20e471f4433533f3523b3513934f1f3561d3551c18f1b1581734b1334a0f08d0b0280a34509343054555082140400228000640182404704015b401394073645530157284001c4000e4000d4000a400074000440183c4882800794017540071c02704016d40069c006740165400614015d34137c3d364003580031c6e308002d42f298002580021156204011dc001c4010b3400a40105c5604c550340101c00003340033ca04c890450504074033e223330a402063320a40059c29588004f8004b404474004333c1dc671c8001b8001780013c02114000f4000bc020a400013310040182404684006733866404604015b40139407364002b3362a4002833a204001c400124000d4000a4000840007400584001f4071c4040a40059c29584c94f4004b40447c0245400434043f4003b4c81dc3d1c4ca1b43f174c9134c80f4000b3380a4000940001c020040058400394001f4040a40059cc25840447c0245400434043f4003b4000b3360a4000940001c0200332a033422400584043a400394001f3321d4071c41c0d4040a404044040341b5841c4d41b1c41c1a41b0a4070040182404704006f3316e404604015b401390a638333374073643f304022041c1f3301e4001c4001a400194000e4000d4000a4000440003 15 6 8 10 2 6) (i - 816) t
        else
          if Nat.blt i 912 then
            (dagLookupFast 0xa5cd9ce4955e8b688909868a82127f0c7b10780c750c73c572076f4b6c8b67d3650b61105d4f5a4c52de4fcc4b13488a450e40533cce390f34d1310f29dd259121cf1e8d1d451c831794164514c61385104d0f050b100a8207cb068504c70013 0x4018240470404604073643f301612840220400194001640012400114000a4000040183c2282455794017540071393704016d3926c400694016540061c02604015d3915b3903945c373943645535324344553131a304802d160294552545c2138f204011b10a19401170e6154010b0340a40109c00084010538e0440183c0382441794017540071c02704016d4006940165400614015d40a37c3d364003540a31c6e3040a2d40a2940a2540a21c8d204011dc001c4010b2d60a40105c5604c550340101c00003aa833a982c6e79c3a75c00713a270c3a6d3a16cc006939e6839d6739866c3a65c0061c3a5d3a6373a536c6e3532334c6e3131930c6e2dc6e2931228c932515f212dc1d2d51cc3a1310911c3a0f0e50d3950b38d0ac3a0938c07c3a050c903c3a01033004556f403364022b4131c459124550e4020a40208402044006f400674005f40836402204001c400124000e4000a40400cef7737b6fcc26740337c6b3645535455314022d4032938a204011d35a1c4011b40117c000e4010b0320a3890449937ced364592d459294cd25499214010bc290a401094010540101c2c00cee3737e36ce535ce531c9a2dc8c29c8c21c471d3591cc481bc481738712c480fc480b0310ac4805c6e63c015bcef5845947c6e454103f4550b3580a800098000540201c0e00c0067383364592940221c0219c02114010b3570a401094010540101c00004076f407334072b4071c4070a4b158459454b1394b1364592b4ae0a4ad004ad743827245967459634105f4025b4025845945402394060a410004558245970459674592f459274551c400114020d4550a33e034170040383cee8238374455713776f4036d402694036538160c742fc492745c1d3561c3411b33d17380124030b0300ac010840837ccf36408354083145c2dced2441f214081dc2b1c4141b41f0fc6b5937e58c3d4f3764dc3d4bc3d47c3d43c833f36f1d3551cc3d1bc3d17c741308e0b02f0ac49094018245577401734016b4006740163404604005f40836455204001c400154000a4000840004401824557340067401634005c40836455204001c400154000e4000a400044008337c82459714596dc6e6b40461c025f4005dc005b37b584594fc6e4dc0049c00414043fc023dc00394551dc3d1c4591b45917463138000f4000b36e0a4000940005c020340001c02004557745573400674016340836455204001c40015400114000a400084000445c37c6b3645535455314cc2d815294552545c214011dc291c4011b40117c291540113c29114010bc290a401094010545c8245574459604552f8212745c1c33c15459124160a8000840859c6b5840747407434553f4071d36c1c4071b40717c6715455134070bc2a0a821093795937858c6e4fc6e4bc023fc003b3771d3761cc6e1bc6e17c9e1315e0f36d0b36a0ac0009c000533b03c000102e00c006f40337c3d36459354593140225403214011d3691c401134010fc000740101c000045583ce58245969c6e67459654ac614555dca51fc6e154550b3680a800098000543001c240045559cec584594b45947c0245459434c63f4c53bc741c8000f4550b3670a4c5094c505ce1034c501c240045c824556f4596045c5b45c3930c3845c36455334552045c1f45c1c43f154160a43f084000445583ce5824597545971c6e6f4596d45969c6e68c6e67372664596543f614555dc7436c6e33800214551d3661c42f1342f0fc570d4550b3710a42f09c570742f05c000342f01c240040882407784077736c7640774407684076336362407412b840407334072f45c234071c4071a4071645c07400824556b4046740063400584554d4004940445400414043d400394001f4071c4040a40404401824015b401392b7384073645534455304552040019400154000a40008400044085840741407274071c4071640141407364001c40059c29584554f4554b40447400434003b36b393611f45c1d36c1c4cc1b15d174551345c0f4000b02d0a400094000535d04401394073640019404114000a45c8245c5b45c3949f2745c1f4160a45c5845c1f45c1c4160a4bd0445c82455704556f3676e45c5b45c3945c3645c1f45c1c43f19400154160a43f04400584001f4071c4040a4040442063360624075845c5645c524554645c42401334012f4002440023365224011c4011a40116401004072c4071c478373633645535455314992d478294011b40117c02124010b02c0a401584004240141407364001c4075845c52401334002c4002b4011c4010a4208240078401773617640174400684016442063360624075845c5645c524554645c42401334012f4011c4011a40116 16 6 8 10 2 6) (i - 864) t
          else
            (dagLookupFast 0xd30dcb9ec80ec5c9c446c011ba96b35db148ac54a2a799e3964e925090098d0c891082d97b5e7654709768a065cb634a5d1954e1518d4f0a489a450e414f3e4c36de2ee02bcc2713248a210e1c53194c164c10190ccd098d0845050d028a000a 0x40182455774557340067401634005c43241408364001c400154000e4000a40004400833bf8245971c6e6f4596dc6e6b40461c025f4005dc005b3be584594fc6e4dcf2414043fc0039c511f4551dc3d1c4591b45917443134430f4000b2e60a4000940005c020340001c020045c824a9634596045c58455524554a45c364092b407274592445c1c40915459124160a45558492554ab394553645930459284550a4cf0341700402584023641030410284060a410004558245974459733bb724596c4045f4595c4025b3ba5a455584ab394553645930459284550a442034170045cb4455a54559e3bc9c45e914058d4598a3b98845c824556b45c634596045c58455524554a4552f4092745c1c40915459124160a4090840883c6b8240775c3d7340769c3d6740765c3d6345561c745fc6b58cf14940747c3d414553fc6b3640731c3d3040729c3d204071d2e51c4071b40717c6815455134070bc070a4090941b5841b3641c3041c2041b1c41c0a43d074080040182404684046040158400524004a400424003a407364092c4022041c1f3b61e4001c4001a4000e4000a400044000340000c5482409794007140069cf56840061c0260c3a5840a53c00524014bc004a40143c00424013bc003a40537c3d3640535405314052dcf42c4052940525cb82340121c00204011d2e41c4011bc561a40117401134010fc000e4010bc000a401013b5003cc833c882c02753c473c6e71c6e6d3c06bc02611115fc005d3b45b3c658c6e4f3ad41c023f1f5393c236c6e313bd30c00293a228c00213b81d3b71cc6e1bc6e17c0413c040f2eb0b2e30ac0009c00050e903c000103700cf37741459c6b584555745553403474144342037c46364202d42029c3a194200bc080acf26fc4a3940337c3d364593545931c0e2c40225403214011d2e01c401134010fc000740101c000040258410524104a4104245927410114020d4060a41000455a1414824037c4027445551414414133645924402193b0104030a40308cf177c6b5840753c3d5240743c3d3a40737c1a364072d4072945525c3d19c83114070bc070a4140940183c22824007d4597945975400614015dcf35845953cf2524014b4013b45537cf136459354593140525405214011d2e21c401134010fc2e0d40101c2e00c3a5841053c00524014bc004a40143c00424013b40237c3d364103541031c0e304052d4052941025402214011dc001c4011bc001940117c00154010b2df0a4010940105c000440101c00003ad6f3b258c01533b152c3a4b3a14ac3a3b3af373ae36c6e35c6e31c0125c3b212e11d2de1cc3a13c3a0f3ac07c3a0103600455a9401a13a3a04019939f98401914085845556455524554a4553a401364012b4012740120c001e4011c40119401154010ec000c4010a4010445c59c375845557c765645553ce5524554f4554bc764a480478014345c3b42037c47364202dc482b42029c032742021c481f4201dc221c4201bc031942017c0315cf0124200fc030d4200bc030a420054558245970459674592f459274551c400114020d4550a0d3034170045582459704592f459274551c400114020d4550a441034170045cb4407a6455a24029e4559a4559939a984598a45551c745045549c74488214145c364612b0e827459243a82245c1c40a190d215459123a7104160a8000840883c378240779c3d7840775c3d7440771c3d70c3d6f3996e4076d407694076545561407372db364072dc3d2b40729c3d2745525c74234071d3941c4071bc3d1940717c3d1545513c74114070bc070a821094018240163404604005f40836455204001c4001540012400114000a4000840004401824557340067401634005c408364001c400154000a40004400833a482459714596dc6e6b40461c025f4005dc005b3a3584594f4043fc00394551dc3d1c4591b45917463138000f4000b3930a4000940005c020340001c0200c006740237c3d364592d459294102540221c00114010b3920a401094010540101c00004018245577401734016b4006740163404604005f40836455204001c400154000a4000840004401824557340067401634005c40836455204001c400154000e4000a40004400833a082459714596dc6e6b40461c025f4005dc005b39f584594fc6e4dc0049c00414043fc023dc00394551dc3d1c4591b45917441134410f4000b2da0a4000940005c020340001c020040183c22824597945975400614015d45537c3d3645935c6e3445931c6e304592dc6e2c45929c6e2848e25800214011d2d91c40113c00114010fc000d4010b3970a40109c000740105c000340101c00004557745573400674016340836455204001c40015400114000a400084000445c37c6b3645535455314ce2d4ce294552545c214011dc291c4011b40117c2d1540113c29114010bc2d0a401094010545c8245574459604552f41e2745c1c41e15459124160a41e0840859c6b5840747407434553f4071d2d81c4071b40717c6715455134070bc2a0a41e0939c5939b58c6e4fc6e4bc023fc003b39a1d3991cc6e1bc6e17c8e13c8e0f2dd0b2d70ac0009c00050e703c000103500401824015b401394073645534455304552040019400154000a40008400044075845556455524554e4554a4012b40127401194011540012c02104010a420b4400a24019e4009a4019939798401964008a42085396844205b2b95a4075845556455524554e4554a4553a4012b4012740119401154010a4010840104408824077840774407684076340741407334072f45c234071c4071a4071645c07400824556b40467400634045c4005b4005840041400394001f4071c4040a40404401394073640019404114000a420634075845c5645c524554645c42401334012f400234011c4011a4011640100420824007840174420634075845c5645c52401334012f4011c45c824596045c364552f4412b441154160a400084020445900 16 6 8 10 2 6) (i - 912) t
      else
        if Nat.blt i 1008 then
          (dagLookupFast 0xcd12cc04c9c9c7c8c4ccc2c8bf4eb89bb58cb388b188ae4dab0da49aa20a9e109bc99a07968e93cb8be0841f7e1879537550728b700a6c4f659b6388608c591e519e4c5546d6438d3e553ace31662d1124e121cc1b1b180c115b0c9303e3000f 0x41483c92823ed7c45c7941475403714146d3e568cda51c8f494a837cd23645b35439313e02c4141dc341cc3b1a408554084d408364081c40858407524074a408364072b407274071c407154070a40858407524074a40836407334072f4071c4070a3ed584074b3834a407433ec333eb2b4071d26e1c4071b407174070b0430a45c824557845c364072b4092745c1c4160a4090840382402784027341060403414033640733402304552fc832e4131c44116441124020a40383cfb8240279c837840275455714036d40269403653e3601ce41455353e93345531c742f4022d3e82b40329c492745c1d26d1c4251b40a173df124030b0420ac0108402824025b3e4484594138240402364592b45927410234021f4060a410004556f4556b402674036340358403414131c4020a402584104d40239402364021f410114060a41000410743e47245967459634105f4025b402584104d402394021f410114060a41000403824106840358402524024a402424023a4061c40916424124000e4020a4020040283410753e673459693b96745965c6e6341061c0e5f4025d3e25bcfe58459474103f1fb393e5363e3304592938128402214550b26c0a4240940905402010410045c8245578455514554945c364012b4032745c1c439154160a4558245970459493de484a339459304592f4592c45927441234551c400114020d4550a4410341700455584924d4592c4d5234551c4020d4550a45803417004ab58492524924a4923a4ab0a457034d400455824597c459704926f3dd6e3de504592f459274551c400114020d4550a0f1034170040382402644106040358402524024a4023a4061c4d31a4020a4020045583c76824597d459713b9704596d4596945965409614555d3e0583df524594b3dc4a459433a8421cd3bce62fce6274551d2201c45913c00114050f3db0d4550b2380a42409405050f003405010400040383c12824027d409714036d40269c0e6840365402614035dc3b58c01528004bc014a40343c01424033bc3b27c3b1f4051d26b1c4051bc001a40517c0416405134050f4030bc010a40301c01003f2833f1823ef7d3ea743b8713af6d214691f9653e1603ee583e7523a64b37f4a1cc4331b2f162272f11d2691c1151b0ee173da120930b03e0a3d908c6b77c376fcfb67cfc5840853c6b524084bc6b42c6b3a4083726836408354083145c2dc6b204081dc311c4141bc6b0e3d458c375337e52c374b3d142cfd3b2f03726736c3735c3731ce72dcfd21c371d03d1ccfa1bcfd0fc3d33c3d2bc83234071dc1a1c4071b40717455134070bc070a4030941f59cd15841f5741f534a84f4d13b41f37c33364d2354d121cfc593d458c6b57c6b53c6b4fc6b4bc49472ef3726636c6b35c6b31cda2d0921d03c1cc8f1b40383c498240275c837345571c746f4556dc746b40269c836740365c4963cfb584554f40247cbe41c493645531c83304032945c1dc891c4251b409174030bc300acf90840837ccf36408354083141f214081dc321c41f0fc6b593d158c3d4fc3d4bc3d47c3d432ee1d2651cc3d1bc3d170910b03b0a45c83ce7824557d45579c747845575455714556d4096945c65cda5845553c74524554bc744a8214345c372ab364552dc3d2b40529c492745c1d2ed1c4251b40517c6a154050bc260acf80841483cfa824037d409794147540371c83704146d4036941465cf960c8f5882153c49524144bc494a4144340537c893640535c3d3440531c63304052d40529cf8244141d05f1c4140b0900a3d7593d6583d5533b74f3ae4b213471f7433d23f3d3363a53137d301cb293d0202ec1d2641c1141b0ec173cf1308f0b03a0a3ce09400a5455a14559d400914018d401824016b40163404604005fc025e40158400524004a4003a40836455204001c400154000a40008400044018240163404604005f40836455204001c4001540012400114000a400084000445c824a963459604555f45c58455524554a4553d4553a45c364812b45c1c4091545912455114160a4000845507cf706402044590040182404604005f40158400524004a4003a40836402204001c40012400114000a40400c22824557940071c226b400691f66340061c0260c2d5f3c358455533bf524014b3a44a401434013b3cb3a45c37c6b3645535455314052d405294552545c213ca204011d2941c4011b401170eb154010b0390a40109c0008401053c90440001401824007b4d07340067400644005f4005c40158400524004a408364001c40015400114000e4000a4040040183c22824007dc0c7b4557945575c767340069c0c6740165c5463c005ccc858455533be524014b3a34a4014345c37c6b3645535455314052d405294011d2ea1c4011b401170ea15c000e4010b0380a3c704401824016340460401414013940836455204001c400154000a4000840004c0c824597140461c005bc0039400373c5364593545931c6e2f40425c022340021c001f4551dc3d1c4591b45917463138000f4000b2e90a4000940005c020340001c020042082420734206b400604015f41f5845c3a401364012f4011c401124010e401833c3824557945575c757340069c006740165c3a63cc85845557cf34940047c3a4145c37c6b3645535455314392d439294011d2e81c4011b40117c00154010bc0b0a45c82455784a9634596045c58455524554a4553a45c3645533409274552045c1f45c1c409154160a409084000445900c7682cf67845971c6e704596940961cbd5bc755845953c6e524594bc6e4a45943c6e428003b3bc36c6e2b4592940521c041f4551d3c11c4591b4591740513c04114050fc000d4550b2e70a4240940505c040340501c240040182455774016b40163404604005f432414083645924455204001c400154000a4000840004 16 6 8 10 2 6) (i - 960) t
        else
          if Nat.blt i 1056 then
            (dagLookupFast 0xd4c6d18dd084cccfca0bc1e1be8db79cb684b251a9a3a0a49d8c9a8c95d391d08e4e871d831081477dce7a0f78c57452708f6765638f5f125a14564f52ce4ae04595411238a2354d34052e572d0527d51da9199011df0c95089003d302460009 0x8314140399a01cad004468071c40385200a09020e88d76c40035a1659d0b2c68105f4012da00961004728101140305204001004b08d611403052040010ab048597042ca4a164c10b25e8592744111a15471000228590e401069070310aa148090340b80200e09020c08022b4011420088d0263880916412092000390041481000401c1e0d60b106f08027520f3a2155c5006da80269401b2a0098483ac08035d0ec208c98cd0aa638742f0cb15a00ca70924e85c1d1408e20946d0142e8551320d8921703f0ea1c8030b02505200c27002108030520d022172090b2c085c3642a982154bd102568552342e0e2164490aa228160a400042094110ab078768242cbce1b9e10b2ea8596d42cb4a16595012c28555d42a9b9060d90484b8022340290e0107c7d23885917c3f0b61b857140228050f42a858be829048128050540280e09001026b08131c44486a01829004b38145840825a2211d004868103f4011de20c730a4328881740107a22c2c82c148410942082a0080701c0080283c0a412041e701cf081075c0739e285c1020da8416940132a04185004bb80e51c5a9ca008df0026c8102dc0115a028a701c5186e2720a930fa0730c23280a1740107e2443b1001a80a0b13f852028250140b9030440100e0380084b0642482211bc6039d4844e980e71210386039b70dcd380165c0730e005743ae723e73619295e1b8a46384e19523c0090858c7c83e3a4191cc370d905c670dc2e31215c07099050470021e1440d17c8589f42b0e41384d05c0080812401004ee8025f401a0a00cd9004568131c42c89215439004148020840102204001000de800674002fa0c9050106c8102440110200071000248000e400052010031deee3be6fc29b38759050066f86b3642a9aa154c50045a80329209102004744f8388011b4008be00039002160480a208820755071f66e40436c741ae3a0c71385b8a229c5110e36c744f63984b1bc258be12c3f096160470ac2582a00e09004e68556f4083020097d006828033640115a04c710b2248550e401052008210040880283207412165a70dcce85965c3731a0418701cbe8025dc00ade3bd632049285947c3722a040ff0023e8021dc418e21646d0b22e81013c5088a0083d0aa1627a0a41204a10c150040380e00c813be128e50046e40b3642c96a164a50204a80221c010ce00845002162790a40084a004150020380000418a0a00ce500e668072b40111a01c7100e14802824083a0f91c90b2ce859634082fa0096d004b08104d4011ca0087d020228060a40800205209007008037c40134200d910b8aa85c51401a6a051250346c8552c42e14200c7100634803164012c20087d1ac228060a408002156090b2e0859491ef242284e50b2608592f42c9621649d086468551c40008a164390041a4080c42a85210c0d02e008038240830200d043a8808033940115a008a102048802234098e210c59048248000e40105204001007078fb824013ce20de1004ea40b7442ab8a00db5004d28036540130902981006ba1d3412049ca154d48006685531c3a17a008b47f25680329c2493a170744f0388251b41c0ba1544c80e2485c0fc3a87200c2c08c1480309c0084200c1480c098b449c80a0a020df19e6c8083540418a170b51505281f214040ee0dc71028368141740f87a05015028b39015842e2ba0514d0069e8144b401a3a0510d1506f8d43642d9aa284c50b85a8a82940a0ee0d8710283681417c35ac90116307a9f83d4bc1ea3e0f50f1067f86b3b0e913900c7c5f03a2771cc1e8de0f45f0e8278da0f04b0581142b092138490542e412165810688285c3642a982154bd086568592442a91a170710b2248551140b0520002104a0885c8242abc20d1050b87285c3640395a10c9d0aa4085c1f42e0e2154450aa1c8160a4218421560f1d10485979c373c2165d50b2e28596d42cb4a16595086c28555dc569ca154dc8026c82425c0111a0e0870c83e8551d2000e21645f0fc2d86e1541c09e190450701e8550b17b852090250700a83801c1200215567200b08594f42ca5a1651d0b2868c63f4629de3fc7d0aa3b8741c42c8da10c4d0861e8550b17b0523142518a0b8e10346280e090010b9048596042e2da0d1050b87230d3842e1b2154d10aa668552042e0fa170710862a8550e42e06a05829086108000442ac1e3a2090b2f28597542cb8a165b50b2d386e68c37338ff9990b2ca8436142aaee2b4e50aa6f8743642c9ae1f8d30dc668382541c10a154745ea388241341c07e190350aa163fd0a41c04e1901d0700b8000341c00e090030a2721d1384010e8fe871124368921740107a0002c4ec148000940002a000070040083141c5520200ce500e388070a401c12009e1004e63fa724083020094432ea080341c5720200ce50066c80733401182154bf1065c802204018fa04c710862c843124010520081d004088135840313a04c711121a8060a4012ce271610209e8104b44423a0090d0207e8023bc008fa00877106388881bc290ca2205d0041e88b0b1fc05210c250860a80201c0700200a0f1390481079c073c2041d701ce63fb7240838e285c1020da8436940132a04185004bb80e510cca86004e43a07080237c009b2040b70045683829c071461b89c7ee4c8021d1fc8e20e06f0c8328381740107e2443b1001a8380b13a0520e0250700b86f0440100e038010070481060401a0a00ce425870803364349621a0ad004408031f4030e2040490001c8020a4010220080d007078a2824013ca009d5086e28036d40134a00d95004c380e60401aee0ed050066f8493641c1aa0e0c50045b8912cc4015a0e0744e6388381b41c0ba0e04f0dc248030fc0007200c2f00214803011fa8010416481eb040d4f206258ef51c762862163f0fe1d873c7c80a3a4021c1ff8d8ff05c7ec263f40f1798589bc2822c120f20504a808110010b94280399c7f48205209006f880374401ae217145028938493840d1b2154b10b8408031c4018d200c3b125058fb7c42e3ae3b9d1028da8145dc73a8e241271f4728a837c699b216cd5074638762c45410a0507706a398121a40a07a165150b2828103d4011ca01829020008554d401228fc0f10aa5e803274098e2164490041480208 16 6 8 11 2 6) (i - 1008) t
          else
            (dagLookupFast 0xd247cc97c94dc29bbaa0b7cbafe0a999a3989c5d94de8d1f8796860680967b5577ce75c8734a6ed26b0f6614628e60495b54588b55cb4f5a4c0d455b41113e4b3b8b34db2e5a2a11278a250a1f18179e12d30ed00b8d05590015 0x4039b2008c1000388001140006a000290000080337c359b2154d50aa628022d40194a0009500642426204008e8a5c71002368011740089912c490021f8000e40085814c29002138000840082876c110aab08595242ca52165090aa6c8592844111a15471000228090d42a8520901d02e0043a5840129909d490aa9638a4a401a1a00cec84c758493642a9886a4ad0065285c1d14b0e20946d00a2e855132248921703f0ea1c8030b02905200c2700210803050b382200807000df8005fc1d2c21554f000a48014bc002520050d002778003a42e1be1acd90aa6a8553140296a014a50aa4a85c21c3a902004744c6388011b4008be00055002178000a40084e000210020b8000440000e00801002b0800524002520010900e6c85930432162000710001480003400000f1dbf018cf80c5f21cac20094c822a48014b1c4a520050d002761db3a4019be1acd900a6a8053140116a00ca50044a803210b39020047452a388011b4008ba0044c88c248010fc000720042c0241480001c010010d5dc78cde21c6721c2c10954c820a43aa4b1c42507690c894743f2371eb9b0cacd463e621a82d0b3149120806083a2931c08c8d83dc5c88e1c0990b02885111411028b38fd5842e2ba1714d0069e8144b4009fa050ef0247482037c239b2080d50406282025c0192208087006408201dc018e600c59040278031241007e00c3b125048037dc513e2171d7118e88146d40a2ee049731f4b085c53c5126a0512d1506f8d63642d9aa0e8c50b84b8762445410e35c810283b8121cc090b20504f024248140fc0907200c071fc018718242e3ee12df1040eb8487441036a08177006b88a859c7eac21715d0b8a683a4f41d25a170fd150778d73a4101be11cd90406a82031c0197a080770063882013c018920803f0061c80101c168061c609006fb84b7c4103ae121d1040db803644102ee00d71028b38fd5841d2ba0e94d0069e8144bc0921200cfd028778123a4101be11cd90406a8203141012e00c9104043803204100ee00c71002020650021bac10914c81ea43a94b1c32507650c886763f1371eb1b0ca8d463c621a62d0b2949108846063a2921c08c0d83d85c8821e0980b028051100150106c855204000aa0002900010800044002c90f9610b29e8594bc3724a010ff0047a8003bc001ca1547707a388591b42c8ba0244d0121e8000b181052000250000b8020340000e00801000b38005840827a0412f01c9280447c0122a0010f000828021dc1e8e20246d0122e8101340107a0002c522148000940002a000070040043d2b21e118fbc747aa3986e1bc370be0384f0021e3010b147856000270000b80001027802051610069a81a3642a922170810063880312401872005dd002de8015f40fac200ce90026c80124400902004710000189d7fc643be321bd028b38fc5842e2ba1714d0069e8144b21d1d2080dc51c6c8203541018e0e8810403b8391c21c876249647a8b18e957c74a9e2753f124978923bc6e1b8a34db0e26b87131c3890e1307409c398710f21c2c90dd60864ae42c531e1278ec92c4348e1ff431f71b8f4cd86526a31d310d2968590a46003a28c1c08b8d83d45c12e1604d0ac0a3de1d9af13ac789d58c77a921552f1de948034342e0ee3547104a368051740185e0e0290070481060401a0a04c710b2248550e40105200821004098148242cb4a04187002728023721a1b2164b70dc5685929c3713a0409701c4680221c008fa1542c516148240980002a0080701c018756bc1db1e275610aa9e8024742e0ee2287104a368391740185e04c290b9048557042cb02171610aaa48554a42a9d20245502c14809084000261da090b2e39057042cb4e1b9a1012c387558c372921652f0dc9485943c372120bced0aa3a2ff1c41209a0143f0081a8550b218852090270e40e80505c0001a01407048008038240834204181006b08025240125200909004748031f4030e203c69020248000ec4ec12025c5004d39046840130e03983076b18015280025e0052900687801424019de004e900a3a28a1c4028de3a86900a2e80513c3709200c3f0001c8030bc0085200c0485e00433732183190b96c86ab186e47c071f90c8d88466186e291c2946004845fa162880ac3904e010170020204c001f6ac21552d0068780033c0015a0807708c388201b4100ba0802f010148015840029200129000748083642a982154810002a8000a40004200013000b080453c012921652f0049480043c01212000ed0006e42b3642c98e1b8bd0084b8022340010e0007c7d83885917c3f0b20143d000162fc0a40004a000170040680001c0100600161008a78025240825e0092900087802424001da000df0006c81031c0717a010b70045680029c00138fac7100a2e8020fc820720002c50e148000940002a000070040042c58c072990894b0748638442c1d1d8fa8db0dc53801212150c90a4445f6162850ac1d04e0e8170740204b004013ba00d050066c8022b4098e2164490aa1c8020a40104200811004be8033640115a04c710b2248550e401052008210040881000c77d4200a871df408559940148a00d8d006b08554d42aa4a00915006828023a2139c200cd90aa668552f40115a00c9d004404261e4098e2154390041480204c0931e3ed630ec9a8554bc7424e2711500687812414019de288e50066f8353642a9ae1d8cd0aa638762f40116e050ad006538122740190e0487d0b83b88b1c4128da1685d0b81e8030bc0a05200c170dcc78015bc77ac21651d0207f8011f4010ee20c710b2368591740809e284450041e8550b142052090250820a80201c07006409bf0a2738022bc0111a0087483c388591b42c8ba0404d0041e8000b141852000250000a80001c0100200e09004e68556f4083020097d0066c8022b4098e2164490aa1c8020a40104200811005064218242cb4e1b99d0b2cb86e6340830e0397d004bb8015bc77ac6409250b28f86e454081fe20c710b22f8a11140107a1542c504148240942082a0080701c00803b440155200a99005448029e40845200d8d0aa9a8554940122a00d050aa668552f40115a00c9d026388591242a872008290041080204 16 6 8 11 2 6) (i - 1056) t)
def s10Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 576 then
    if Nat.blt i 256 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          decodeNode 11 23 0x1207ec4200b0e01dc9603b026076c4000bd101c61c038337004666008d001a18a0343270058720a30e01431082862005066a0a19001601e02c3150500620a40941498a02832600463e008c501298d802932036c7c06d8c80db1501b63003e06406c0980d99201c01203662a00b0e00a496014626028c400500980a004814314005e880480dc0118a01001c01e06600809c0100f80292c0160360098800418a00801300408001803c014960036200060120080200080f800 (i - 0)
        else
          decodeNode 11 23 0x92c0f8c401f0c503e99407c33e0ab2581ea4c03bc980786200ee6641564f037c9806f3240df2781c24c0380120703140de6541564b0369930553140d663c1558803398a0683280ce6341570e03218a0640420ab2581858803081905592c0bcc401780982ac9605a6200b46281680782ab100563140ae0801580682a8048010320a404c14b0e40161c00293300587013a4b00131b802633004c4012989c0161c845c3808ac4211588022b1300293e07f2640fc1081f80f03f (i - 64)
      else
        if Nat.blt i 192 then
          decodeNode 11 23 0x32617462a2e98985db120bc0261766282e80a04db100b700816e04c26ccd0598180b301816601226f0e04e49909c92c138c8427190056b1909c6261380302a8c784e00c0a831d138c602980c84e01309c025139258281898500130a00241380802780644e00689c00813601e007d142afa2055c380ab25825a4c82a80809492d0ab8702400c84800e89092c0ab25823588046b190550241160202298842ac9908303210603220cc904280888300d106c40154d082a80e080 (i - 128)
        else
          decodeNode 11 23 0x6261f4c603f80c87d00c8fa0111f401c3e8c507c809801f45137e8826f0e04db100f40281e726426d8c8788140ef0101df25a26c04076c9609bf441d58703a99084dc968e66401ccc403998c84db100e4626136c4226cca070c990dc0321b804c3700646e0088dc620136628368c784d98e89bf441ab870354c506a82109b0281a725a32809868b100ca31419e0803280a066c968cb0241960103280c84dc960c762018e05226f0e45d61c0ba92c174c403098985d18a0c0 (i - 192)
    else
      if Nat.blt i 384 then
        if Nat.blt i 320 then
          decodeNode 11 23 0xc3823b2644740609eb1013c63323ac824d25309bb2013801826ec424d0c509a98f13463223ac404764c09801213032923b2784b81088ec98121018256c404a98c490b1a92294024ac6849806092b1092231424663c4898c09081911d02523ac604780788e80411c01b00204846bd147cfa20f9c381f32643e64b47cc960f993c224c784499087cc981106321f2c404398987cc9610c6201f2628428cc87c98a8f9c381f52643ea4b07d49e10363c206c843ea4c080b190fa (i - 256)
        else
          decodeNode 11 23 0xc3c2f4c605e80c0bd49817b6242f60485e8c54b549e16b9322d604c5da4c0b5c9e1739302e6c645ae4f0b84981700322d604a5ad898b601316c0242d66285a807c0080e16800c2cfe8a473d108e61c11c932239258470060b0b10160633238c8255a530adb2015c0182b6c42558064acb101563142ae63c5598c88e49f15300c2a6c424724c8a701914e01129c01a5398808e49814c329239e885230e0a418a148042238c40514020a281911c6202846285080788e00491c (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 11 23 0x620358c406f8ca0dec981b96283772606e9880dc99f1acc3836c6286d8108d618a1b401e359e886b64b0d8c981ad92c35b2606b9880d68041ac0270020606a4090d4fa296a03034fe885ab0e0b561c1a493c2d52645a8090d0e1c99cc38339258670c50ce99319c9302d527865a4c0cb49e19793032ec406598c8b549e18f93031f2786424c0c801219031431e6645a8c50c699296ac3930587060a4b0c131318231430e64c608c54c1313183026306628608c90b562417a (i - 384)
        else
          if Nat.blt i 512 then
            decodeNode 11 23 0xc383bac407f80a0fec991dd04c3f40207ea4b4ee8081f892c3bbe887d9904eeb101f46323bb2987c9884ee9941f09323da0647b4044f6b101dd3413bb258785880f4b131e13143ce64c784c54f0b131e26243c604c788c50f08141dd6203bc628778078ee81980100c3b7e8a6b3d10d64961d89313598727430e0e800c1d492d3a12587424c0e89951d09303598787340a8e6c969ac92c3598787200c8e40061c86213592627024c0e2b151c493038004e700044e00069c0 (i - 448)
          else
            decodeNode 11 23 0x9324712588e0cc91c02123801c4760648e00791c00423801b43f2648b98f51749923463c45d2608c98c91731322e63c45e0648b804d0fc9922733244e0208a8c991398ea2704244e01e87e4b11032122062644063a880c651001322000943e628007d1100e1c20193d4032588058810cb1ea0193c42ec4c8065210ab10a01620402628848cf500c9e20e93c41e628838c9900b2420b04841662a807d110149ea0263d40527881989901020a0203d40404c808c510081b801 (i - 512)
  else
    if Nat.blt i 832 then
      if Nat.blt i 704 then
        if Nat.blt i 640 then
          decodeNode 11 23 0x31d4fc03a9f989d0fe1ca70c384e0c6e9c18cd38310a706204e12789d40913a98fa7031b4e003e9c00713880da7062643f27c9aa4c93502126a01e4d40249a98850fe1ca65c384cb25899409932b1021ff444bd27a9798f52f49e2606264bc67a9780dd0fc9925b01e4b606687cd092b19f2560424ac03c95809d0fe1ca46c3848d2789498dd23319a4662148cc409180dd23019a4601f48c03892806d2331e24801348c01e9180990fc9924163248264a9040c92080fa1f (i - 576)
        else
          decodeNode 11 23 0x93c57e066a664b159c9e2bc642566c7cacd8c559c962b763556ec60ace4c15ab152b3626566064a640ad4cc982af33455e04ea670e153c992a792c54ec64a9d89553b102a703254e04ca6592152809a99012532638a8803d4ce1c29a932535258a699094d32029c632534c4ca680394c98a80103252804ca500694a007294c3943f87087cca548014a9093343f872a370e146c9621f93d51267aa240f544b1ba1f31d50c03aa198cd0fca127e93e4fcc849f98813f012280 (i - 640)
      else
        if Nat.blt i 768 then
          decodeNode 11 23 0x6485fc090bfa50d4cb142fc93f532c50bea4cd4cc962f462a5e8c80bd98997a0132f4932532020bca4b54cfa22edc385da064bb40a576c96299643533870b924f5724962e463d5c8c4cb918817219eae4642533298b898fd4cc992df31d5bec7ca659316eb19a9992c5acc84b599056b3102d86405ac63ab598c94cb15a999325a2c64b44c9568b1529993459ec4ea670e163c992c792c58ec84b1d90164b192c731d58ec4ca6590162821a99314586084a64d316081fa99 (i - 704)
        else
          decodeNode 11 23 0x1365c050cfa4b597b10b3c64065e04cce98819798a33804065e628cd80a19781433492d660c42cc99019801233000865e01ecb8c980081832cf45643e88c870e190c96328932642c40c998c99098a324332642010c880959098f801f4560fe88c1f0e183c9930792c60ec40c698c983b14b07f4462d870c58d09839a0313314626664c1cc5583e1c309932612c64c264c18631830c03261204ac240398498a30701160e63600403182fa2a99f44532c68c0b0fd4ce1c299 (i - 768)
    else
      if Nat.blt i 960 then
        if Nat.blt i 896 then
          decodeNode 11 23 0x62165d870df9881977a237bc386f666ecbb0e5bb61c3766216ecc40dd8cd597199b2e31f65c680dc4c51b898db2e92c6b8c84d71905ae31036b0316d6c80d718f9ae31535c6406cec4cd700a1b281eb5c92c6c6078d72501b019e3600316b804cd71901ae80735c31565d872d0f0e1a1b1bb43633686c42d0d881a1c9e354037686066d0c0c5a1998b50025687278d324c1a619234c01f686036d0d8f1a331834662068ec4cd1804da199334400f686628cba4b5a018a340 (i - 832)
        else
          decodeNode 11 23 0xf4477d870ef9899da4a43b993c774078ee8131dcb10bb4620768048ed8021da81ebb4337003870eb24c9d600e3b092d759258eb1905d6008bac333003e8ae33d11c60143a701c74f25ae324b1c67a23a3c38746c84e318f9c67a239fc3873e684e30d05c661cb99c38732c42e65881cc9a038c64c72c090e58c55c649638e64271cc7ce380f5c7018b8e02671c01ce38c51c6008b8c32700204ce24039c4e1cb2e01e70f870cb98dd97319b2e93e701278e08109c000f380 (i - 896)
      else
        if Nat.blt i 1024 then
          decodeNode 11 23 0x31f7e8680ff4c51fe98dbf493c7ef278fe9881fb98a3f83247ee03efd0021fa80dbf4626003e8af67d11ec81a3f0c3f7b3870f670e1f5b14beb3297d727cf658a5f4194be89327b327af8a4b1f149e3e46267c407af88109ece1c3db9327b7260f75901eeb193db0197b603cf64049ecb10801c3979d870f3a4cde761c3d492c79c06ef3b0e1e88133ce01f79c026f3988000fa2bb403279204cf24039e4fa23b400e78f870ed24b1e2c9ebb4f44787258ed1881e0b1ebb4 (i - 960)
        else
          if Nat.blt i 1088 then
            decodeNode 11 23 0xc380038710f8ca61e014c3c9330020650e406a1ce1cc37c3886f2580070e21749643493d85d2590b8c521899ec2e00885e07b0b98dc00e1c42992c85663b0a407614b1980103084c04909bd160a7a241494282927d053d1210b2141462182927d06810a0d00c41c01e83401d0698820a49641831d828629058c920a80ec1462700204d04403a08e1cbf4c387e9e890398ddfa319bf493e80c0850180c60300c40801e80c01d019885fa61c403025806c40fd24b200310400 (i - 1024)
          else
            decodeNode 11 23 0x1e89606511407a2481344501a88a03d11803a22e1c80103388004f10006e20007c40 (i - 1088)
def s10Tags := dagTraceTags s10Mask 155 (dagTagBases s10StockWords 0x7ffe1fdf7dc7ff7ffdf2b935bdb7fff6bb5f7bcff03fc7107f84138be9f8f9ebc9ca97ba9d7cf7f9f47e718ef852f9ad899f1e7f6a5a59f33bea383088a129dc447311803f799badd0403aca7420dfeedf7fc43ff63bcffb838e1b5ef7bab351ff 0x9108a310b331061720809ff3da44dc631497b48018a2f2acc276399ad980f41e1dff6f09c7dfbbf21650eb331392899c81742c3ef487fe23b6a5b0a355ced48aed7e6d65bf9f5c3f2db3aca37a24a455c7c208da8cccba2450c31bf7be8a944ff 155) 10 s10Data
def s10States := dagTrace s10Mask s10StockWords 10 s10Data
def s10Active : Nat → Nat := fun i => unpack 0xfdfffbfff7ffffb67ffffffffffeffedffd9fffe6fedb6db6e97fba5b65b6d92db3ffffffffff97ff66fffffffbfdfefe6f3fffff6df92fe3ffdffdfffffffffffcf369efffc9fffffb6ffffffefffbb4ff7fffb6ff7c96c93dfedffe9fd93edfd9038e67f2033b368009fcffffffffffffbffdefdffffe9f3ffffffffffefb65b7ffffffffeffefbfffffb7fffffffffcffdffdf3f9fc926fffd9fffeffdfe3f7dbf3ffff6ffed9ffffff6f9efb6df2cb6cb3ffffff6dfdf7fbfffffb7fff7fe7bfcffff7fb3ffecb77f7fbf20ffffffe7ffffeffffb7ffffffddfffedbffbedfefb7ff7fbffb7fffffffd89bd5b1e7ea7f5b33fedb6dbffffcdf7ffffbffff6f648cfbffbedffffe9b79b6fdfc93ff2b3fdfedbfa7ff7e3f488671797dfef8bdfedfffffc0000000fe480d00000000f81ffffeff4fdffffffef936fe7f23fff92e4fcf6dd3fcbcbf0fe49fff9272403fd37fb4dbc9b6b7dd3fbecf80007f249200fffedfffffff1fbfc7ffb7fffdbffdbedfffffdbfffffffffff27ffdbecfffb7c9fffffdb7ffcfedfa5be493ff7ff3f8fd934f3fa7fffffe7ffc9 3 i
def s10Check := dagGuidedNode s10Mask s10Goal 1100 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 1100 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block16 : treeBlock 16 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block32 : treeBlock 32 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block48 : treeBlock 48 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block64 : treeBlock 64 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block80 : treeBlock 80 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block96 : treeBlock 96 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block112 : treeBlock 112 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block128 : treeBlock 128 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block144 : treeBlock 144 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block160 : treeBlock 160 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block176 : treeBlock 176 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block192 : treeBlock 192 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block208 : treeBlock 208 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block224 : treeBlock 224 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block240 : treeBlock 240 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block256 : treeBlock 256 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block272 : treeBlock 272 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block288 : treeBlock 288 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block304 : treeBlock 304 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block320 : treeBlock 320 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block336 : treeBlock 336 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block352 : treeBlock 352 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block368 : treeBlock 368 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block384 : treeBlock 384 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block400 : treeBlock 400 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block416 : treeBlock 416 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block432 : treeBlock 432 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block448 : treeBlock 448 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block464 : treeBlock 464 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block480 : treeBlock 480 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block496 : treeBlock 496 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block512 : treeBlock 512 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block528 : treeBlock 528 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block544 : treeBlock 544 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block560 : treeBlock 560 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block576 : treeBlock 576 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block592 : treeBlock 592 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block608 : treeBlock 608 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block624 : treeBlock 624 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block640 : treeBlock 640 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block656 : treeBlock 656 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block672 : treeBlock 672 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block688 : treeBlock 688 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block704 : treeBlock 704 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block720 : treeBlock 720 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block736 : treeBlock 736 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block752 : treeBlock 752 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block768 : treeBlock 768 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block784 : treeBlock 784 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block800 : treeBlock 800 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block816 : treeBlock 816 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block832 : treeBlock 832 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block848 : treeBlock 848 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block864 : treeBlock 864 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block880 : treeBlock 880 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block896 : treeBlock 896 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block912 : treeBlock 912 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block928 : treeBlock 928 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block944 : treeBlock 944 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block960 : treeBlock 960 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block976 : treeBlock 976 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block992 : treeBlock 992 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1008 : treeBlock 1008 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1024 : treeBlock 1024 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1040 : treeBlock 1040 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1056 : treeBlock 1056 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1072 : treeBlock 1072 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1088 : treeBlock 1088 12 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 1100 s10Check = true := (@treeBlock_merge 0 544 556 s10Check (@treeBlock_merge 0 272 272 s10Check (@treeBlock_merge 0 128 144 s10Check (@treeBlock_merge 0 64 64 s10Check (@treeBlock_merge 0 32 32 s10Check (@treeBlock_merge 0 16 16 s10Check s10Block0 s10Block16) (@treeBlock_merge 32 16 16 s10Check s10Block32 s10Block48)) (@treeBlock_merge 64 32 32 s10Check (@treeBlock_merge 64 16 16 s10Check s10Block64 s10Block80) (@treeBlock_merge 96 16 16 s10Check s10Block96 s10Block112))) (@treeBlock_merge 128 64 80 s10Check (@treeBlock_merge 128 32 32 s10Check (@treeBlock_merge 128 16 16 s10Check s10Block128 s10Block144) (@treeBlock_merge 160 16 16 s10Check s10Block160 s10Block176)) (@treeBlock_merge 192 32 48 s10Check (@treeBlock_merge 192 16 16 s10Check s10Block192 s10Block208) (@treeBlock_merge 224 16 32 s10Check s10Block224 (@treeBlock_merge 240 16 16 s10Check s10Block240 s10Block256))))) (@treeBlock_merge 272 128 144 s10Check (@treeBlock_merge 272 64 64 s10Check (@treeBlock_merge 272 32 32 s10Check (@treeBlock_merge 272 16 16 s10Check s10Block272 s10Block288) (@treeBlock_merge 304 16 16 s10Check s10Block304 s10Block320)) (@treeBlock_merge 336 32 32 s10Check (@treeBlock_merge 336 16 16 s10Check s10Block336 s10Block352) (@treeBlock_merge 368 16 16 s10Check s10Block368 s10Block384))) (@treeBlock_merge 400 64 80 s10Check (@treeBlock_merge 400 32 32 s10Check (@treeBlock_merge 400 16 16 s10Check s10Block400 s10Block416) (@treeBlock_merge 432 16 16 s10Check s10Block432 s10Block448)) (@treeBlock_merge 464 32 48 s10Check (@treeBlock_merge 464 16 16 s10Check s10Block464 s10Block480) (@treeBlock_merge 496 16 32 s10Check s10Block496 (@treeBlock_merge 512 16 16 s10Check s10Block512 s10Block528)))))) (@treeBlock_merge 544 272 284 s10Check (@treeBlock_merge 544 128 144 s10Check (@treeBlock_merge 544 64 64 s10Check (@treeBlock_merge 544 32 32 s10Check (@treeBlock_merge 544 16 16 s10Check s10Block544 s10Block560) (@treeBlock_merge 576 16 16 s10Check s10Block576 s10Block592)) (@treeBlock_merge 608 32 32 s10Check (@treeBlock_merge 608 16 16 s10Check s10Block608 s10Block624) (@treeBlock_merge 640 16 16 s10Check s10Block640 s10Block656))) (@treeBlock_merge 672 64 80 s10Check (@treeBlock_merge 672 32 32 s10Check (@treeBlock_merge 672 16 16 s10Check s10Block672 s10Block688) (@treeBlock_merge 704 16 16 s10Check s10Block704 s10Block720)) (@treeBlock_merge 736 32 48 s10Check (@treeBlock_merge 736 16 16 s10Check s10Block736 s10Block752) (@treeBlock_merge 768 16 32 s10Check s10Block768 (@treeBlock_merge 784 16 16 s10Check s10Block784 s10Block800))))) (@treeBlock_merge 816 144 140 s10Check (@treeBlock_merge 816 64 80 s10Check (@treeBlock_merge 816 32 32 s10Check (@treeBlock_merge 816 16 16 s10Check s10Block816 s10Block832) (@treeBlock_merge 848 16 16 s10Check s10Block848 s10Block864)) (@treeBlock_merge 880 32 48 s10Check (@treeBlock_merge 880 16 16 s10Check s10Block880 s10Block896) (@treeBlock_merge 912 16 32 s10Check s10Block912 (@treeBlock_merge 928 16 16 s10Check s10Block928 s10Block944)))) (@treeBlock_merge 960 64 76 s10Check (@treeBlock_merge 960 32 32 s10Check (@treeBlock_merge 960 16 16 s10Check s10Block960 s10Block976) (@treeBlock_merge 992 16 16 s10Check s10Block992 s10Block1008)) (@treeBlock_merge 1024 32 44 s10Check (@treeBlock_merge 1024 16 16 s10Check s10Block1024 s10Block1040) (@treeBlock_merge 1056 16 28 s10Check s10Block1056 (@treeBlock_merge 1072 16 12 s10Check s10Block1072 s10Block1088)))))))
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s6Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0xffffffffffffffff
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 3, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 12, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [11287, 271376, 534039, 795674, 1057794, 1328130]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 12 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172931719476281344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x7f4ccccc704c0000
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s11Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [12, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_127163__k12_aux

open PEqualNP.Outside.V_meta_127163__k12_aux in
theorem PEqualNP.Outside.V_meta_127163__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172931719476281344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172931719476281344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
