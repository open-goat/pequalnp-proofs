import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123276.Source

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

def full : ℕ := ((22300745198530 * 1000000000000000 + 623141535718272) * 1000000000000000 + 648361505980415)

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

def rowM : ℕ := ((5445847423 * 1000000000000000 + 328601499764522) * 1000000000000000 + 166702896582657)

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00f, 0), (0xf000f000f000f0, 4)], [(0xf000f000f000f00, 4)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a, 3)], [(0x5050505050505050, 3)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33, 0), (0xcc00cc00cc00cc, 6)], [(0x3300330033003300, 6)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55, 0), (0xaa00aa00aa00aa, 7)], [(0x5500550055005500, 7)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffff, 0), (0xffff0000, 16)], [(0xffff00000000, 16)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xeee8eee0eee0eac0
def s0Mask : Nat := 0xffffffff
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 7, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 21, 26, 6, 6, 6, 6, 6, 6, 6, 6, 19, 28, 5, 10, 19, 19, 19, 19, 19, 19, 19, 19], rfl⟩
def s0Sample : (Nat × Nat) := (((((396603464886961 * 1000000000000000 + 715331778458126) * 1000000000000000 + 677384925685001) * 1000000000000000 + 551102151992138) * 1000000000000000 + 598454891643910), 14)
def s0Witnesses := unpackWitnesses s0StockWords [277532, 536083, 14876, 800275, 1061898]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x341 (13686065854038 * 1000000000000000 + 861864482897951) 6 3 12 2 2 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0x30e1008407c i
def s0Tags := dagTraceTags s0Mask 14 (dagTagBases s0StockWords 0x3fe0fc730fbbc5d8ee 0x3ec0d4530aa2c5486a 14) 6 s0Data
def s0States := dagTrace s0Mask s0StockWords 6 s0Data
def s0Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s0Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s0Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 3, 0, 1, 4, 5] 0 i.val)
def s0Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 3, 0, 1, 4, 5] 0 i.val)
def s0Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [3, 2, 1, 0, 4, 5] 0 i.val)
def s0Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [3, 2, 1, 0, 4, 5] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [0, 1]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [2, 3]), s0Move1Map, s0Move1Inverse), ((moveSchedule moveStages [4, 5]), s0Move2Map, s0Move2Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 3 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 6 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 3 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 32 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 3 s0States s0Moves s0Links 0) s0StockWords 6 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 7 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1Mask : Nat := 0xffff0000ffff
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2, 3, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 7, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 7 := dagShiftLower (width := 64) (moveSchedule moveStages [6]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0xff00ff00ff00ff
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 21, 37, 51, 6, 6, 6, 6, 6, 6, 6, 6, 19, 35, 49, 50, 52, 5, 19, 19, 19, 19, 19, 19], rfl⟩
def s2Sample : (Nat × Nat) := (((((((((295878213761786 * 1000000000000000 + 626681556843185) * 1000000000000000 + 954482289938437) * 1000000000000000 + 801458645764620) * 1000000000000000 + 143429926495973) * 1000000000000000 + 932672628903700) * 1000000000000000 + 797521408321051) * 1000000000000000 + 45012088253220) * 1000000000000000 + 607946122593286), 25)
def s2Witnesses := unpackWitnesses s2StockWords [289844, 551986, 27188, 812579, 1074707]
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((114900695693 * 1000000000000000 + 393900612467497) * 1000000000000000 + 844435111372413) * 1000000000000000 + 818740843659366) * 1000000000000000 + 234669644129344) * 1000000000000000 + 568736575577299) * 1000000000000000 + 863595316127459) * 1000000000000000 + 974355917470966) * 1000000000000000 + 417335200370077) * 1000000000000000 + 398157426058791) * 1000000000000000 + 268103085804549) * 1000000000000000 + 282721610858131) * 1000000000000000 + 9214818945484) * 1000000000000000 + 797248669574812) * 1000000000000000 + 864306959042822) * 1000000000000000 + 683062036755587) * 1000000000000000 + 750711622488080) * 1000000000000000 + 858765954121729) ((((((((((((((((((((((((((((((((((((((((((((((58 * 1000000000000000 + 994242652468985) * 1000000000000000 + 925527674062177) * 1000000000000000 + 636242356588302) * 1000000000000000 + 55571538177511) * 1000000000000000 + 222247373009755) * 1000000000000000 + 634679686555627) * 1000000000000000 + 772084429381937) * 1000000000000000 + 664950713017324) * 1000000000000000 + 740673391738931) * 1000000000000000 + 857544798423051) * 1000000000000000 + 383290684316572) * 1000000000000000 + 439537439373782) * 1000000000000000 + 337275007125960) * 1000000000000000 + 675843405333277) * 1000000000000000 + 755727821388065) * 1000000000000000 + 437882535469729) * 1000000000000000 + 280990488339631) * 1000000000000000 + 734549166324366) * 1000000000000000 + 953030704793305) * 1000000000000000 + 569980802886199) * 1000000000000000 + 406474319022819) * 1000000000000000 + 403461194935960) * 1000000000000000 + 169359670774014) * 1000000000000000 + 717452104815699) * 1000000000000000 + 202358824615857) * 1000000000000000 + 437035988378895) * 1000000000000000 + 895296984954535) * 1000000000000000 + 188359242615173) * 1000000000000000 + 174888347171658) * 1000000000000000 + 178090230198862) * 1000000000000000 + 883992462787660) * 1000000000000000 + 371522268549205) * 1000000000000000 + 836618789306640) * 1000000000000000 + 513574239305567) * 1000000000000000 + 452273451690229) * 1000000000000000 + 94898385115082) * 1000000000000000 + 869696081476991) * 1000000000000000 + 13595541208924) * 1000000000000000 + 365729859740193) * 1000000000000000 + 356812331744659) * 1000000000000000 + 867201481920961) * 1000000000000000 + 279559511987955) * 1000000000000000 + 930599940621060) * 1000000000000000 + 288056028304927) * 1000000000000000 + 242563270031116) * 1000000000000000 + 470737570889759) 13 6 12 7 1 6
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 (((((((((((((((((((((((((2402837 * 1000000000000000 + 187551423308609) * 1000000000000000 + 495488878044018) * 1000000000000000 + 687933632002034) * 1000000000000000 + 832747647326205) * 1000000000000000 + 165354672083389) * 1000000000000000 + 63055709483558) * 1000000000000000 + 163388744979975) * 1000000000000000 + 876947685889617) * 1000000000000000 + 460435513073819) * 1000000000000000 + 11988008703658) * 1000000000000000 + 600646944266032) * 1000000000000000 + 49610437197368) * 1000000000000000 + 705226952167930) * 1000000000000000 + 265182422295555) * 1000000000000000 + 397988163481873) * 1000000000000000 + 599960342973834) * 1000000000000000 + 641739043175776) * 1000000000000000 + 628604352494155) * 1000000000000000 + 445681303818813) * 1000000000000000 + 113500729815803) * 1000000000000000 + 876542929353896) * 1000000000000000 + 249779313208109) * 1000000000000000 + 734808750351323) * 1000000000000000 + 1583884037259) * 1000000000000000 + 653763450802048) i
def s2Tags := dagTraceTags s2Mask 25 (dagTagBases s2StockWords ((42534648 * 1000000000000000 + 85775842695331) * 1000000000000000 + 789659669675640) ((42202097 * 1000000000000000 + 682130015569572) * 1000000000000000 + 47818760015580) 25) 7 s2Data
def s2States := dagTrace s2Mask s2StockWords 7 s2Data
def s2Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s2Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [6]), s2Move0Map, s2Move0Inverse)]
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 64 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 67 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 7 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 67 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 32 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 67 s2States s2Moves s2Links 0) s2StockWords 7 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block16 : treeBlock 16 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block32 : treeBlock 32 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block48 : treeBlock 48 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block64 : treeBlock 64 3 s2Check = true := by decide +kernel
theorem s2Verified : treeBlock 0 67 s2Check = true := (@treeBlock_merge 0 32 35 s2Check (@treeBlock_merge 0 16 16 s2Check s2Block0 s2Block16) (@treeBlock_merge 32 16 19 s2Check s2Block32 (@treeBlock_merge 48 16 3 s2Check s2Block48 s2Block64)))
theorem s2Blocks : treeBlock 0 67 s2Check = true := s2Verified
theorem s2Known : Known s2Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 8 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s3Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 3, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 8, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 8 := dagShiftLower (width := 64) (moveSchedule moveStages [0, 1]) s2Stock (by decide +kernel)
def s4Mask : Nat := 0xffffffffffffffff
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3, 4, 5]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s3Fact, s0Fact, s1Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 21, 26, 37, 42, 51, 6, 6, 6, 6, 6, 60, 19, 35, 49, 50, 5, 10, 60, 60, 60, 60, 60], rfl⟩
def s4Sample : (Nat × Nat) := ((((((((((((((((((((((((((((((((((((((10386386556235 * 1000000000000000 + 543686167717532) * 1000000000000000 + 194492167291395) * 1000000000000000 + 147998103009802) * 1000000000000000 + 847279072010045) * 1000000000000000 + 678761064137299) * 1000000000000000 + 604372967390447) * 1000000000000000 + 655697830183608) * 1000000000000000 + 427868100432776) * 1000000000000000 + 97426169885168) * 1000000000000000 + 684584574186547) * 1000000000000000 + 722251188825903) * 1000000000000000 + 381517035436600) * 1000000000000000 + 501430716855995) * 1000000000000000 + 455728877342152) * 1000000000000000 + 710799118678695) * 1000000000000000 + 655686072419591) * 1000000000000000 + 823866332504237) * 1000000000000000 + 753668555828482) * 1000000000000000 + 130503511488457) * 1000000000000000 + 354778879197176) * 1000000000000000 + 594838238185954) * 1000000000000000 + 50439494034502) * 1000000000000000 + 951418278724246) * 1000000000000000 + 858068245964745) * 1000000000000000 + 462419567980120) * 1000000000000000 + 120813734743478) * 1000000000000000 + 125077745609862) * 1000000000000000 + 545014393599210) * 1000000000000000 + 176883604970283) * 1000000000000000 + 820873999355691) * 1000000000000000 + 175305063720477) * 1000000000000000 + 228118885071327) * 1000000000000000 + 243449961523778) * 1000000000000000 + 896333786335513) * 1000000000000000 + 36219440685770) * 1000000000000000 + 259830311936292) * 1000000000000000 + 756779641078790), 105)
def s4Witnesses := unpackWitnesses s4StockWords [293948, 551986, 31292, 816178, 1074723, 1336851]
set_option maxRecDepth 32768 in
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3176 48) 4398046511104) 96) (Nat.add (Nat.shiftLeft 52937823361 48) 216606763920461)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4398059397312 48) 201218) 96) (Nat.add (Nat.shiftLeft 819797001 48) 202310152126528))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 51558219776 48) 211107306274816) 96) (Nat.add (Nat.shiftLeft 3297490404847 48) 171592533409792)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 208779434003421 48) 4398058946671) 96) (Nat.add (Nat.shiftLeft 75522704932864 48) 207268391493632)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3216964059136 48) 49967267840) 96) 12137453) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 243816703459328 48) 200947561139034) 96) (Nat.add (Nat.shiftLeft 79164837199917 48) 71055939130305))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3107437421356 48) 186367221090755) 48) 2839) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73416051867776 48) 47563669504) 48) 2825)))) 1488) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 43980476609664 48) 47077309698) 96) 0) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 734538467 48) 65970697666560) 48) 0)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 726208512 48) 11341888) 96) (Nat.add (Nat.shiftLeft 46258106625 48) 721955516)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26388279066624 48) 46054419969) 96) (Nat.add (Nat.shiftLeft 188499317234356 48) 11737099825962)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 167240188559360 48) 187124922195968) 96) (Nat.add (Nat.shiftLeft 2920594538538 48) 136453762056192)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 712252042 48) 86458782187562) 96) (Nat.add (Nat.shiftLeft 35253091565568 48) 0))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 41 48) 264751777485701) 96) (Nat.add (Nat.shiftLeft 180267980954170 48) 20400071245864)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 237607037173760 48) 179359591186432) 48) 2793943334912))))) 2928) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 43423270593 48) 177710317453312) 96) (Nat.add (Nat.shiftLeft 2769230495784 48) 74947431497728)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 674249226 48) 11553495580672) 96) (Nat.add (Nat.shiftLeft 43050860544 48) 0))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 10490215 48) 216646472334273) 96) (Nat.add (Nat.shiftLeft 174483046400000 48) 2723069972711)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 145410412773376 48) 0) 96) (Nat.add (Nat.shiftLeft 2698591928423 48) 61752151536257)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 172075717230592 48) 2687602810944) 96) (Nat.add (Nat.shiftLeft 41927049216 48) 2498)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4398046511142 48) 238319145479489) 96) (Nat.add (Nat.shiftLeft 169618568911266 48) 7041665990656))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 41256117826 48) 643832215) 96) (Nat.add (Nat.shiftLeft 4398056514405 48) 143663955181568)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 624238592 48) 2551294459941) 48) 30855045054464)))) 1440) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 162735237103616 48) 9659008) 96) (Nat.add (Nat.shiftLeft 39511130112 48) 2336)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83562883711012 48) 136408161320960) 96) 2493456126016)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 38923403264 48) 607402233) 96) (Nat.add (Nat.shiftLeft 90400891076643 48) 132078834431053)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 155032213260495 48) 4398046511138) 48) 278176441970561))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 153726543200256 48) 0) 96) 152710783436972) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8796093022208 48) 37030723584) 96) (Nat.add (Nat.shiftLeft 151460947953819 48) 4398055530560))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2351695921152 48) 36725587968) 48) 570994688) 96) (Nat.add (Nat.shiftLeft 2336495763456 48) 36490706944)))))) 5904) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149397785034752 48) 0) 96) 148309515700332) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8796101845120 48) 36121608192) 96) 0)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 146870701654016 48) 2290358419489) 96) (Nat.add (Nat.shiftLeft 88064741739074 48) 142946175287296)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8515680 48) 67104804175872) 48) 141564808544256))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8381056 48) 130629) 96) (Nat.add (Nat.shiftLeft 2040 48) 4398046511104)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 34176105036 48) 530585575) 96) (Nat.add (Nat.shiftLeft 6569177514368 48) 0))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 137930179350528 48) 8192415) 96) (Nat.add (Nat.shiftLeft 66039417270980 48) 0)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2141057974272 48) 126923) 48) 0)))) 1488) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2112318603264 48) 125825) 96) (Nat.add (Nat.shiftLeft 515117056 48) 2108845719552)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 124877 48) 0) 48) 0)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 32699318272 48) 1938) 96) (Nat.add (Nat.shiftLeft 48378511622144 48) 123906)) 144) (Nat.add (Nat.shiftLeft 7865373 48) 160285545846787))) 672) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 494669824 48) 2024036892701) 96) (Nat.add (Nat.shiftLeft 114586909529537 48) 1874)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 23987634843741 48) 206158548929) 48) 0)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1989684740160 48) 30889738240) 96) (Nat.add (Nat.shiftLeft 126445392764928 48) 1972480507904)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 117253 48) 479733529) 48) 57174612074716))))) 2928) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 27487790809346 48) 470554366) 96) (Nat.add (Nat.shiftLeft 23911173455872 48) 29997924352)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 467681280 48) 0) 96) (Nat.add (Nat.shiftLeft 29897636366 48) 1765))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15088236888091 48) 149671020443650) 96) (Nat.add (Nat.shiftLeft 120608050382553 48) 8796093022235)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 105621835855171 48) 457975494) 96) (Nat.add (Nat.shiftLeft 57174604644379 48) 13429322809344)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 453252798 48) 15046360956954) 96) (Nat.add (Nat.shiftLeft 263980351488000 48) 449851392)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 109194 48) 446959616) 48) 1824388022298)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149602300962881 48) 113708185421426) 96) (Nat.add (Nat.shiftLeft 17592186044441 48) 211243671591810)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1634 48) 52776564809984) 48) 27181814977)))) 1440) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1618 48) 4398046511129) 96) (Nat.add (Nat.shiftLeft 74835510165504 48) 110239999329859)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4398046511129 48) 206158532482) 96) (Nat.add (Nat.shiftLeft 418648064 48) 1712651763712))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26710114304 48) 109266115493888) 96) (Nat.add (Nat.shiftLeft 6496536 48) 163647448154112)) 144) 26175602688)) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 408686592 48) 1672906539008) 96) (Nat.add (Nat.shiftLeft 98767 48) 403972096)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6303896 48) 4561255628674) 96) (Nat.add (Nat.shiftLeft 105145094374903 48) 13194145779840))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6193984 48) 96705) 48) 395584956) 96) (Nat.add (Nat.shiftLeft 181895108985024 48) 24545329152))))))) 11808) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 100401302996402 48) 14757547135168) 96) (Nat.add (Nat.shiftLeft 92614 48) 98084168140178)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5924980310166 48) 26800596017347) 96) (Nat.add (Nat.shiftLeft 96692966797312 48) 5726613))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 155260384270021 48) 359141376) 96) (Nat.add (Nat.shiftLeft 1468912369664 48) 22885258433)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1361 48) 8796098592853) 96) (Nat.add (Nat.shiftLeft 14087492817025 48) 92225832748347)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 13194145005760 48) 85378) 96) (Nat.add (Nat.shiftLeft 348151808 48) 1421706622272)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 21794652160 48) 89198954545152) 96) (Nat.add (Nat.shiftLeft 5300480 48) 21693283861))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 87275882939637 48) 5755340062739) 96) (Nat.add (Nat.shiftLeft 206776905579393 48) 1260)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8796093022227 48) 184855392419840) 48) 86178844426240)))) 1488) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1330416451603 48) 88167088731329) 96) (Nat.add (Nat.shiftLeft 1233 48) 8796093022208)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 20603731968 48) 84252225963208) 96) (Nat.add (Nat.shiftLeft 8796098011538 48) 203704562166148))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1187 48) 13194139533330) 96) (Nat.add (Nat.shiftLeft 140963345933507 48) 80267570053120)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1250959556608 48) 74182) 96) 1241295880192))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73606 48) 294498304) 96) (Nat.add (Nat.shiftLeft 17 48) 132284992716800)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 76693375815680 48) 1196165169169) 96) (Nat.add (Nat.shiftLeft 92702574116864 48) 76006962495488))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17 48) 70506183131136) 96) (Nat.add (Nat.shiftLeft 289148928 48) 1183284772992)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 69581 48) 71180492997640) 48) 14301184131088))))) 2928) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 13469017505921 48) 70370891661312) 96) (Nat.add (Nat.shiftLeft 1098458804992 48) 16912284609)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263463911 48) 26388279066639) 96) (Nat.add (Nat.shiftLeft 123917775929344 48) 67623186334678))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8796093022223 48) 88098369175552) 96) (Nat.add (Nat.shiftLeft 979 48) 4398050517056)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 16391602176 48) 66192140668928) 96) (Nat.add (Nat.shiftLeft 1031882670080 48) 16106389504)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3863616 48) 15804399616) 96) 3850368) 144) (Nat.add (Nat.shiftLeft 63852448063488 48) 14)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132010114809856 48) 238359393) 96) (Nat.add (Nat.shiftLeft 193514046488589 48) 106185936338944)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 223875923 48) 13194143002880) 48) 0)))) 1440) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57055419301888 48) 885920890892) 96) (Nat.add (Nat.shiftLeft 181419418583040 48) 55526621208576)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3260800 48) 49936) 96) (Nat.add (Nat.shiftLeft 776 48) 17592186044428))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 22196390985728 48) 52714281107456) 96) (Nat.add (Nat.shiftLeft 3117440 48) 0)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 52025135235819 48) 8796093022208) 48) 0))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 734 48) 57174607642752) 96) 0) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 12099256320 48) 49343805522636) 48) 8796093022219)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 48447231144451 48) 186130432) 96) (Nat.add (Nat.shiftLeft 747562037312 48) 0)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 181932032 48) 2794240) 48) 11359485952)))))) 5904) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 46387794281120 48) 13194142273728) 96) (Nat.add (Nat.shiftLeft 42627 48) 0)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 710884196352 48) 11056971776) 96) (Nat.add (Nat.shiftLeft 656 48) 13194139533322))) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 61720699076608 48) 43227772092416) 96) 0) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 42277510578789 48) 8796093022208) 96) 0))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 10036745537 48) 156242513) 96) (Nat.add (Nat.shiftLeft 13194141958208 48) 0)) 144) (Nat.add (Nat.shiftLeft 624028549129 48) 17660905521152)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 151785472 48) 0) 96) (Nat.add (Nat.shiftLeft 9532342272 48) 38829725581312)) 144) 0))) 1488) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2249728 48) 34947) 96) 0) 192) (Nat.add (Nat.shiftLeft 569353567431 48) 132010114809856)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 31427349447106 48) 30786327416896) 96) (Nat.add (Nat.shiftLeft 7516454912 48) 117182903)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35184372088832 48) 7183532032) 96) (Nat.add (Nat.shiftLeft 29208998838272 48) 1648064)))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 25665 48) 0) 96) (Nat.add (Nat.shiftLeft 6 48) 5504000851968)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26320633331712 48) 408073688512) 96) (Nat.add (Nat.shiftLeft 22785 48) 0))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 381195124736 48) 22657) 96) (Nat.add (Nat.shiftLeft 23244363005952 48) 1376384)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5620629504 48) 22953378971648) 48) 341719633984))))) 2928) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5301862400 48) 82063360) 96) (Nat.add (Nat.shiftLeft 1269956 48) 137919989809152)) 192) (Nat.add (Nat.shiftLeft 4600365056 48) 0)) 384) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 68730880 48) 0) 48) 0) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17192754086136 48) 9060267065344) 48) 4110680064))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 63451136 48) 258788556803) 96) (Nat.add (Nat.shiftLeft 206845624989774 48) 0)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14274 48) 0) 48) 0)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14020 48) 13831994609664) 96) (Nat.add (Nat.shiftLeft 213691400192 48) 3289120768)) 144) (Nat.add (Nat.shiftLeft 207282503680 48) 12100)))) 1440) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 11026254790656 48) 0) 96) 0) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 590848 48) 2399413121) 96) (Nat.add (Nat.shiftLeft 9690556665995 48) 4398046511104))) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 133 48) 26388279066624) 48) 2049703936) 144) (Nat.add (Nat.shiftLeft 1 48) 211793427300352))) 720) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 29102080 48) 1) 96) (Nat.add (Nat.shiftLeft 163414915678208 48) 0)) 192) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5582 48) 0) 48) 0)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 78618034176 48) 0) 48) 0) 96) (Nat.add (Nat.shiftLeft 254656 48) 142799097561089)))))))) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 692819879740 48) 162770955043443) 96) (Nat.add (Nat.shiftLeft 207891840388517 48) 232067424109446)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 102414377503041 48) 36843491388004) 48) 169164148186150)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35586636400490 48) 56970334458531) 96) (Nat.add (Nat.shiftLeft 105785729747626 48) 57182834688104)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 179495577896963 48) 151796018479920) 48) 264582389311531))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 16536261919362 48) 80610637858856) 96) (Nat.add (Nat.shiftLeft 177662566217101 48) 239200191800124)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 113853476758260 48) 81465612277449) 48) 84824300734556)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 161412808255094 48) 77230071973911) 48) 257512850492680) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57600144607245 48) 151870087792512) 48) 132206074407024)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2242931659404 48) 80546173502504) 96) (Nat.add (Nat.shiftLeft 20955311162250 48) 152992080283981)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 252725824154260 48) 28989500331689) 48) 58967389309484)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 110992241014167 48) 112439654453321) 96) (Nat.add (Nat.shiftLeft 130169492379860 48) 159180801534344)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 46360765792397 48) 60070541633640) 48) 231412438679000))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154990312372125 48) 150411463373497) 96) (Nat.add (Nat.shiftLeft 188619901117205 48) 148368656050692)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 266083981632064 48) 82636916807656) 48) 4629312107646)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 140974207011910 48) 191326590468220) 48) 90435151159299) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 214688244723456 48) 35877476673539) 48) 18040351851136))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 40701350456454 48) 256770353803586) 96) (Nat.add (Nat.shiftLeft 145689663300424 48) 44124653360372)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 90727913791689 48) 74388603758678) 48) 161364120767647)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 217931541744328 48) 94979083111694) 96) (Nat.add (Nat.shiftLeft 176348129089738 48) 253618657218572)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 94676163242024 48) 18459870359978) 48) 141477789310740))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 140757953806576 48) 228699024359432) 96) (Nat.add (Nat.shiftLeft 43962530922740 48) 73116195786857)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 58966986655998 48) 108450047378971) 48) 108938218966081)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 195715259088176 48) 175300367879121) 48) 10981237473317) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 7168991175665 48) 152448391189118) 48) 14251158869015)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88030890427344 48) 118747803094852) 96) (Nat.add (Nat.shiftLeft 29284436037778 48) 212708675060966)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35272298351086 48) 57004610310195) 48) 246325636748073)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 266714685318320 48) 174986449119626) 96) (Nat.add (Nat.shiftLeft 220230387923724 48) 235695510362776)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 219778714261610 48) 13540400313626) 48) 167172035969521))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 78066604646415 48) 14156250064896) 96) (Nat.add (Nat.shiftLeft 143457433722496 48) 13362659592676)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 268600161154967 48) 48660388449801) 48) 110590414333188)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 145862132994451 48) 116421071591960) 48) 270593242963856) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 232314281170394 48) 14242554254503) 48) 131969478164710)))))) 5184) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 127857965526862 48) 177171931423380) 96) (Nat.add (Nat.shiftLeft 19866986879558 48) 35319811424406)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54161534171262 48) 35464206093705) 48) 237505827143800)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 66933206558722 48) 10888364323657) 96) (Nat.add (Nat.shiftLeft 71047605839547 48) 21893071772177)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53745524756261 48) 143281333113714) 48) 18849328080463))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 243789103358052 48) 27984276646438) 96) (Nat.add (Nat.shiftLeft 47883810791840 48) 107777985690998)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 249911790587974 48) 178341830429868) 48) 89623603654854)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 214628933068812 48) 90835338798928) 48) 4094864710160) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 207883237870881 48) 12155695305944) 48) 113957050148429)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 7119045251074 48) 108250362584288) 96) (Nat.add (Nat.shiftLeft 16084716554484 48) 215719299048028)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 221292192222691 48) 55606277252272) 48) 116575127941517)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216699935715992 48) 171743496963697) 96) (Nat.add (Nat.shiftLeft 149712899568240 48) 13673498158951)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 29155262718 48) 117360895979332) 48) 112884948942531))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149974431046054 48) 35902035364294) 96) (Nat.add (Nat.shiftLeft 3755697285276 48) 70497874740228)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54985285978434 48) 144926224476942) 48) 36939180854296)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141407019214576 48) 21482252280430) 48) 930319706639) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26429119004802 48) 126706176003908) 48) 253588037712067))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 147790446235401 48) 60614375061518) 96) (Nat.add (Nat.shiftLeft 110216831630940 48) 147573370882787)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 48799827695745 48) 141713576145103) 48) 218348410466828)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189462870953744 48) 218541562351717) 96) (Nat.add (Nat.shiftLeft 13540356276134 48) 228727572398326)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 98171688005464 48) 42606378191653) 48) 2586594807404))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 84822165841974 48) 214963803445864) 96) (Nat.add (Nat.shiftLeft 253219005633127 48) 231327347808384)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 100894370988242 48) 78392612379788) 48) 88625581205160)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 16808672526948 48) 67210238448678) 48) 149564072326210) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 98616233732417 48) 40863617528978) 48) 213479615666595)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 22390336603978 48) 3368797872282) 96) (Nat.add (Nat.shiftLeft 20136510869769 48) 110790866150709)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163317224383053 48) 114566419851288) 48) 187366929933944)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 231488473043558 48) 14440097584150) 96) (Nat.add (Nat.shiftLeft 246373443568789 48) 230901543108657)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6287866303028 48) 143367239407372) 48) 96920099031420))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1934392639638 48) 263118909018216) 96) (Nat.add (Nat.shiftLeft 53616260392154 48) 137465822589320)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 7998098397964 48) 88615917856280) 48) 14884276396640)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141186715095589 48) 255101888701698) 48) 101967096908861) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 41485326698644 48) 231269577559433) 48) 58964436519068))))))) 10320) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 108482075113334 48) 3561146076257) 96) (Nat.add (Nat.shiftLeft 151944171290917 48) 128781325203468)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 71923530881433 48) 35831071909267) 48) 232584672188939)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53740940375706 48) 19311401133016) 96) (Nat.add (Nat.shiftLeft 107857372201793 48) 40066932107313)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 72947875747276 48) 83723727866002) 48) 108311437205653))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263145753137961 48) 80013132476720) 96) (Nat.add (Nat.shiftLeft 150659536346261 48) 10257262859393)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35772349030962 48) 84699076788770) 48) 27077967562786)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 28918170854666 48) 90422929289028) 48) 40832581846723) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 143076511341347 48) 71626243465574) 48) 54195180860507)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35412099203593 48) 68392024328528) 96) (Nat.add (Nat.shiftLeft 162466736962514 48) 10154993644185)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3804908757506 48) 84829634068944) 48) 141770756345892)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 241701586531394 48) 84323202141240) 96) (Nat.add (Nat.shiftLeft 37358929402980 48) 186872299682950)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 72072395491632 48) 58146534774930) 48) 214492231242439))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70385139843188 48) 161216178620419) 96) (Nat.add (Nat.shiftLeft 71889171138816 48) 264510984955012)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 162766894981703 48) 67149711030406) 48) 28072035365920)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 219955216883790 48) 39994962548225) 48) 247323551109440) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8962465614249 48) 40692285783193) 48) 87197067498185))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154980981816592 48) 166491440130835) 96) (Nat.add (Nat.shiftLeft 151048689964581 48) 66610803188490)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88275781120593 48) 40503729531937) 48) 265578092442877)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 235901826630467 48) 169328285137459) 96) (Nat.add (Nat.shiftLeft 266399858982211 48) 61156455441860)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 55769236788760 48) 38570397537239) 48) 85782077997324))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 99781773133839 48) 221079210683392) 96) (Nat.add (Nat.shiftLeft 242390240663776 48) 11841325576432)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 258530609413 48) 123154043958413) 48) 227655386645309)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 102186168564739 48) 231181935218220) 48) 96912633305304) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216338411881098 48) 10277360915240) 48) 172159505275233)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 151484773855632 48) 60723130125964) 96) (Nat.add (Nat.shiftLeft 269876959190248 48) 16805045469762)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 194753420083363 48) 275221655217154) 48) 51337518662448)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 39651339994308 48) 2481169010723) 96) (Nat.add (Nat.shiftLeft 66125451692286 48) 216338614804624)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 13471768006664 48) 277506464005426) 48) 151373104704083))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 9861307972937 48) 72080008553147) 96) (Nat.add (Nat.shiftLeft 230041212741161 48) 40932546593185)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 195229440172888 48) 95212988392257) 48) 37043275394610)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 158701395676960 48) 67220584466622) 48) 215238994120843) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 224560816378376 48) 259504242628896) 48) 154770356805650)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 44960598604033 48) 37990114534224) 96) (Nat.add (Nat.shiftLeft 19829293894199 48) 483414511779)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 44856785896202 48) 55082696344380) 48) 38842913051187)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 213525323615404 48) 72718679417176) 96) (Nat.add (Nat.shiftLeft 54160368083086 48) 125688519316360)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 247341029702928 48) 155633745877774) 48) 41344229323788))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 275483014832912 48) 227742053384550) 96) (Nat.add (Nat.shiftLeft 141856545455651 48) 61638296470464)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93459034385472 48) 38358621929716) 48) 143132758019043)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 66120888289466 48) 215273123397771) 48) 140944231567400) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 167761458632960 48) 153722451841814) 48) 44627205957017)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54472840585915 48) 230040944306725) 96) (Nat.add (Nat.shiftLeft 53917027749410 48) 90506326205272)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93013964931881 48) 5810102512644) 48) 248674328939168)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 33683818317994 48) 1246245173384) 96) (Nat.add (Nat.shiftLeft 221278361980936 48) 152158983035136)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 150109981673682 48) 9374102331929) 48) 53365610390114))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 91296049088034 48) 53886950394914) 96) (Nat.add (Nat.shiftLeft 81707601114050 48) 38745210915906)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 178237083256980 48) 37527892297798) 48) 35827020023936)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 55354940215944 48) 210816207425) 48) 85764090111232) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 152086136390611 48) 150216284186417) 48) 62163951034970))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83874614002212 48) 27730605651490) 96) (Nat.add (Nat.shiftLeft 10501337527257 48) 258440368136989)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 146513229866500 48) 19576473785536) 48) 8941317392498)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3324820410503 48) 192724340887304) 96) (Nat.add (Nat.shiftLeft 123158289789216 48) 148761496111308)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 9278001862796 48) 176390552685976) 48) 6701980123675))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 67147865137244 48) 238398723208161) 96) (Nat.add (Nat.shiftLeft 96811318240026 48) 13609763105284)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 248603461846656 48) 33049371117670) 48) 576562218383)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 20135414059976 48) 275928869354772) 48) 157295734663955) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 238331038674097 48) 48991287059211) 48) 18179300782636)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53758133024993 48) 266441122944038) 96) (Nat.add (Nat.shiftLeft 34193183065666 48) 244816692065332)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 204417040020291 48) 69964359656834) 48) 56462102285958)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73880240179811 48) 22202167692369) 48) 134828944838674) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 219533028740352 48) 277658365007368) 48) 14604734509593))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 843254340884 48) 8816556507376) 96) (Nat.add (Nat.shiftLeft 216604395986952 48) 36712609243429)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6677551154540 48) 66113153927218) 48) 163647039276162)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 256414388996903 48) 211539254024487) 48) 129081980836236) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 107204028000653 48) 57749111659712) 48) 227904658280529)))))))) 20640) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 13539977675809 48) 90491876184776) 96) (Nat.add (Nat.shiftLeft 105108588471060 48) 36640685315828)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 213393920524809 48) 48521345327484) 48) 107761057453076)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3386062443528 48) 82415624859908) 96) (Nat.add (Nat.shiftLeft 142851562205776 48) 107179076085913)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4483511755040 48) 10480894714375) 48) 67147913771012))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 266404075074642 48) 17854472875075) 96) (Nat.add (Nat.shiftLeft 35644172125332 48) 67989952945193)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 61076889362806 48) 161378733722995) 48) 42052438035908)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 279699828611228 48) 54039832488328) 48) 9062447189760) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 172089140781264 48) 230932726743564) 48) 208050414634016)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 205692563407753 48) 118854705653309) 96) (Nat.add (Nat.shiftLeft 172698695197794 48) 1690288030339)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 67201219248440 48) 54159683416194) 48) 52004008481057)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 60213299094705 48) 142864661113809) 96) (Nat.add (Nat.shiftLeft 8954003458096 48) 277634944147563)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15632046505419 48) 181412873975708) 48) 204839389795032))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 84819991717443 48) 101952050929251) 96) (Nat.add (Nat.shiftLeft 125119255826374 48) 47342645003024)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 107822152450436 48) 87159396880648) 48) 99798700208380)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 145462910837518 48) 26553974131108) 48) 242448910311145) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 159391947160046 48) 168081217696663) 48) 1696027795992))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 102359832838979 48) 101914469964851) 96) (Nat.add (Nat.shiftLeft 125116907020675 48) 47363972907954)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54635264758803 48) 38570409891336) 48) 22009593383232)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 139016349039379 48) 78970558214448) 96) (Nat.add (Nat.shiftLeft 246684823920290 48) 82484484428259)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 168388806975516 48) 124035482923330) 48) 4402953850696))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35356389411109 48) 6568029486668) 96) (Nat.add (Nat.shiftLeft 61685164623878 48) 163440478192764)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 256414362782469 48) 202743157987456) 48) 86325841629394)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 106851023046272 48) 268768856050576) 48) 2233402228877) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1101654020108 48) 206506453419025) 48) 263542959393068)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 145898026243635 48) 229147449261952) 96) (Nat.add (Nat.shiftLeft 85762579138550 48) 4475305646207)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35365293393799 48) 261690778008928) 48) 139227071224980)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8679942310845 48) 18040141979379) 96) (Nat.add (Nat.shiftLeft 15417667228136 48) 181077128134942)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54491880251904 48) 202912785375294) 48) 34669035162869))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142901033139439 48) 83697849403350) 96) (Nat.add (Nat.shiftLeft 4956204122237 48) 16785256158087)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 225140062066900 48) 134991511978376) 48) 8290144110988)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88496194592544 48) 16779900387824) 48) 141976524705823) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4207050421313 48) 262993201531201) 48) 33510595548260)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 19662779060806 48) 35305986736862) 96) (Nat.add (Nat.shiftLeft 54157092151419 48) 157591456453125)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 114775508300080 48) 135155240841808) 48) 5937335233097)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70894597578387 48) 229830725697929) 96) (Nat.add (Nat.shiftLeft 181438645875998 48) 134462622163985)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 248047079687712 48) 31098990156849) 48) 71718393641391))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 92489379022738 48) 56907856949368) 96) (Nat.add (Nat.shiftLeft 266425918017799 48) 152574718259424)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132393115443600 48) 179273579225357) 48) 62086491282952)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 225981855080927 48) 154277121113360) 48) 87992100978896) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 200661413228364 48) 32898680322099) 48) 213159245805391)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 96895746983951 48) 40690574507136) 96) (Nat.add (Nat.shiftLeft 52012590551751 48) 278126277639440)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 139141087986446 48) 8643973084709) 48) 13640971394898)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 85520425374190 48) 181077891501854) 96) (Nat.add (Nat.shiftLeft 230419721905169 48) 259591522395691)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 33472962336820 48) 279046393723203) 48) 73750105048976))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57113922303095 48) 109090381023974) 96) (Nat.add (Nat.shiftLeft 20005836164182 48) 19804431697939)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 236541107618688 48) 215908545664200) 48) 8538697052396)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 258478180619 48) 105561830532481) 48) 213912464494404) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 32105203970755 48) 149841287082438) 48) 84710873630452))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57319409637484 48) 109032536327943) 96) (Nat.add (Nat.shiftLeft 117806689041680 48) 129795004128014)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8008315819173 48) 4894806711490) 48) 82495121166794)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 27445139218460 48) 115256640680912) 96) (Nat.add (Nat.shiftLeft 197964982067254 48) 30133667192371)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 213132336197376 48) 17718951741276) 48) 58556434964592))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141064399000583 48) 95609760592132) 96) (Nat.add (Nat.shiftLeft 126358886046283 48) 7784159556504)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141220190755680 48) 225978700964306) 48) 67484492188701)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 72109394363777 48) 212210852079176) 48) 31923536052226) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142595069080786 48) 88086085338950) 48) 268563519692915)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 150865507880801 48) 29008230878468) 96) (Nat.add (Nat.shiftLeft 49216367626259 48) 148339637202816)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132438794967968 48) 11024409362894) 48) 221450452159516)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 238383684125697 48) 203962903740456) 48) 31664982405364) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 248264962216329 48) 48500004897482) 48) 107759656581230))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73899659283078 48) 204532815120739) 96) (Nat.add (Nat.shiftLeft 122897483618503 48) 7679493909888)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 176413099170923 48) 235326109222334) 48) 14501680273435)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 255103996526849 48) 219117427732302) 48) 31180674503875) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142164038545705 48) 48499870621972) 48) 107756494026797))))))) 10320) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 108938011872647 48) 14452594490640) 96) (Nat.add (Nat.shiftLeft 121948300124752 48) 78093557544345)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57656819653641 48) 155336088617390) 48) 155256354982171)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 264773477478721 48) 209461871345725) 96) (Nat.add (Nat.shiftLeft 12232100868100 48) 142636277067398)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70488274765554 48) 269250353772654) 48) 224541354332230))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 229124991457444 48) 121247473426637) 96) (Nat.add (Nat.shiftLeft 77937333781388 48) 88433380887320)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2228353171892 48) 141563964575771) 48) 118556244624257)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 199721220901174 48) 29937180789859) 48) 116013721218211) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 41249952563908 48) 557013594220) 48) 3556687778822)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216343973438724 48) 118511772559763) 96) (Nat.add (Nat.shiftLeft 181799043564440 48) 185179765218008)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 231607557646722 48) 154662584128519) 48) 44011661820304)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 258935863648264 48) 32695778766117) 96) (Nat.add (Nat.shiftLeft 2030399157676 48) 86987366074190)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163766291727475 48) 80501053475591) 48) 46613041584430))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93760068788618 48) 249599375196824) 96) (Nat.add (Nat.shiftLeft 141227707014264 48) 231752378618231)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154877911313168 48) 53634539467184) 48) 199064556405524)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 30614854491651 48) 107417143110464) 48) 33100034868906) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 268837625880683 48) 13555364729350) 48) 188177577554177))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 112628338398163 48) 7301507425933) 96) (Nat.add (Nat.shiftLeft 36737544378851 48) 230925811335562)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 181084673679370 48) 255932913156225) 48) 185032583475022)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 98800661587188 48) 142480122075625) 96) (Nat.add (Nat.shiftLeft 71574057854098 48) 110026292786703)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 147472179578118 48) 173739507908852) 48) 115999485065999))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 7237645212977 48) 88406738344512) 96) (Nat.add (Nat.shiftLeft 19819261116824 48) 1101201947674)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 66606462727393 48) 178933243342660) 48) 28669141949028)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 19282666866883 48) 71580072763636) 48) 54153858523239) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263094023214342 48) 137390662222113) 48) 113040386798350)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6753333296268 48) 88146688088499) 96) (Nat.add (Nat.shiftLeft 230924486951325 48) 221278448340505)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 224105059120273 48) 171236594675524) 48) 28222465389156)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 19278371774499 48) 71571214393584) 96) (Nat.add (Nat.shiftLeft 54153841746018 48) 10086793185282)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 193725600480532 48) 112490635129232) 48) 217833795847565))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14710317488040 48) 219777674074170) 96) (Nat.add (Nat.shiftLeft 154281101509463 48) 140805220860401)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2750057979919 48) 12060306091520) 48) 146883606504960)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70478048925278 48) 269662067433829) 48) 176300243817218) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26402331266352 48) 111189390080977) 48) 6926767327000)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142997766560008 48) 20917598291349) 96) (Nat.add (Nat.shiftLeft 221278416880664 48) 116870906798597)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163832490426445 48) 98028652745732) 48) 36919555941536)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70476656100934 48) 2892945717348) 96) (Nat.add (Nat.shiftLeft 112087733509 48) 170169851621665)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 109179278250962 48) 6804096781361) 48) 35609779132635))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 234222668514700 48) 194958819346456) 96) (Nat.add (Nat.shiftLeft 203199568999553 48) 152286393421640)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26954428378210 48) 734646067648) 48) 83667843028521)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 40688544452962 48) 119083748758102) 48) 33829335707912) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 107942143097615 48) 6712019461016) 48) 233506201502681)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149545026666885 48) 194966966783000) 96) (Nat.add (Nat.shiftLeft 91336875966721 48) 144247019867988)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26632287291905 48) 6052433125455) 48) 79543261267462)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 268854226931808 48) 48688150924309) 96) (Nat.add (Nat.shiftLeft 280329319333152 48) 105305087665300)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6566807960996 48) 195917183473616) 48) 232572281168252))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154654776431632 48) 17623369121921) 96) (Nat.add (Nat.shiftLeft 135502516629332 48) 166764219853461)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 71995012171881 48) 70470251513316) 48) 216884980830570)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 55324989756422 48) 192367049686316) 48) 116751255362513) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 24819625467953 48) 63117435034019) 48) 20162233532836))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 194666843357721 48) 258452985791441) 96) (Nat.add (Nat.shiftLeft 167885714852921 48) 27466552195172)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 265592607892166 48) 60567789061656) 48) 107775838207328)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 144358553211078 48) 9019188055262) 96) (Nat.add (Nat.shiftLeft 78766296000716 48) 217626849671564)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 138741454046072 48) 216697776960887) 48) 142027557716759))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132009127707121 48) 551034716175) 96) (Nat.add (Nat.shiftLeft 12025946351104 48) 142342684171145)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 96857591448898 48) 55325449871453) 48) 80539609666309)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 228711327811904 48) 101358079767315) 48) 146916941848496) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 246663885230665 48) 155328572495938) 48) 26939102535178)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 150379787059985 48) 112859666999624) 96) (Nat.add (Nat.shiftLeft 25058181737059 48) 76350715092015)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 75139430712752 48) 215647610003528) 48) 253115659553889)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 420923444344 48) 46192710298191) 48) 6297302948376) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 176316230932195 48) 232571253571949) 48) 53740135072022))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 222433230492353 48) 98512193241921) 96) (Nat.add (Nat.shiftLeft 24983009035825 48) 71794686175712)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8893452457382 48) 269661295681626) 48) 73925348396805)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 175937990102256 48) 98471924611279) 48) 23725479126273) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 382790817339 48) 19815079331170) 48) 67140414355478))))))))) 41280) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 27234431402117 48) 114114065723204) 96) (Nat.add (Nat.shiftLeft 95017890059972 48) 159870242806124)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 67165823566982 48) 56424647149656) 48) 179431218924576)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 253099212439584 48) 35459926719636) 96) (Nat.add (Nat.shiftLeft 6042821943088 48) 246661200118801)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149550596744542 48) 142078988272149) 48) 246348678300305))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 102256600358938 48) 23783599859811) 96) (Nat.add (Nat.shiftLeft 76260520777455 48) 74859989046634)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163695609317718 48) 112485555867781) 48) 110372091825316)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 92097411811525 48) 5918517450752) 48) 215775400036960) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2218561683799 48) 40820803843093) 48) 96774292267840)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 275428740595728 48) 23371215791617) 96) (Nat.add (Nat.shiftLeft 1244013810985 48) 66061857522660)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1122373816404 48) 189425591568645) 48) 77392105734257)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 92437629701075 48) 216882766499760) 96) (Nat.add (Nat.shiftLeft 246650462702593 48) 149624752234830)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 155066900362772 48) 238340685169120) 48) 280927169765384))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 22828071333109 48) 71791403949298) 96) (Nat.add (Nat.shiftLeft 89434717685208 48) 269317882850396)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263080020005141 48) 216350143361292) 48) 101207554587219)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 234937209154085 48) 48773267134130) 48) 88534989140328) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 181266278856214 48) 2522310808257) 48) 96313992913743))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93805621893684 48) 54241359844547) 96) (Nat.add (Nat.shiftLeft 60563884000378 48) 55599711427667)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73828540663136 48) 277288546238781) 48) 91123285805072)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216801425312384 48) 242166363524984) 96) (Nat.add (Nat.shiftLeft 4963472306345 48) 155310884884)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 153734145438849 48) 63880664606292) 48) 22581092884773))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142144509659945 48) 92442633372954) 96) (Nat.add (Nat.shiftLeft 2479337816401 48) 207553712676)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132575995503808 48) 89126016910094) 48) 5500020761496)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 140913096788928 48) 2220886395199) 48) 207877758007379) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 187275955180693 48) 48538000632130) 48) 160366818792083)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 106779946271721 48) 48996610515596) 96) (Nat.add (Nat.shiftLeft 107756410165818 48) 3410447353410)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154143176327320 48) 89198502885385) 48) 22739243313945)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88273494742057 48) 160550310152445) 96) (Nat.add (Nat.shiftLeft 14088553900114 48) 186457493496961)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 36941018973756 48) 158092595819010) 48) 146416259321731))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 52862458270886 48) 216059029286991) 96) (Nat.add (Nat.shiftLeft 109060289989652 48) 218341124973810)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 78379668988881 48) 5466478427556) 48) 195887655553560)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216616373617983 48) 221278056170515) 48) 267241804567781) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 54035609176392 48) 21244259124371) 48) 229974643722473)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 59999792153660 48) 161391954156072) 96) (Nat.add (Nat.shiftLeft 147474387355267 48) 171736693804112)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 87549252194313 48) 5293073832984) 48) 211411278238660)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163916393300275 48) 168166338998289) 96) (Nat.add (Nat.shiftLeft 203998144234633 48) 60632595285576)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 21509515177988 48) 10138283953696) 48) 44052541015260))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 268835804737613 48) 105811144381444) 96) (Nat.add (Nat.shiftLeft 256138448321828 48) 85827473603342)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 40186198701604 48) 275209847050801) 48) 158625362600245)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26947298202634 48) 8804763759749) 48) 52936819140940) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 160195015896211 48) 10005950514796) 48) 66052973921468)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 216093112201292 48) 105761718604292) 96) (Nat.add (Nat.shiftLeft 117389126483216 48) 83340490367563)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5189965225996 48) 88132729443042) 48) 90316226150680)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 181145666855955 48) 40218690647105) 96) (Nat.add (Nat.shiftLeft 54085991278926 48) 20900695293588)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 159629525010825 48) 73193260803168) 48) 162457777920070))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 150843840154628 48) 88591236438146) 96) (Nat.add (Nat.shiftLeft 69283233790149 48) 4329384240768)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 61820149500408 48) 2356476657962) 48) 53747888037897)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 264728977749121 48) 46441754684472) 48) 151636102248497) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 71642824854319 48) 75946896991404) 48) 215749783248970))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 221289913142724 48) 180950411906319) 96) (Nat.add (Nat.shiftLeft 71482207109325 48) 250715271898252)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 94727165988960 48) 18502987804929) 48) 141683454913298)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 140757950529776 48) 180870269329416) 96) (Nat.add (Nat.shiftLeft 90613376900707 48) 212371924666828)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 92438216709272 48) 111330486460997) 48) 217961307573252))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 158342578352416 48) 79492266726162) 96) (Nat.add (Nat.shiftLeft 4968266670081 48) 53085799977464)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14306234238244 48) 221277942924306) 48) 64931660338405)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 37542917884226 48) 19938568078995) 48) 106792831174601) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 48970424713838 48) 571661688901) 48) 119005253733396)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 110795142279408 48) 78341009949650) 96) (Nat.add (Nat.shiftLeft 4856609838768 48) 264185305108883)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15411996444828 48) 154275875391569) 48) 135317312947141)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 24950006459452 48) 89454790596291) 48) 150197360540000) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 15454768939626 48) 571730378823) 48) 122338146979348))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 121585777976617 48) 77555454542418) 96) (Nat.add (Nat.shiftLeft 4872978111268 48) 272981833879938)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 86880151626006 48) 40425394614289) 48) 64094399771496)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 171576733040654 48) 15736814856192) 48) 146316670944352) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70442162127600 48) 2770564362308) 48) 176199172099330))))))) 10320) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 261694522857762 48) 75480561691017) 96) (Nat.add (Nat.shiftLeft 22292566446488 48) 264176026014018)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93477020141843 48) 181351855239249) 48) 35278933198025)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 18146241290292 48) 8418255563265) 96) (Nat.add (Nat.shiftLeft 5553614111299 48) 70439893013552)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 58003735511618 48) 38706528391972) 48) 46193464475808))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 74007723428622 48) 39791039155224) 96) (Nat.add (Nat.shiftLeft 142989176603408 48) 2285627556106)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141838115681360 48) 162525926966145) 48) 9503424775712)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 144073688137728 48) 146302847435759) 48) 75389343761468) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 161391903824395 48) 253025376586403) 48) 158542827097188)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 13069926328339 48) 162959730215809) 96) (Nat.add (Nat.shiftLeft 53067009626328 48) 17885015836939)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 937416471952 48) 131997299901089) 48) 10448116244520)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 137567149057 48) 237503106269632) 96) (Nat.add (Nat.shiftLeft 18722433664024 48) 111329941205057)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 73976788815619 48) 156133889418576) 48) 71344982073746))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4436508607165 48) 88238748880921) 96) (Nat.add (Nat.shiftLeft 163844519657729 48) 14230300808208)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1726643843840 48) 278231206748200) 48) 17183258437681)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141813792915043 48) 44323736650746) 48) 268559979700287) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 115637964344723 48) 264108561403124) 48) 69145501610181))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4277844113536 48) 167392057854360) 96) (Nat.add (Nat.shiftLeft 2289639429443 48) 80540607663892)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 127349087073361 48) 73929596103759) 48) 162843968467651)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 146516991561833 48) 73753351275762) 96) (Nat.add (Nat.shiftLeft 161375806111053 48) 42117845062356)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 198344092129568 48) 86750874782096) 48) 146013384944920))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 268598232519257 48) 156012445395220) 96) (Nat.add (Nat.shiftLeft 167968812444433 48) 256781134750289)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17697484154400 48) 229011212209204) 48) 203429197529283)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 69887452898270 48) 56526073802281) 48) 3391036114196) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 19812499783980 48) 71606819893263) 48) 215512926715648)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189381753835144 48) 4275841327331) 96) (Nat.add (Nat.shiftLeft 224026167561 48) 140746142708864)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 247945781682260 48) 15427841546021) 48) 146097630623744)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83628651447248 48) 5226430804028) 96) (Nat.add (Nat.shiftLeft 246342397989635 48) 223359924026640)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 65335991036491 48) 39171756451864) 48) 180481607880224))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 232698848485595 48) 14122750252047) 96) (Nat.add (Nat.shiftLeft 26402294858944 48) 264437381972032)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14946554592260 48) 212132746640358) 48) 66035001525092)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4402047939126 48) 223564794387) 48) 201369557253392) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 65198552080971 48) 39163166517016) 48) 180480534138344)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 232561644415194 48) 154860236510222) 96) (Nat.add (Nat.shiftLeft 62427411395200 48) 243546929463312)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 86499920161524 48) 146136888261193) 48) 79226481673110)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 161632042893626 48) 20135050203395) 96) (Nat.add (Nat.shiftLeft 174562518443185 48) 63386353035663)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 74321776141592 48) 162972636827192) 48) 232561979957399))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154284719093261 48) 79173484938176) 96) (Nat.add (Nat.shiftLeft 247050549079884 48) 15550264870644)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 247257996736524 48) 81423907038056) 48) 162834543859255)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 186006672347203 48) 136766000371842) 48) 61036812949708) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 108105153175040 48) 268518674205000) 48) 2213824219353)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154757173882957 48) 198547805631552) 96) (Nat.add (Nat.shiftLeft 240453227546958 48) 14990786651283)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 106483592214022 48) 59963125072734) 48) 1239425228829)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70525633168899 48) 92365500336448) 96) (Nat.add (Nat.shiftLeft 58889446710030 48) 3670364664216)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 143164734049608 48) 219081016952020) 48) 1340919005837))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 61630688658080 48) 1651049283609) 96) (Nat.add (Nat.shiftLeft 140840626506752 48) 229226701733074)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 89400089510872 48) 269315735366716) 48) 227895512650035)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 211952222613774 48) 65061109301843) 48) 215231887371812) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 242146651983553 48) 162674778618092) 48) 27548906307470))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 168834688901816 48) 166131585566240) 96) (Nat.add (Nat.shiftLeft 86590094552116 48) 194527877675715)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 69332059931558 48) 55735397154360) 48) 214533854512962)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 101366874967121 48) 62261176422419) 96) (Nat.add (Nat.shiftLeft 162109324321409 48) 13431440805312)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17469477714135 48) 928633596685) 48) 123190455697552))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 231447737929544 48) 12716693734965) 96) (Nat.add (Nat.shiftLeft 75540105014531 48) 66009622250308)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5792040300580 48) 35459467055107) 48) 66815746132320)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 57051125180432 48) 3171376205837) 48) 52816825027800) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3312277848265 48) 67139753752707) 48) 125666765202660)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 198569896937026 48) 11585900940386) 96) (Nat.add (Nat.shiftLeft 176568665711715 48) 85798562071056)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 56489533024285 48) 214568190084675) 48) 50581035912496)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 55676869771472 48) 2336541952513) 48) 36500013059219) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 229811096356918 48) 40343397879371) 48) 63301423621152))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 197469579904566 48) 11139173996642) 96) (Nat.add (Nat.shiftLeft 110567712367587 48) 72603080163832)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 55664765081649 48) 246617197826819) 48) 35409869606128)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35872842739730 48) 2456788444813) 48) 212655147616) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 222110073225413 48) 141768848847948) 48) 84198590444608)))))))) 20640) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 215714230020396 48) 82951179258468) 96) (Nat.add (Nat.shiftLeft 176708259425446 48) 68215515218564)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 108441844095267 48) 179555552252034) 48) 31006987750568)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 32449116113107 48) 3350955326721) 96) (Nat.add (Nat.shiftLeft 52985405639704 48) 218812310143169)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 481695055884 48) 889098482112) 48) 136893495763004))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 8074640423621 48) 71187759638243) 96) (Nat.add (Nat.shiftLeft 57225620750832 48) 3576592122159)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 326614650914 48) 261697738342560) 48) 41945322312073)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35288299080972 48) 158336118685904) 48) 6609719853243) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 206919908360 48) 228767186756864) 48) 203672585383748)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 12691863418516 48) 18383077912041) 96) (Nat.add (Nat.shiftLeft 48423500792540 48) 107754833118253)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 179484591965442 48) 81378099435824) 48) 687463943316)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3096484819888 48) 246482959665962) 96) (Nat.add (Nat.shiftLeft 82604374229170 48) 14534914029067)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 18461963203040 48) 154482544209748) 48) 12076676421635))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 75506550582176 48) 66017201095344) 96) (Nat.add (Nat.shiftLeft 268558585594381 48) 3385687478786)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189956818356544 48) 47894326074131) 48) 161296499911601)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35370871950027 48) 16779074322598) 48) 168037016018953) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 229580005192472 48) 56677732868137) 48) 8864980442163))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5122977442351 48) 74811939099294) 96) (Nat.add (Nat.shiftLeft 163692606195753 48) 186049567493506)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 121163454188694 48) 14444311105543) 48) 72490477200549)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88137716468088 48) 217703403110522) 96) (Nat.add (Nat.shiftLeft 141223487162378 48) 61611615884416)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 174431241019428 48) 81236387330195) 48) 211799879198729))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 79206886081132 48) 161630880862247) 96) (Nat.add (Nat.shiftLeft 189356683971330 48) 110162767291680)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 43058054408780 48) 20257557224228) 48) 264048837937553)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 160538971849891 48) 80539911406602) 48) 38543078757060) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 176579949356617 48) 81198806368868) 48) 35869838026598)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 66012868084336 48) 108922981099558) 96) (Nat.add (Nat.shiftLeft 147493521819650 48) 112370849975376)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35322516152326 48) 142738969362304) 48) 74889198176633)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 151740456517634 48) 279805317129) 96) (Nat.add (Nat.shiftLeft 118545431708544 48) 164534562407968)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 80577135006260 48) 35820242740451) 48) 46192788832744))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2063605982238 48) 140814925169730) 96) (Nat.add (Nat.shiftLeft 81587207897328 48) 40073387643859)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 143223282503728 48) 246436788766970) 48) 82472136347791)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 27299410223111 48) 229592882754512) 48) 155635757662996) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 9689668661760 48) 141334508741312) 48) 70406204752426)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6047381090338 48) 109076206621698) 96) (Nat.add (Nat.shiftLeft 38432517140792 48) 37436042781069)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 72698270091032 48) 140871223019624) 48) 224716047597702)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 704932685832 48) 53665919476992) 96) (Nat.add (Nat.shiftLeft 145397798464568 48) 79346626857620)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35743335980803 48) 45114752327882) 48) 54153111958560))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35261684697345 48) 279489635942497) 96) (Nat.add (Nat.shiftLeft 34850707336145 48) 2167943495076)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 194747881621457 48) 158887791779964) 48) 27118430199936)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 106399257199264 48) 134142165434393) 48) 8418207328256) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 246812445253158 48) 39614644092942) 48) 1943326507037)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 227891089182209 48) 238124805757146) 96) (Nat.add (Nat.shiftLeft 3599719932103 48) 142748364600460)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 89185001015104 48) 18149693153395) 48) 722034758151)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 35203163095172 48) 225714577265232) 96) (Nat.add (Nat.shiftLeft 14344448588020 48) 194395539518159)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 75095809966886 48) 215713804509489) 48) 186156975804611))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 22623484617905 48) 53353414134162) 96) (Nat.add (Nat.shiftLeft 214440808071320 48) 277282119158737)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 152569760585775 48) 26943110205259) 48) 106461817746612)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 193570555200323 48) 12510443000883) 48) 264638922501059) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 60518652805796 48) 55734264703017) 48) 3431838304130))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 101368485579881 48) 40133504581651) 96) (Nat.add (Nat.shiftLeft 160700575027713 48) 13344467716256)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17326502277253 48) 141665757047560) 48) 45130449392)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 133042922184731 48) 7799769774836) 96) (Nat.add (Nat.shiftLeft 141221901179503 48) 74796369904038)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 214956195001624 48) 186096741403969) 48) 141367780809013))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 24903311272333 48) 71761957768077) 96) (Nat.add (Nat.shiftLeft 57294918861936 48) 227878552932398)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154275384675590 48) 272757544977424) 48) 40685488811844)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 7534668775058 48) 211572653036582) 48) 35196733030828) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3643972595739 48) 48705041535745) 48) 203361339909332)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26152794505613 48) 71744777907084) 96) (Nat.add (Nat.shiftLeft 233145371985576 48) 14644213514345)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 208048627663109 48) 258445385700368) 48) 87568747243073)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3098953159220 48) 18043164432928) 48) 15418459750716) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 214955272220697 48) 263079740035345) 48) 161371322691809))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 25465985526349 48) 212457314602009) 96) (Nat.add (Nat.shiftLeft 14370528494625 48) 155859940454455)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26955399700546 48) 115246060680176) 48) 25893754176299)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1102862887985 48) 193535728163232) 48) 69296613409174) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1032469946393 48) 55319283356545) 48) 154980680118584))))))) 10320) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26990514360720 48) 71908008678424) 96) (Nat.add (Nat.shiftLeft 180403761579032 48) 228979842994246)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154782214067201 48) 123215120958416) 48) 35187661990972)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 6579135019252 48) 70702424263337) 96) (Nat.add (Nat.shiftLeft 48678820729206 48) 268557328911383)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 224571054296641 48) 130582111134988) 48) 24503711486539))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 18865177511448 48) 277156491363425) 96) (Nat.add (Nat.shiftLeft 154760395272246 48) 167701467504706)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 71265595306992 48) 39637649711923) 48) 1343431392817)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263928096233219 48) 79187277381984) 48) 5224236924950) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 263118382158081 48) 117393810141408) 48) 23404367682125)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 71900214612760 48) 184783506310536) 96) (Nat.add (Nat.shiftLeft 227878720720939 48) 154275302883589)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 132006902891344 48) 94613567529020) 48) 5744736947811)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 75139534296495 48) 75064537219412) 96) (Nat.add (Nat.shiftLeft 215643138875669 48) 10230700331153)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83996143982856 48) 15819254081740) 48) 71477694049036))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 87980261049632 48) 13470527557712) 96) (Nat.add (Nat.shiftLeft 194545177283588 48) 268078994080640)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 46886833844036 48) 5338879273106) 48) 215846753735599)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 74788585390400 48) 215436896560147) 48) 189357673828545) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 62205895451825 48) 20092985563535) 48) 212362031285656))))) 2592) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 224369195025249 48) 149811250725923) 96) (Nat.add (Nat.shiftLeft 14349615972098 48) 53660255793968)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 24243681346335 48) 690529317157) 48) 325297115855)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 74786840379654 48) 162797684305935) 96) (Nat.add (Nat.shiftLeft 77245063990593 48) 40003329920196)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 14719188527120 48) 71614348675017) 48) 70445236618347))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 17871774384197 48) 181076111016195) 96) (Nat.add (Nat.shiftLeft 89644575372512 48) 74821955281706)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2336734907393 48) 22274929332367) 48) 75059302727942)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 215642811719694 48) 112377887033921) 48) 420910238800) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3849180149772 48) 70531966843825) 48) 35251484115891)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 19795181551676 48) 194751247631363) 96) (Nat.add (Nat.shiftLeft 196872724558144 48) 63774913347660)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3917279721765 48) 267312435052) 48) 61863942656240)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 163364359970831 48) 80547879735104) 96) (Nat.add (Nat.shiftLeft 257920306095320 48) 15569994856645)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 231971239936 48) 163883222827842) 48) 86933426716721))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1099715064835 48) 43232601344) 96) (Nat.add (Nat.shiftLeft 60735401864248 48) 3720701072996)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 250916706454886 48) 72582020694226) 48) 109264833652739)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 38607470511696 48) 224321313374472) 48) 13882240475146) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 141587910766464 48) 61622248538851) 48) 231999955814442)))))) 5136) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 194476298021954 48) 188914147705728) 96) (Nat.add (Nat.shiftLeft 46337077420108 48) 2783409381379)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70540553423695 48) 76153055412410) 48) 215711204047883)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83807743184432 48) 191951620777182) 96) (Nat.add (Nat.shiftLeft 11446830414224 48) 211855225137944)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189160663040536 48) 229593821999137) 48) 154876648829697))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 88831739310576 48) 5000802099267) 96) (Nat.add (Nat.shiftLeft 213202442946051 48) 132072405337152)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 47834393460900 48) 1306332773889) 48) 35223067464704)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 168177500011792 48) 10223330937614) 48) 397621077028) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 193534015636025 48) 155308372656142) 48) 155048464301314)))) 1296) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 36061627953472 48) 32988637208584) 96) (Nat.add (Nat.shiftLeft 1958823882804 48) 211224565384899)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 83569998495860 48) 268556195648519) 48) 10084612147200)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 118958784676052 48) 9012183696144) 96) (Nat.add (Nat.shiftLeft 70913190010660 48) 193546898375136)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 228975276515354 48) 1305777026561) 48) 158374777979364))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 26153129996100 48) 71962504223940) 96) (Nat.add (Nat.shiftLeft 35262098048422 48) 45085908009016)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 56419051947013 48) 73753198382864) 48) 89219356966160)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 5412602587731 48) 141057801064996) 48) 237509060133144) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 221277859168268 48) 313600921601) 48) 4196187161472))))) 2544) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 16650263045710 48) 1003151702115) 96) (Nat.add (Nat.shiftLeft 105611511989062 48) 35187740442672)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2886360643586 48) 55836672528) 48) 49636937776400)) 336) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2938697196107 48) 164875995416) 96) (Nat.add (Nat.shiftLeft 140746667458688 48) 219077795726343)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 142077549625856 48) 123203286074016) 48) 6597623501392))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 359988728418 48) 4415448154371) 96) (Nat.add (Nat.shiftLeft 72568720031756 48) 54580486420480)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 176205330384768 48) 6604123028757) 48) 27828234416912)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 212930585978928 48) 250797304071690) 48) 88792049610845) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 40342993126149 48) 124853646942896) 48) 84217884181315)))) 1248) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 74942074921011 48) 123431132336067) 96) (Nat.add (Nat.shiftLeft 47293911253180 48) 54220322263304)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 70657605898176 48) 145150300389580) 48) 5635718580231)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 211303820952960 48) 65971772024651) 48) 230183184646790) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53930271457063 48) 82524738077582) 48) 74925948864823))) 624) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 176309667434596 48) 55268056270374) 96) (Nat.add (Nat.shiftLeft 47417941047152 48) 57439492570743)) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3537354935525 48) 44198325062782) 48) 31074449098949)) 288) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 25769874402432 48) 277588034919112) 48) 14043939254602) 144) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 533611942669 48) 35200507838608) 48) 550292684863)))))))))) 18 6 13 11 2 6
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((8243137 * 1000000000000000 + 427757545290795) * 1000000000000000 + 165352557974781) * 1000000000000000 + 607899227547154) * 1000000000000000 + 671334072514393) * 1000000000000000 + 674675548417834) * 1000000000000000 + 479545186507711) * 1000000000000000 + 193176074767880) * 1000000000000000 + 678990903482539) * 1000000000000000 + 533221537253928) * 1000000000000000 + 513681471088806) * 1000000000000000 + 703594954590370) * 1000000000000000 + 798723834270887) * 1000000000000000 + 4910765439957) * 1000000000000000 + 768542332428246) * 1000000000000000 + 852266197410927) * 1000000000000000 + 703840923201506) * 1000000000000000 + 147570180966741) * 1000000000000000 + 641687173376030) * 1000000000000000 + 964066093671610) * 1000000000000000 + 813212183964944) * 1000000000000000 + 993198511495728) * 1000000000000000 + 456128678111212) * 1000000000000000 + 739824898598710) * 1000000000000000 + 897433902142666) * 1000000000000000 + 608565236021828) * 1000000000000000 + 879124146779600) * 1000000000000000 + 174425057650218) * 1000000000000000 + 456087654286251) * 1000000000000000 + 944132717966049) * 1000000000000000 + 822926018384918) * 1000000000000000 + 676555313740655) * 1000000000000000 + 625132135675672) * 1000000000000000 + 53954513912857) * 1000000000000000 + 688022115735635) * 1000000000000000 + 215758117060353) * 1000000000000000 + 4238023189017) * 1000000000000000 + 669398560306533) * 1000000000000000 + 544829511785916) * 1000000000000000 + 161052836165185) * 1000000000000000 + 36661992345689) * 1000000000000000 + 973351673726512) * 1000000000000000 + 422988402137386) * 1000000000000000 + 265462564021161) * 1000000000000000 + 716970510983422) * 1000000000000000 + 832217369532372) * 1000000000000000 + 33249380977866) * 1000000000000000 + 197609983699099) * 1000000000000000 + 598517610211117) * 1000000000000000 + 387710927875962) * 1000000000000000 + 592911543859305) * 1000000000000000 + 155005348137903) * 1000000000000000 + 378541022989915) * 1000000000000000 + 343485452840844) * 1000000000000000 + 777539213249652) * 1000000000000000 + 692101175865707) * 1000000000000000 + 927297735750722) * 1000000000000000 + 592479612619011) * 1000000000000000 + 20128429697905) * 1000000000000000 + 625971025816973) * 1000000000000000 + 360107638867268) * 1000000000000000 + 567220508022090) * 1000000000000000 + 280810352445440) * 1000000000000000 + 650899600358585) * 1000000000000000 + 886075482794321) * 1000000000000000 + 29337595954548) * 1000000000000000 + 811629403567358) * 1000000000000000 + 760651199512904) * 1000000000000000 + 737321407750094) * 1000000000000000 + 462410392458318) * 1000000000000000 + 249303461999103) * 1000000000000000 + 464432883940683) * 1000000000000000 + 756787236531094) * 1000000000000000 + 722117503678132) * 1000000000000000 + 883762582609013) * 1000000000000000 + 310524877928719) * 1000000000000000 + 339307686392965) * 1000000000000000 + 164994676254343) * 1000000000000000 + 986394622490111) * 1000000000000000 + 355513165415306) * 1000000000000000 + 251173311493513) * 1000000000000000 + 305729540659801) * 1000000000000000 + 599348369819326) * 1000000000000000 + 860022944588001) * 1000000000000000 + 251336777959879) * 1000000000000000 + 700899272273751) * 1000000000000000 + 432051773347595) * 1000000000000000 + 936578699614631) * 1000000000000000 + 725022785894422) * 1000000000000000 + 262552109242874) * 1000000000000000 + 55059898702473) * 1000000000000000 + 94503209756952) * 1000000000000000 + 912443411343573) * 1000000000000000 + 114921972371540) * 1000000000000000 + 632863430738073) * 1000000000000000 + 479567578244422) * 1000000000000000 + 348334974786966) * 1000000000000000 + 330701449494427) * 1000000000000000 + 499882246129304) * 1000000000000000 + 908965634058410) * 1000000000000000 + 619408604428537) * 1000000000000000 + 301096874962510) * 1000000000000000 + 765534561430807) * 1000000000000000 + 322272534795744) * 1000000000000000 + 847320450204461) * 1000000000000000 + 728833426288820) * 1000000000000000 + 6611542463199) * 1000000000000000 + 555174255430094) * 1000000000000000 + 142250790629348) * 1000000000000000 + 318962787303019) * 1000000000000000 + 718212353206444) * 1000000000000000 + 810381037810814) * 1000000000000000 + 498146992832163) * 1000000000000000 + 722641457739722) * 1000000000000000 + 264203062116451) * 1000000000000000 + 223299261364519) * 1000000000000000 + 85065424032546) * 1000000000000000 + 69958885078962) * 1000000000000000 + 58132896623779) * 1000000000000000 + 163569603806837) * 1000000000000000 + 533032279120770) * 1000000000000000 + 196398554647917) * 1000000000000000 + 875686971227559) * 1000000000000000 + 495109746875727) * 1000000000000000 + 398712697716417) * 1000000000000000 + 192053300252271) * 1000000000000000 + 599478538155523) * 1000000000000000 + 613045811518158) * 1000000000000000 + 566887242809870) * 1000000000000000 + 581225497613730) * 1000000000000000 + 131422533411488) * 1000000000000000 + 706571765600771) * 1000000000000000 + 729861829074057) * 1000000000000000 + 391731497215501) * 1000000000000000 + 915725036972067) * 1000000000000000 + 158104936489006) * 1000000000000000 + 826005605170059) * 1000000000000000 + 11328928686456) * 1000000000000000 + 182353711518196) * 1000000000000000 + 399837719865802) * 1000000000000000 + 127438254871713) * 1000000000000000 + 498426247285837) * 1000000000000000 + 488187165717902) * 1000000000000000 + 538443366466384) * 1000000000000000 + 775951000783923) * 1000000000000000 + 632923246030654) * 1000000000000000 + 117065733521077) * 1000000000000000 + 887120487848917) * 1000000000000000 + 282398791000692) * 1000000000000000 + 32947612044180) * 1000000000000000 + 360264578594900) * 1000000000000000 + 120775645702095) * 1000000000000000 + 309966223428512) * 1000000000000000 + 585693173211229) * 1000000000000000 + 350643057777479) * 1000000000000000 + 518377631702047) * 1000000000000000 + 780486974933169) * 1000000000000000 + 658544068645617) * 1000000000000000 + 607215195507666) * 1000000000000000 + 182980654030116) * 1000000000000000 + 877996059614408) * 1000000000000000 + 321334118312993) * 1000000000000000 + 368032141007056) * 1000000000000000 + 881272593529980) * 1000000000000000 + 963665820941887) * 1000000000000000 + 52950690983567) * 1000000000000000 + 483517358463110) * 1000000000000000 + 699605621092833) * 1000000000000000 + 938684695636154) * 1000000000000000 + 327481737961585) * 1000000000000000 + 144086935776460) * 1000000000000000 + 902879756513156) * 1000000000000000 + 103267158289410) * 1000000000000000 + 586097101080732) * 1000000000000000 + 885757881124897) * 1000000000000000 + 72246881774220) * 1000000000000000 + 771278904172052) * 1000000000000000 + 1157483418916) * 1000000000000000 + 401244190118733) * 1000000000000000 + 116495448587835) * 1000000000000000 + 808381675226531) * 1000000000000000 + 277626201320929) * 1000000000000000 + 947081338581149) * 1000000000000000 + 675577414096510) * 1000000000000000 + 719863003297936) * 1000000000000000 + 911175119690228) * 1000000000000000 + 428336352550210) * 1000000000000000 + 239372118368440) * 1000000000000000 + 93829383762882) * 1000000000000000 + 469998856679615) * 1000000000000000 + 710912700877823) * 1000000000000000 + 762878951763308) * 1000000000000000 + 751568362509455) * 1000000000000000 + 51136710961779) * 1000000000000000 + 320713178631777) * 1000000000000000 + 146340339092332) * 1000000000000000 + 961604055525035) * 1000000000000000 + 380433053241757) * 1000000000000000 + 657433329618220) * 1000000000000000 + 285340076407769) * 1000000000000000 + 462777211412870) * 1000000000000000 + 972969192130844) * 1000000000000000 + 586218374228681) * 1000000000000000 + 558970462777558) * 1000000000000000 + 285673004713963) * 1000000000000000 + 234134784781209) * 1000000000000000 + 800956629817070) * 1000000000000000 + 382941200271069) * 1000000000000000 + 837037288095289) * 1000000000000000 + 915544705657549) * 1000000000000000 + 116354477422679) * 1000000000000000 + 298971409958544) * 1000000000000000 + 69809907638686) * 1000000000000000 + 453592573197390) * 1000000000000000 + 538530863564904) * 1000000000000000 + 729693149524732) * 1000000000000000 + 966025752574357) * 1000000000000000 + 376992674133471) * 1000000000000000 + 131163942392823) * 1000000000000000 + 468204027045862) * 1000000000000000 + 504555647919645) * 1000000000000000 + 573365245578018) * 1000000000000000 + 664708459468796) * 1000000000000000 + 379097549845175) * 1000000000000000 + 229050324008870) * 1000000000000000 + 931974350917387) * 1000000000000000 + 160112483622385) * 1000000000000000 + 580741160996053) * 1000000000000000 + 627057815439322) * 1000000000000000 + 907584490064231) * 1000000000000000 + 900740069408556) * 1000000000000000 + 436356200865015) * 1000000000000000 + 28331182980277) * 1000000000000000 + 40420728495225) * 1000000000000000 + 556577618821930) * 1000000000000000 + 386214814165346) * 1000000000000000 + 316605013483237) * 1000000000000000 + 576087974307441) * 1000000000000000 + 552771463488594) * 1000000000000000 + 772310320570694) * 1000000000000000 + 408025547282730) * 1000000000000000 + 218559722879436) * 1000000000000000 + 285444474369319) * 1000000000000000 + 221170793411836) * 1000000000000000 + 528493539996959) * 1000000000000000 + 528077204735595) * 1000000000000000 + 591589807986212) * 1000000000000000 + 61500420539193) * 1000000000000000 + 414253198050393) * 1000000000000000 + 365855884237552) * 1000000000000000 + 992764667443887) * 1000000000000000 + 507219203973187) * 1000000000000000 + 413013710861705) * 1000000000000000 + 282524731938521) * 1000000000000000 + 670833124819806) * 1000000000000000 + 485913859892620) * 1000000000000000 + 799020751719265) * 1000000000000000 + 266563026379639) * 1000000000000000 + 605002221963928) * 1000000000000000 + 719637154247766) * 1000000000000000 + 7305216894021) * 1000000000000000 + 904275145640235) * 1000000000000000 + 71236593089547) * 1000000000000000 + 464483723355818) * 1000000000000000 + 823024363065764) * 1000000000000000 + 481206043667868) * 1000000000000000 + 145250033836108) * 1000000000000000 + 224648424819313) * 1000000000000000 + 847253690036184) * 1000000000000000 + 973053053638106) * 1000000000000000 + 597418164126988) * 1000000000000000 + 32344512747078) * 1000000000000000 + 507673688469205) * 1000000000000000 + 664949302419704) * 1000000000000000 + 38171151471140) * 1000000000000000 + 547087075538126) * 1000000000000000 + 46069124214899) * 1000000000000000 + 18612685397713) * 1000000000000000 + 346659228860064) * 1000000000000000 + 309395503300834) * 1000000000000000 + 790504329150102) * 1000000000000000 + 787763898824019) * 1000000000000000 + 745486066009080) * 1000000000000000 + 658473668641521) * 1000000000000000 + 271397220990705) * 1000000000000000 + 359004028515974) * 1000000000000000 + 977280287826578) * 1000000000000000 + 998547310900792) * 1000000000000000 + 608890748030097) * 1000000000000000 + 891062941913989) * 1000000000000000 + 26576323358609) * 1000000000000000 + 530313500761676) * 1000000000000000 + 306932951073213) * 1000000000000000 + 592557153792095) * 1000000000000000 + 898718279260302) * 1000000000000000 + 633070688898203) * 1000000000000000 + 19950301916616) * 1000000000000000 + 478877804731333) * 1000000000000000 + 107590177286629) * 1000000000000000 + 510544385555426) * 1000000000000000 + 124862922472175) * 1000000000000000 + 477635242259879) * 1000000000000000 + 827980008073537) * 1000000000000000 + 801782697145879) * 1000000000000000 + 348251240077406) * 1000000000000000 + 455167241927367) * 1000000000000000 + 557710893509046) * 1000000000000000 + 477286989640479) * 1000000000000000 + 345523608042779) * 1000000000000000 + 411716726936059) * 1000000000000000 + 869684211640492) * 1000000000000000 + 75328546278237) * 1000000000000000 + 712083717141035) * 1000000000000000 + 824098019753022) * 1000000000000000 + 985251441172788) * 1000000000000000 + 955751361897067) * 1000000000000000 + 884354746541342) * 1000000000000000 + 835770085768171) * 1000000000000000 + 300239260522200) * 1000000000000000 + 130128920680843) * 1000000000000000 + 540656335353802) * 1000000000000000 + 592864810212554) * 1000000000000000 + 41080448342510) * 1000000000000000 + 722119186994987) * 1000000000000000 + 246339279142231) * 1000000000000000 + 931035523177980) * 1000000000000000 + 520153508948979) * 1000000000000000 + 557582419734946) * 1000000000000000 + 126759159298904) * 1000000000000000 + 481699648167950) * 1000000000000000 + 590391402206226) * 1000000000000000 + 5947709516363) * 1000000000000000 + 428694788622172) * 1000000000000000 + 562236218612216) * 1000000000000000 + 354922125586376) * 1000000000000000 + 81975803466140) * 1000000000000000 + 471195538177889) * 1000000000000000 + 533237021039470) * 1000000000000000 + 100791038139579) * 1000000000000000 + 45914427806243) * 1000000000000000 + 396631187539111) * 1000000000000000 + 53218895625219) * 1000000000000000 + 188127175334747) * 1000000000000000 + 923611551637082) * 1000000000000000 + 736790721525444) * 1000000000000000 + 192798586605873) * 1000000000000000 + 468366102256619) * 1000000000000000 + 5953794775437) * 1000000000000000 + 449813031575529) * 1000000000000000 + 749012516414813) * 1000000000000000 + 295722949161021) * 1000000000000000 + 65471952919532) * 1000000000000000 + 276536966153754) * 1000000000000000 + 324855174878340) * 1000000000000000 + 998019233990483) * 1000000000000000 + 18737932230554) * 1000000000000000 + 656895167094358) * 1000000000000000 + 258484590369489) * 1000000000000000 + 118103304318707) * 1000000000000000 + 836943134535543) * 1000000000000000 + 361523105186740) * 1000000000000000 + 644697346221939) * 1000000000000000 + 759225372751395) * 1000000000000000 + 934089681421788) * 1000000000000000 + 558926635976272) * 1000000000000000 + 92853742859951) * 1000000000000000 + 750941619606244) * 1000000000000000 + 211841238060699) * 1000000000000000 + 405075465412134) * 1000000000000000 + 689260074411711) * 1000000000000000 + 498520671792211) * 1000000000000000 + 865656528252018) * 1000000000000000 + 265756747559880) * 1000000000000000 + 558113815038983) * 1000000000000000 + 445175987760808) * 1000000000000000 + 92201580321459) * 1000000000000000 + 627097689264505) * 1000000000000000 + 639543347469987) * 1000000000000000 + 132217316850907) * 1000000000000000 + 507345349062994) * 1000000000000000 + 204115636733595) * 1000000000000000 + 12220906943128) * 1000000000000000 + 429105873004023) * 1000000000000000 + 741910985901773) * 1000000000000000 + 316114321139734) * 1000000000000000 + 132788539373300) * 1000000000000000 + 8868292408140) * 1000000000000000 + 608342023662547) * 1000000000000000 + 895101278976422) * 1000000000000000 + 750220585544747) * 1000000000000000 + 709071262863248) * 1000000000000000 + 691054089948608) * 1000000000000000 + 845718802047775) * 1000000000000000 + 416176267352226) * 1000000000000000 + 92666203254626) * 1000000000000000 + 14786314669004) * 1000000000000000 + 492705007634473) * 1000000000000000 + 126758131929549) * 1000000000000000 + 165055209731275) * 1000000000000000 + 239565566237703) * 1000000000000000 + 452456264287179) * 1000000000000000 + 749573575562557) * 1000000000000000 + 695846017198353) * 1000000000000000 + 499987812621117) * 1000000000000000 + 689190108979723) * 1000000000000000 + 876675132981058) * 1000000000000000 + 561288200740608) * 1000000000000000 + 308416799115947) * 1000000000000000 + 304861556778675) * 1000000000000000 + 585801753512158) * 1000000000000000 + 339009715299881) * 1000000000000000 + 545941860558077) * 1000000000000000 + 279530152188723) * 1000000000000000 + 895269216414495) * 1000000000000000 + 382067263028147) * 1000000000000000 + 693406981204737) * 1000000000000000 + 211180379771126) * 1000000000000000 + 885742776526885) * 1000000000000000 + 682844549861746) * 1000000000000000 + 974398964435397) * 1000000000000000 + 229067807993570) * 1000000000000000 + 879589457419733) * 1000000000000000 + 99335527712966) * 1000000000000000 + 741108997957313) * 1000000000000000 + 469570440887083) * 1000000000000000 + 83813130194580) * 1000000000000000 + 510524211750087) * 1000000000000000 + 807541112994863) * 1000000000000000 + 83822099554040) * 1000000000000000 + 228664293088546) * 1000000000000000 + 62548827603751) * 1000000000000000 + 876046963617248) * 1000000000000000 + 857749683504028) * 1000000000000000 + 119425753724770) * 1000000000000000 + 714797221321017) * 1000000000000000 + 20864033058365) * 1000000000000000 + 347916924068669) * 1000000000000000 + 612278939096025) * 1000000000000000 + 971179837183685) * 1000000000000000 + 983650010805275) * 1000000000000000 + 368921305860814) * 1000000000000000 + 929070093041118) * 1000000000000000 + 709311463236984) * 1000000000000000 + 807113402614474) * 1000000000000000 + 159489717863142) * 1000000000000000 + 500720466134136) * 1000000000000000 + 46599570199901) * 1000000000000000 + 716665369336054) * 1000000000000000 + 260349090853300) * 1000000000000000 + 360352373810370) * 1000000000000000 + 537519408532127) * 1000000000000000 + 80781447634731) * 1000000000000000 + 231630013250984) * 1000000000000000 + 558548913499306) * 1000000000000000 + 643568011260150) * 1000000000000000 + 987914171331060) * 1000000000000000 + 223640643402493) * 1000000000000000 + 707209011531695) * 1000000000000000 + 864545981581709) * 1000000000000000 + 389232461751409) * 1000000000000000 + 202954189944574) * 1000000000000000 + 644629678926559) * 1000000000000000 + 12101135317298) * 1000000000000000 + 884062513694377) * 1000000000000000 + 88441003543634) * 1000000000000000 + 772766902098014) * 1000000000000000 + 286129146874294) * 1000000000000000 + 174603991653623) * 1000000000000000 + 930091737628430) * 1000000000000000 + 842246282256750) * 1000000000000000 + 637274355786908) * 1000000000000000 + 291851457358290) * 1000000000000000 + 344681999274623) * 1000000000000000 + 23208283109289) * 1000000000000000 + 627550395393360) * 1000000000000000 + 790238184430081) * 1000000000000000 + 697725685958968) * 1000000000000000 + 81845759270856) * 1000000000000000 + 847028485287581) * 1000000000000000 + 668685306757231) * 1000000000000000 + 770331311268709) * 1000000000000000 + 155328511794078) * 1000000000000000 + 458278981771493) * 1000000000000000 + 809332978640516) * 1000000000000000 + 107074797979871) * 1000000000000000 + 111678905752635) * 1000000000000000 + 988376299486212) * 1000000000000000 + 14631304074278) * 1000000000000000 + 383362087721876) * 1000000000000000 + 610037010969888) * 1000000000000000 + 391818381958802) * 1000000000000000 + 937067314095589) * 1000000000000000 + 812866253125313) * 1000000000000000 + 708662214995871) * 1000000000000000 + 572982716886258) * 1000000000000000 + 823373591588552) * 1000000000000000 + 159139380357551) * 1000000000000000 + 792614405418390) * 1000000000000000 + 704627115922854) * 1000000000000000 + 95282318680096) * 1000000000000000 + 439972674947777) * 1000000000000000 + 10220883652938) * 1000000000000000 + 451986506315512) * 1000000000000000 + 848273894883885) * 1000000000000000 + 689938798409308) * 1000000000000000 + 934845236196622) * 1000000000000000 + 922028070376411) * 1000000000000000 + 767666922731265) * 1000000000000000 + 334584966341804) * 1000000000000000 + 790173410686650) * 1000000000000000 + 782397197656023) * 1000000000000000 + 318682078192214) * 1000000000000000 + 434362898117836) * 1000000000000000 + 164319266341196) * 1000000000000000 + 382767273737433) * 1000000000000000 + 528215604115275) * 1000000000000000 + 554052658962679) * 1000000000000000 + 324524981083071) * 1000000000000000 + 17973313821622) * 1000000000000000 + 117016629477473) * 1000000000000000 + 126161445479006) * 1000000000000000 + 762549126851516) * 1000000000000000 + 171793225871990) * 1000000000000000 + 476625494182250) * 1000000000000000 + 216742720190687) * 1000000000000000 + 95691412588105) * 1000000000000000 + 923861853949351) * 1000000000000000 + 577854363470703) * 1000000000000000 + 573864006453442) * 1000000000000000 + 803519700799802) * 1000000000000000 + 149565614389486) * 1000000000000000 + 305124486573055) * 1000000000000000 + 470676806033176) * 1000000000000000 + 664978733058556) * 1000000000000000 + 869983719333210) * 1000000000000000 + 529432857346403) * 1000000000000000 + 115519078234291) * 1000000000000000 + 288284967201572) * 1000000000000000 + 329325176192177) * 1000000000000000 + 767895617317688) * 1000000000000000 + 777039313994168) * 1000000000000000 + 712508460655068) * 1000000000000000 + 815865725637091) * 1000000000000000 + 632700129162289) * 1000000000000000 + 892515927663302) * 1000000000000000 + 687669182823539) * 1000000000000000 + 895437832307976) * 1000000000000000 + 417225424939365) * 1000000000000000 + 582876229526989) * 1000000000000000 + 267771369260416) * 1000000000000000 + 859310111014253) * 1000000000000000 + 123624798332126) * 1000000000000000 + 865051766586545) * 1000000000000000 + 659487303924768) * 1000000000000000 + 904521378181380) * 1000000000000000 + 113890906585379) * 1000000000000000 + 343689539957959) * 1000000000000000 + 264321301832335) * 1000000000000000 + 842860407713580) * 1000000000000000 + 355290792314838) * 1000000000000000 + 122924277551907) * 1000000000000000 + 517020373401293) * 1000000000000000 + 632808310411428) * 1000000000000000 + 215994412022864) * 1000000000000000 + 624597673102970) * 1000000000000000 + 188352550863615) * 1000000000000000 + 809898402460590) * 1000000000000000 + 920071789953061) * 1000000000000000 + 423774607544031) * 1000000000000000 + 110392962835616) * 1000000000000000 + 97160009297502) * 1000000000000000 + 325020293639156) * 1000000000000000 + 448915444106902) * 1000000000000000 + 196614925322850) * 1000000000000000 + 328939449570477) * 1000000000000000 + 158271870230464) * 1000000000000000 + 974340435572114) * 1000000000000000 + 445237349885349) * 1000000000000000 + 128409038470511) * 1000000000000000 + 96144370502453) * 1000000000000000 + 877202545268922) * 1000000000000000 + 561334674843451) * 1000000000000000 + 126457174748050) * 1000000000000000 + 82050186031826) * 1000000000000000 + 136473655327747) * 1000000000000000 + 304675892786389) * 1000000000000000 + 707606638742263) * 1000000000000000 + 21235331827927) * 1000000000000000 + 832265467977827) * 1000000000000000 + 871519469724559) * 1000000000000000 + 436846386468351) * 1000000000000000 + 99208370569747) * 1000000000000000 + 82533813516478) * 1000000000000000 + 72220056810294) * 1000000000000000 + 172682477833835) * 1000000000000000 + 705090749279333) * 1000000000000000 + 31800778193850) * 1000000000000000 + 934800742603977) * 1000000000000000 + 104976046780897) * 1000000000000000 + 904410054337750) * 1000000000000000 + 595905980505630) * 1000000000000000 + 663724054134581) * 1000000000000000 + 8643011445671) * 1000000000000000 + 878595630602738) * 1000000000000000 + 634801175099840) * 1000000000000000 + 300672064179) * 1000000000000000 + 43797573755022) * 1000000000000000 + 416040395220623) * 1000000000000000 + 267305860949941) * 1000000000000000 + 28005678794199) * 1000000000000000 + 279636389343480) * 1000000000000000 + 592006131855773) * 1000000000000000 + 751319994197722) * 1000000000000000 + 122290463964499) * 1000000000000000 + 15414757936677) * 1000000000000000 + 175157871367766) * 1000000000000000 + 486965600117906) * 1000000000000000 + 421730226127633) * 1000000000000000 + 1484199716999) * 1000000000000000 + 224052065893021) * 1000000000000000 + 361983150674772) * 1000000000000000 + 266130050129573) * 1000000000000000 + 364349154951422) * 1000000000000000 + 990068060441511) * 1000000000000000 + 762018666732830) * 1000000000000000 + 65298126989928) * 1000000000000000 + 470880690398811) * 1000000000000000 + 277464989340787) * 1000000000000000 + 912497661444116) * 1000000000000000 + 466726265440748) * 1000000000000000 + 172114363807744) i
def s4Tags := dagTraceTags s4Mask 105 (dagTagBases s4StockWords ((((((((((((4455508415 * 1000000000000000 + 646674987287968) * 1000000000000000 + 962053733826165) * 1000000000000000 + 688132953728154) * 1000000000000000 + 345483598184559) * 1000000000000000 + 743840637042078) * 1000000000000000 + 170987736336262) * 1000000000000000 + 434609257807514) * 1000000000000000 + 783896655882966) * 1000000000000000 + 845530693890327) * 1000000000000000 + 375684959247644) * 1000000000000000 + 274972461075033) * 1000000000000000 + 211623582990304) ((((((((((((4455236468 * 1000000000000000 + 584479422931656) * 1000000000000000 + 248914798253177) * 1000000000000000 + 671173012900504) * 1000000000000000 + 505306524234733) * 1000000000000000 + 930659519461738) * 1000000000000000 + 9014756886388) * 1000000000000000 + 417666029267818) * 1000000000000000 + 643936440466233) * 1000000000000000 + 234509813400793) * 1000000000000000 + 284079668067844) * 1000000000000000 + 669353685758199) * 1000000000000000 + 811919854847972) 105) 10 s4Data
def s4States := dagTrace s4Mask s4StockWords 10 s4Data
def s4Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s4Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s4Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s4Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 4, 5] 0 i.val)
def s4Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 5, 4] 0 i.val)
def s4Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [1, 0, 3, 2, 5, 4] 0 i.val)
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [6]), s4Move0Map, s4Move0Inverse), ((moveSchedule moveStages [0, 1]), s4Move1Map, s4Move1Inverse), ((moveSchedule moveStages [0, 1, 6]), s4Move2Map, s4Move2Inverse)]
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 64 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 1309 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 10 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 1309 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 64 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1309 s4States s4Moves s4Links 0) s4StockWords 10 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block16 : treeBlock 16 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block32 : treeBlock 32 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block48 : treeBlock 48 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block64 : treeBlock 64 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block80 : treeBlock 80 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block96 : treeBlock 96 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block112 : treeBlock 112 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block128 : treeBlock 128 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block144 : treeBlock 144 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block160 : treeBlock 160 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block176 : treeBlock 176 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block192 : treeBlock 192 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block208 : treeBlock 208 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block224 : treeBlock 224 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block240 : treeBlock 240 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block256 : treeBlock 256 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block272 : treeBlock 272 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block288 : treeBlock 288 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block304 : treeBlock 304 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block320 : treeBlock 320 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block336 : treeBlock 336 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block352 : treeBlock 352 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block368 : treeBlock 368 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block384 : treeBlock 384 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block400 : treeBlock 400 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block416 : treeBlock 416 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block432 : treeBlock 432 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block448 : treeBlock 448 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block464 : treeBlock 464 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block480 : treeBlock 480 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block496 : treeBlock 496 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block512 : treeBlock 512 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block528 : treeBlock 528 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block544 : treeBlock 544 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block560 : treeBlock 560 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block576 : treeBlock 576 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block592 : treeBlock 592 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block608 : treeBlock 608 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block624 : treeBlock 624 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block640 : treeBlock 640 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block656 : treeBlock 656 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block672 : treeBlock 672 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block688 : treeBlock 688 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block704 : treeBlock 704 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block720 : treeBlock 720 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block736 : treeBlock 736 12 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block748 : treeBlock 748 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block764 : treeBlock 764 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block780 : treeBlock 780 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block796 : treeBlock 796 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block812 : treeBlock 812 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block828 : treeBlock 828 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block844 : treeBlock 844 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block860 : treeBlock 860 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block876 : treeBlock 876 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block892 : treeBlock 892 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block908 : treeBlock 908 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block924 : treeBlock 924 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block940 : treeBlock 940 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block956 : treeBlock 956 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block972 : treeBlock 972 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block988 : treeBlock 988 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1004 : treeBlock 1004 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1020 : treeBlock 1020 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1036 : treeBlock 1036 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1052 : treeBlock 1052 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1068 : treeBlock 1068 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1084 : treeBlock 1084 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1100 : treeBlock 1100 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1116 : treeBlock 1116 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1132 : treeBlock 1132 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1148 : treeBlock 1148 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1164 : treeBlock 1164 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1180 : treeBlock 1180 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1196 : treeBlock 1196 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1212 : treeBlock 1212 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1228 : treeBlock 1228 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1244 : treeBlock 1244 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1260 : treeBlock 1260 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1276 : treeBlock 1276 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1292 : treeBlock 1292 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1308 : treeBlock 1308 1 s4Check = true := by decide +kernel
theorem s4Verified : treeBlock 0 1309 s4Check = true := (@treeBlock_merge 0 656 653 s4Check (@treeBlock_merge 0 320 336 s4Check (@treeBlock_merge 0 160 160 s4Check (@treeBlock_merge 0 80 80 s4Check (@treeBlock_merge 0 32 48 s4Check (@treeBlock_merge 0 16 16 s4Check s4Block0 s4Block16) (@treeBlock_merge 32 16 32 s4Check s4Block32 (@treeBlock_merge 48 16 16 s4Check s4Block48 s4Block64))) (@treeBlock_merge 80 32 48 s4Check (@treeBlock_merge 80 16 16 s4Check s4Block80 s4Block96) (@treeBlock_merge 112 16 32 s4Check s4Block112 (@treeBlock_merge 128 16 16 s4Check s4Block128 s4Block144)))) (@treeBlock_merge 160 80 80 s4Check (@treeBlock_merge 160 32 48 s4Check (@treeBlock_merge 160 16 16 s4Check s4Block160 s4Block176) (@treeBlock_merge 192 16 32 s4Check s4Block192 (@treeBlock_merge 208 16 16 s4Check s4Block208 s4Block224))) (@treeBlock_merge 240 32 48 s4Check (@treeBlock_merge 240 16 16 s4Check s4Block240 s4Block256) (@treeBlock_merge 272 16 32 s4Check s4Block272 (@treeBlock_merge 288 16 16 s4Check s4Block288 s4Block304))))) (@treeBlock_merge 320 160 176 s4Check (@treeBlock_merge 320 80 80 s4Check (@treeBlock_merge 320 32 48 s4Check (@treeBlock_merge 320 16 16 s4Check s4Block320 s4Block336) (@treeBlock_merge 352 16 32 s4Check s4Block352 (@treeBlock_merge 368 16 16 s4Check s4Block368 s4Block384))) (@treeBlock_merge 400 32 48 s4Check (@treeBlock_merge 400 16 16 s4Check s4Block400 s4Block416) (@treeBlock_merge 432 16 32 s4Check s4Block432 (@treeBlock_merge 448 16 16 s4Check s4Block448 s4Block464)))) (@treeBlock_merge 480 80 96 s4Check (@treeBlock_merge 480 32 48 s4Check (@treeBlock_merge 480 16 16 s4Check s4Block480 s4Block496) (@treeBlock_merge 512 16 32 s4Check s4Block512 (@treeBlock_merge 528 16 16 s4Check s4Block528 s4Block544))) (@treeBlock_merge 560 48 48 s4Check (@treeBlock_merge 560 16 32 s4Check s4Block560 (@treeBlock_merge 576 16 16 s4Check s4Block576 s4Block592)) (@treeBlock_merge 608 16 32 s4Check s4Block608 (@treeBlock_merge 624 16 16 s4Check s4Block624 s4Block640)))))) (@treeBlock_merge 656 332 321 s4Check (@treeBlock_merge 656 156 176 s4Check (@treeBlock_merge 656 80 76 s4Check (@treeBlock_merge 656 32 48 s4Check (@treeBlock_merge 656 16 16 s4Check s4Block656 s4Block672) (@treeBlock_merge 688 16 32 s4Check s4Block688 (@treeBlock_merge 704 16 16 s4Check s4Block704 s4Block720))) (@treeBlock_merge 736 28 48 s4Check (@treeBlock_merge 736 12 16 s4Check s4Block736 s4Block748) (@treeBlock_merge 764 16 32 s4Check s4Block764 (@treeBlock_merge 780 16 16 s4Check s4Block780 s4Block796)))) (@treeBlock_merge 812 80 96 s4Check (@treeBlock_merge 812 32 48 s4Check (@treeBlock_merge 812 16 16 s4Check s4Block812 s4Block828) (@treeBlock_merge 844 16 32 s4Check s4Block844 (@treeBlock_merge 860 16 16 s4Check s4Block860 s4Block876))) (@treeBlock_merge 892 48 48 s4Check (@treeBlock_merge 892 16 32 s4Check s4Block892 (@treeBlock_merge 908 16 16 s4Check s4Block908 s4Block924)) (@treeBlock_merge 940 16 32 s4Check s4Block940 (@treeBlock_merge 956 16 16 s4Check s4Block956 s4Block972))))) (@treeBlock_merge 988 160 161 s4Check (@treeBlock_merge 988 80 80 s4Check (@treeBlock_merge 988 32 48 s4Check (@treeBlock_merge 988 16 16 s4Check s4Block988 s4Block1004) (@treeBlock_merge 1020 16 32 s4Check s4Block1020 (@treeBlock_merge 1036 16 16 s4Check s4Block1036 s4Block1052))) (@treeBlock_merge 1068 32 48 s4Check (@treeBlock_merge 1068 16 16 s4Check s4Block1068 s4Block1084) (@treeBlock_merge 1100 16 32 s4Check s4Block1100 (@treeBlock_merge 1116 16 16 s4Check s4Block1116 s4Block1132)))) (@treeBlock_merge 1148 80 81 s4Check (@treeBlock_merge 1148 32 48 s4Check (@treeBlock_merge 1148 16 16 s4Check s4Block1148 s4Block1164) (@treeBlock_merge 1180 16 32 s4Check s4Block1180 (@treeBlock_merge 1196 16 16 s4Check s4Block1196 s4Block1212))) (@treeBlock_merge 1228 48 33 s4Check (@treeBlock_merge 1228 16 32 s4Check s4Block1228 (@treeBlock_merge 1244 16 16 s4Check s4Block1244 s4Block1260)) (@treeBlock_merge 1276 16 17 s4Check s4Block1276 (@treeBlock_merge 1292 16 1 s4Check s4Block1292 s4Block1308)))))))
theorem s4Blocks : treeBlock 0 1309 s4Check = true := s4Verified
theorem s4Known : Known s4Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) s3Stock) s2Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 11 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_123276.Source

namespace PEqualNP.Outside.L_meta_123276.Result

open PEqualNP.Outside.L_meta_123276.Source in

theorem solve : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008242912 * 2 ^ 32 + 4007717568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008242912 * 2 ^ 32 + 4007717568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeee8eee0eee0eac0
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s4Stock
  have size : 11 ≤ t :=
    hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [12, 15]⟩], 16⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size

end PEqualNP.Outside.L_meta_123276.Result

namespace PEqualNP.Outside.L_meta_123276.Transport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
def dualGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < L)) then ⟨GateOp.or, g.inputs⟩ else ⟨GateOp.and, []⟩
  | GateOp.or =>
      ⟨GateOp.and, g.inputs.filter (fun i => decide (i < L))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < L then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | op => ⟨op, g.inputs⟩

def dualGates (L : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGate L g :: dualGates (L + 1) gs

theorem dualGates_length (L : ℕ) (gs : List Gate) : (dualGates L gs).length = gs.length := by
  induction gs generalizing L with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dualGate_ok (L : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate L g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGate L g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr (Or.inl rfl), hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => exact ⟨Or.inr (Or.inl rfl), by simp⟩
    | cons i rest =>
      dsimp only
      split
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩

theorem dualGates_ok (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok L g (hgs g (by simp))
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

theorem getD_map_not (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (w.map (!·)).getD i false = !(w.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
  simp

theorem dualGate_and_all (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = true) :
    (l.map fun i => (w.map (!·)).getD i false).any id = !(l.map fun i => w.getD i false).all id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [getD_map_not w i hall.1, ih hall.2]
    cases w.getD i false <;> cases (l.map fun k => w.getD k false).all id <;> rfl

theorem dualGate_and_oob (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = false) :
    (l.map fun i => w.getD i false).all id = false := by
  induction l with
  | nil => simp at hall
  | cons i l ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    by_cases hlt : i < w.length
    · simp only [List.all_cons, decide_eq_true hlt, Bool.true_and] at hall
      rw [ih hall, Bool.and_false]
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      rw [hwi, Bool.false_and]

theorem dualGate_or_aux (w : List Bool) (l : List ℕ) :
    ((l.filter (fun i => decide (i < w.length))).map fun i => (w.map (!·)).getD i false).all id =
      !(l.map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hlt : i < w.length
    · simp only [List.filter_cons, decide_eq_true hlt, ite_true, List.map_cons, List.all_cons, List.any_cons, id_eq]
      rw [getD_map_not w i hlt, ih]
      cases w.getD i false <;> cases (l.map fun k => w.getD k false).any id <;> rfl
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      simp only [List.filter_cons, decide_eq_false hlt, ite_false, List.map_cons, List.any_cons, id_eq]
      rw [hwi, Bool.false_or]
      exact ih

theorem dualGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · rename_i hall
      exact dualGate_and_all w g.inputs hall
    · rename_i hall
      have hfalse : g.inputs.all (fun i => decide (i < w.length)) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [GateOp.eval, List.map_nil, List.all_nil, dualGate_and_oob w g.inputs hfalse, Bool.not_false]
  · unfold dualGate; rw [h]; dsimp only
    exact dualGate_or_aux w g.inputs
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i rest =>
      dsimp only
      split
      · rename_i hlt
        simp only [GateOp.eval, List.map_cons, List.headD_cons, getD_map_not w i hlt, Bool.not_not]
      · rename_i hlt
        have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        rw [hwi]; rfl

theorem dualGates_wires (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    ∀ w : List Bool,
      wiresFrom (dualGates w.length gs) (w.map (!·)) = (wiresFrom gs w).map (!·) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hx => hgs g' (by simp [hx])
    change wiresFrom (dualGates (w.length + 1) gs)
      (w.map (!·) ++ [(dualGate w.length g).op.eval
        ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)]) =
      (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).map (!·)
    rw [dualGate_eval w g hg]
    have hstep : w.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => w.getD i false))] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by simp
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    rw [← hlen]
    exact ih hrest _

theorem wiresFrom_length (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]; simp; omega

theorem dualCircuit_eval {n : ℕ} (C : Circuit) (hfan : FanInTwo C)
    (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) (x : Fin n → Bool) :
    (⟨dualGates n C.gates, C.output⟩ : Circuit).eval (List.ofFn x) =
      !(f (fun i => !x i)) := by
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    exact Bool.noConfusion (hdef.symm.trans ((hev x0).trans hx0))
  let y : Fin n → Bool := fun i => !x i
  have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
    rw [List.map_ofFn]
    congr 1; funext i; simp [y]
  have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
      (C.wires (List.ofFn y)).map (!·) := by
    change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
    rw [hxy]
    have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
    rw [hdg]
    exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
  have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
    change (wiresFrom C.gates (List.ofFn y)).length = _
    rw [wiresFrom_length]; simp
  change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
  rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
  exact congrArg (!·) (hev y)

theorem dual_size {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  exact ⟨⟨dualGates n C.gates, C.output⟩, dualGates_ok n C.gates hfan,
    by simpa [Circuit.size, dualGates_length] using hsz, dualCircuit_eval C hfan f hf hev⟩

theorem dualGates_mono (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · obtain ⟨hop, hlen⟩ := hgs g (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
      rcases hop with hop | hop
      · simp only [dualGate, hop]; split <;> simp [hlen]
      · exact ⟨by simp [dualGate, hop], by
          simpa [dualGate, hop] using (List.length_filter_le (fun i => decide (i < L)) g.inputs).trans hlen⟩
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4007717568 * 2 ^ 32 + 3938511040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def donorGoal (x : Fin 6 → Bool) : Bool := Nat.testBit (4008242912 * 2 ^ 32 + 4007717568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def perm : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]
def invPerm : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem forwardRows : ∀ x : Fin 6 → Bool, (!(posted (fun i => !x (invPerm i)))) = donorGoal x := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem backwardRows : ∀ x : Fin 6 → Bool, (!(donorGoal (fun i => !x (perm i)))) = posted x := by
  decide +kernel

theorem applyDonor
    (donor : ∀ s, HasCircuitSize 6 donorGoal s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = donorGoal x)
    (s : ℕ) (hs : HasCircuitSize 6 posted s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = posted x := by
  let flipped := fun x : Fin 6 → Bool => !(posted (fun i => !x i))
  have hs' := relabel_size invPerm flipped s (dual_size posted ⟨fun _ => true, by decide⟩ s hs)
  have eq : (fun x : Fin 6 → Bool => flipped (x ∘ invPerm)) = donorGoal := funext forwardRows
  rw [eq] at hs'
  obtain ⟨C, hmono, hsz, heval⟩ := donor s hs'
  have hfan : FanInTwo C := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hmono g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    exact ⟨hop.elim Or.inl (fun h => Or.inr (Or.inl h)), hlen⟩
  let D : Circuit := ⟨dualGates 6 C.gates, C.output⟩
  have dmono : Monotone2 D := dualGates_mono 6 C.gates hmono
  have dsz : D.size = C.size := by simp [D, Circuit.size, dualGates_length]
  have deval := dualCircuit_eval C hfan donorGoal ⟨fun _ => true, by decide⟩ heval
  refine ⟨relabel 6 6 perm D, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(dmono g0 hg0).1, by simpa [relGate] using (dmono g0 hg0).2⟩
  · exact (show (relabel 6 6 perm D).size = D.size by simp [relabel, Circuit.size]).le.trans
      (dsz.le.trans hsz)
  · intro x
    have ev := (rel_fold 6 6 perm D.gates _ _ (rel_init 6 6 perm x)).2.2 D.output
    change (relabel 6 6 perm D).eval (List.ofFn x) = D.eval (List.ofFn (x ∘ perm)) at ev
    exact ev.trans ((deval (x ∘ perm)).trans (backwardRows x))

end PEqualNP.Outside.L_meta_123276.Transport

theorem PEqualNP.Outside.L_meta_123276 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3938511040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3938511040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_123276.Transport.applyDonor PEqualNP.Outside.L_meta_123276.Result.solve
