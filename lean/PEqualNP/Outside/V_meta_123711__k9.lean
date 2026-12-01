import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123711__k9.Checker

abbrev Forest := Nat → Nat × Nat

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

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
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

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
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
    {roots values : List Word} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Word} {word : Word}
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

theorem agreesBuilds {i j mask : Nat} {roots values : List Word} {word : Word}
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

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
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

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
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

theorem buildsWeaken {mask : Nat} {small big values : List Word}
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

theorem gateBuildsIndex {mask : Nat} (bank values : List Word)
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

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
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

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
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

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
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

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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

theorem extractWordLive {roots values : List Word}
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

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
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

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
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

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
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

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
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

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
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

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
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

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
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

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Word} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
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

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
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

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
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

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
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

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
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

theorem boundClosesSound {state : RowState} {bound : Bound}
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

theorem knownClosesSound {bounds : List Bound} {state : RowState}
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

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : PointWire rows) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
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

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Word) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Word}
    {src dst : Word} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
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
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List Bound}
    {source destination : Bound} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Word) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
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

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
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

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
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

theorem essentialWordsIn {stock : List Word} {witnesses : List Witness} {S : Finset Word} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Word} {witnesses : List Witness} {minimum : Nat}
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

theorem essentialLift {stock cutStock : List Word} {witnesses : List Witness} {minimum cut prior : Nat}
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

def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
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

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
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

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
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

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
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

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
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

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Word) (chart : Option RowChart) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Word} {chart : Option RowChart}
    (ok : chartCheck goal chart = true) (c : RowChart) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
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

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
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

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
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

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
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

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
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

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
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

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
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

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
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

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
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

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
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

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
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

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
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

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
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

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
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
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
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

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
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

theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : RowState}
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

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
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

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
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

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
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
    let s : RowState := (remaining, words, history)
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

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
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
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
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
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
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

def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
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

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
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

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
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

def dagShiftCheck (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : Lower oldMask old oldGoal min)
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

def moveSchedule (stages : Array WordMoveStep) (indices : List Nat) : WordMove :=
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

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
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
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_123711__k9.Checker

namespace PEqualNP.Outside.V_meta_123711__k9

open PEqualNP.Outside.V_meta_123711__k9.Checker
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def raw : List (BitVec 25) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def stock : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def target : BitVec 25 := 11767939

def forestData : Array Nat := #[
0x2c007c37e000620002526801c4ac002526801a32c00252680181ac00252680123140054c98012314004c69801218e002526800e314003c02000e02c002526800a314002c02000a02600242fe000620000526800618e0005268002314000c02000202600041fe000,
0x1a000fc08003a1a000f405003a1a000ec03803a00900b4c9803318e00cc68003500800d405003300e00cc02202d1a000b808002e01a00bc02002e00400b439e000620007d28001f49a00a526801f49a0090c680243140094c5002418e007d2680203140084020020,
0x26015408005e00e015466805b008016cc6005601401646480580200158020056008015405402d32601406980501a0014463805001480b46980471a0011c65004701a012803804a026011c680048008011c03c02d1a6010c080044014010c03a02d32600e809803a,
0xe01e868007b02001ec06807c00801ec02007a01f00b529806e4a001b8c680761a601b8c6807402601b8c8006f31a01bc65007002001bc02006e01b00b4c8006a18e01a803806a49e0154668067008019cc600661a6015463805519a01880200623180180020060,
0x18e00b468009e18a00b58800934a0024cc800931a0024c08009349a0250c6809419a0250068094008024c09c02d32601e869807a1a0023c63807a008023409807a1a0022008008801a022402008801a01e8680083020020c068084008020c05007a1a00200080080,
0x3148280c400a049a02f06680bc1a102806820a061c02b526c0ad49602b4c540ad31482b4c400ad31402cc66c0ad18e82b46280ad31402b80500ae01b02b46800a01a002ac66a0a019402a463c0a01a002986680a618e82806280a002002840680a100e02840240a0,
0x1a0037c6800de19480b4c980d71a6035c6800da1a0035c6800d8194035c63c02d326033c6800d41a6033c6800d21a0033c6800d0194033c63a02d7a202818840a062082818700a049a03252840a04a082812800c649b02812800c449a82812580a049a0304c840a0,
0x61c03ad26c0eb49a83ad2580eb49a03ecc840eb31483acc400eb49a03d86680f61a103ac66a0eb19403cc63c0eb19a03c463a0eb18a03ad2680ec19a03b00680ec02103ac69802d32603a06980e81a080b4c680e319403946980e318e038c65402d32603786980de,
0x621044187011049b044126a110496044126811a3210440c52110310044126811519a045468411049a044466811101a044408411032600b4c9810e32080b4c6810c31500b4c981093200424c5202d31000b588010432004106801041a700b469a02d7a203ad8840eb,
0x1ac04d8c5013c18e04f469813c18e04d869813702604dc08013800804dc0681360ef80024a002d7a700b5e9a02d7a200b588013062700b589a02d62604b588402d62604ad88202d61c00b58801284a700b526a02d49600b5880123320048cc9c02d32680b5e88110,
0x314057cc981543140574698154314056463815a1a005646381543140554638156008055409815417b80012681453140544cb0145314053c6b0145314052c63814c1a6052c6381451a60518098146020051c02014601a05143de00049a04d8c5014232c04d8c50140,
0x31405dc63817e1a005dc63817a00805ec06817a02605dc63817802005dc06a16231405bc6381741a005bc63817202605bc63817002005bc024162314059c63816c1a0059c63816a026059c638168020059c02216218e058c02016401a058c01016217c8001268154,
0x194067c63c181194067463a18161c064125819031b0640c54190310064063c19018e864062819001a064405019100e064401c19018e0604628181008063408418118e062c082181008062406c18118e0610038184008061402018401506040201820040604080162,
0x31a06fc6381b800806f40801b831a06e46501ba00806e40681b80270588c501b418e06d46801b402685892681ae31406c46381ae00806bc0681ae0210588c501ac0208589e8818161c060528418149b06052581813150604c5218131006046381a21950604652181,
0x61c07652581d931b0764c401d918f076463a1d918a07646381d518a07540201d601b0754680162620072cc681d2314072cc681d0194072d2681cc19407346381cc18e072c66c16218e072462816231a07146681c501a07158781b84a006e06501c101407052601bf,
0x31a07fcc521f831007e06801f919a07e46501f900807e46341f83140588c4016218e07d469c16231407cc69a16218e07c468416231407bc6821627a207558701d54a107552581d53150754c521d531007546381e619507546521d5194078c63c1d5194078463a1d5,
0x49a858925816249a0870c6821c3210588c821624a00860c5021831b0588c8021631a8588c8021331a084cc541623200840c682103148589e881f831a082c66820b01a082d87c1f861c07e12841f849b07e126a1f849607e0c5020431b07e0c6a1f831a0804c541f8,
0x19408f4c5023e02608f45fa00049a08c8c5023a32608c8c502381a608c866823231408d465023231408cc09823217d80024a01624a008b0c8022c1a008b008022c7a50589e881626270589884162620858987016249a08952841624a0858928022249b0589280220,
0x4a0097cc5025e1a6092189825a4a0096cc5025a0260921280257320095de902496260924c6825461e0949280252314092528024e31a093c63824e1a0092528024a31a092c63824a020092402024817f000126823d3140914c9823d314090c69823d19a08f4c50240,
0x31409fc02027e02c09b926826f19a09bcc5027a19409bc03827801a09bcc5027501409d405026f31409c005027018e09c403827000809bc09826e17f800189826b4a609ae4a82487ac09212802687a4099989826649a09218982624a0098cc50262326092189825e,
0x6260a7c65029e1a009b9eb02946260a6d2682946260a5d2802983140a5c6982946260a5466829419a09b9eb02826260a452682826260a3528028e3140a34c982826260a2528028a3140a246982826260a1c6682826260a0d2802843140a0c65028218e09b926827e,
0x260afc6ee00093209b9eb02bc62009b9eb02b86260ae52682b84ac09b9eb02b46260ad52682b432c09b9eb02b232009b9eb02ae6260abd2682ae31a09b9eb02a46260aad2682a46260aa46682a46260a952802a63140a946502a41ac09b9eb029e6260a8469829e,
0x18e0b740202de01a0b740102dc1bc80018b02bf4ac0afd2982d849a0afd2982d33260b4cc802d43140b4cc982bf4a60b38c982ce3200b3cc502ce1a60afd2982c43260b10c802ca3140b10c802c51a00b146682c618e0b146802c418e0afcc502c018e0b040202c0,
0x18e0bfc6802f818e0bec0202fc01a0bec0982f818e0be40802f801a8b70c502ee18e0bd46802ee18e0bc40202f201a0bc40982ee18e0bbc0802ee0090b706682ec18c0bacc502e118e0ba46802e118e0b940202e601a0b940982e10060b8c6382e20200b840222dc,
0x3150c58c4031619b0c5863c31618e8c5862831601a0c5c05031700e0c5c01c31618e0c0862830219a0c400683100140c440203100210c0863830e0208c0928030a31a0c2c02030a01b0c0863830500e0c140203060080c140543020080c0c0103020200b70c502f8,
0x3140cfc63833c0080cf406833c0210b70c5033818e0ce40983380208b71e883026208c098703024a00ccd26c3024960c08c843023150c08c523023100c0866832c1a10c0863832a1950c086523021940c9c63c3021940c9463a30261c0c5926a3164960c58c68320,
0x1a00b7188035631a0d74c5035631a0d6c65035649a0d5c65035818e0d5c63835619b0b7063835418a0b70c803481a00d2066835018e0d2002034e0200d2066834901a0d2405034a0080d240683480270b70c5034418e0d146803440268b7189833c49a0cf128033f,
0x1a08b71e883606208d818703604960d80c843603150d80c523603100d806683761a10d806383741950d806523601940dc463c3601940dbc63a36061c0d9926a3664960d98c4036619b0d9863c36618e8d9862836618e0d806283604a00d84c683620080d8406c360,
0x49a8e412583903210e40c5039c31b0e40c6a39031a0e64c5439031a0e5cc523903100e4068039119a0e446503910080e446343903140b70c402dc3200e2868038a19a0e2c63838a1a70b70c503881a68b718983844a00e146383841a10b70c5038018e0e04698380,
0x49b0b712803be49a8b712582dc3200eecc9c2dc49a0ee0c683b83210b70c822dc4a00ed0c503b431b0b70c803b231a8b70c803af31a0ebcc542dc3200eb0c683ac3148b70c803aa7a20e4188239049a0e946683a501a0e9587c39061e0e8d8703904a00e8526c390,
0x3140f7c0983de1be80012683d33140f6cc983d33140f646983d319a0f4cc503d61940f4cc503d40260f4c6f60003260f464a02dc7a68b718803cc1a00f300803cc7a50b71e903ca7a20b718983c86210b718822dc61c0b7129c2dc49a0f0d2842dc4a08b712803c0,
0x3260fa52983fb3260fecc803fc3140fec6983e94a60fd8c983f63200fdcc503f60260fa52983ea3260fa8c803f23140fa86383f01a00fa8c803eb1a00fac6683ec18e0fac0803ea0080fa46fc00049a0f78c503e63260f78c503e41a60f786683de3140f846503de,
0x20106d88041c49a107463841c01a106c022416620105d26841818e105c0104161dc80024b04067a6104d2684067a6103d880410314103c638406314102c63840c008102c098406314101c638408008101c0804061db80018b03e94ac0fa529840249a0fa4c50400,
0x1510d408043e00e90d463843900810ec08043900e10e402243501810dc02043600410d40684167a610a588043231410a463843002610a588042e01410a588042a49a10ac63842a00e10a40244167a6106d880426314106c638424026106d88042049a1084638420,
0x61c114526c45149a91452584513151144c524513101144654451194914405045618a11440684520141148038452007114463843518a10d526844c314113402044c02110d463844a02090d52804443141110c6844518e111402044401b10d4c684401941104020440,
0x31a11fc63847862011e4c6847949a11e865047a00811e405047801b1059e9847262011d4c5047218e11cc08047201a9059e8843562110d588243561c10d526c43549a90d525843531b10d4c6a43531010d465046619b10d466a43519a118c63c43519a118463a435,
0x18e121862848649a126cc5049c008126c08448618e12640824864a0124cc5049331a1250638494008124c06c4860081244054486020123c03a48618e122802048c020122803848a0089218060488008121c0104860201059e9847862011e128047862011fd26847f,
0x2612fc0824167a21219884486620921987048649b12192584863151218c5248631012186384b4195121865248619412c463c48619412bc63a48661c128126c4a049a92812584a03151280c404a018f128063a4a001412946284a001a12840504a100e128401c4a0,
0x314136c6384de1a6136d8804dc194136c63a41662013552684d649a135c6784d618e1354628416620133d2684d218e133c0204d0020133c09c416314133409a41662613152684c54a01320c504c818e13140204c601a13140844167a612fd8804c231412fc6384c0,
0x19a13ed2684fe19413ed2684fc00813ec6344fa31410598984f831010598804f449a13d46384f41a71058c504f21a690598984ec49a13b12804ed31413b46384ec1a11059e984e64a013998804e731a139c6384e619b1059e984e31a6138c6524167a6136d8804e0,
0x620147cc6851e3149059e884fa62113e98824fa61c145866c516014145c06c51662013e98704fa49b13e926a4fa4a014452584fa314143cc6c4fa31a93e988050b31a142cc544fa6201420c6850831493e928050431a141466850431013e98804fb1a013ed268500,
0x62614fd87041649a14f52844164a09059e985394a014e526c4167a614d928053649a9059898534496105926853131a14c4c844163209059e9852b4a014ad88052c31414acc6c4167a614a0c8052831a9059e98523320148d88052431a148cc544167a61478c8051e,
0x194157463855e18e157402055c1df00024b05547a61565268554314155c09855431415540805541de80024b054c7a6154526854c314153c09854c314153408054c1dd80024a04167a71059e9a4167a2151068454401a15140845447a61059e884166211059882416,
0x19415fc03857e00915a8c8057531a15d463857519a15dc65057700815dc09857500e15d402256a19a15ac65056b00e15c406856b01415bc05056b01415b003856c00815ac01056a1e380024b055c7a6159d26855c31a1570c505643141571e9855d6201584c5055d,
0x8167c06859e01315a86985911a016446685910201660050598020164408059501a165406859119a1648650592008164403c56a1a0162c66858b01a163005058c026162c03a56a32015f8c6857e19a161865058602615f865058402015f866858201a15f866857f,
0x1a16f4c505be00e16f40205bc01b15a8c8059e31a16786505b81a016786685b619a16786685b319416cc63859e19a16a46505a900e16bc0685a901416b40505a901416a80385aa00816a409859e19416900505a400e16940205a4020167866859f01a167c0505a0,
0xe177c0685d04a01768c505da19417680505da01417412805d131417446505d10141744c685d218e17480385d200e17440205d002115a92805bc31416f06385cc1a016f12685ca19416f06385c700e171c0805bc49a17100685c401416f0c685bd18e16f40205c0,
0x1417f80385fe02017cc0685fb00e17ec0685f301a17e00505f801417cc0685f401417d00385f400817cc09c56a32017a4c685e919417bc6805e919a17b46685e919a17a86505ea18e17a409a56a62617412685d031a17406685d04a01784c505e119417846505d0,
0x195181c66861e194981d87061049a984125861031b1840c546103149840c4061031a18546546101949840628610194184403c610194181cc6860d314183463c60718a181c08060801a1820050608009181c63856a19a181065060418a15a86805f319a17cc6505f3,
0x496181d28063d31418f4c6c60731a981cc6863a315181cc68638314981cc406071a1181c6826074a018c8c5063219b181c68063019a981d87062349a988d25862331b188cc54623310188c63c62318e988c62862331a1890638624015188c66860749a1880c68620,
0x314197c68065b31a197466865b18e196c65456a3201948c6865219a195c698652194195468065219a194c66865218f15a8c8064731a191c66864e1a6191c66864b194192c68064719a192065064819a191c63a56a7a2181d88260761c181d28460749b181d26a607,
0x1a1198c6826634a019f0c5067c19b198c68067a19a998d87066f49a99bd25866f31b19bcc5466f31019bc62866f31a19c063867001519bc66866349a19b0c6866c195198cc6866a18f198c62866331a19900686643141994038664015198c66856a4a0196d26865b,
0x3141a7c63c69618a1a592806973141a5c05069731a1a6063869800e1a5c06c6961a015a988068f4a01a3c68068f49a1a40c686901941a3c66c56a3201a3068068c19a95a9e88663620998d8706634a1198d26c66349a998d2586634a01a0cc6c66331a998cc40663,
0x1a115a8c686bc1941af46986bc1a095a9e886966209a598706964a11a5926c6964961a58c546963149a58c406961a11a586826964a01ab8c506ae19b1a586546961949a598706a149a9a852586a131b1a84c546a13149a84c406a118a1a846506a200f1a84650696,
0x61c1b492846d249b1b4926a6d24961b492806da31b1b48c6a6d23101b48c686d61951b48c686d300e1b4c0546d231a15a92806cf49a1b3cc5456a31015a86806ca19a1b286506ca1a715a8c806c731a1b1c69a56a6261b012686c019a1b012806c13141b046506c0,
0x49615a8c9c56a32695a98986fb49a1becc8456a3261be4c8256a7a21ba18826e861c1ba12846e849b1ba12586e83151ba0c526e83101ba12806ed3141bb466c6e84a01ba4c506e90141ba406c6e832015a98806e54a01b94c6c56a3201b8cc6a56a7a21b498826d2,
0x3149c4cc4071319a9c4c65471318f1c4c63a71318a1c4c6507170081c5c03c71300e1c540247130041c4c0207110041c440107101e480024a056a7a695a9e8856a62715a988456a62095a987056a6261c192687064a115a928256a4a01c0d26c56a4a01c0526a56a,
0x49c41e8871161c1c4528271149a9c452587113209c44c6c7113151c44c527113101c44c6873318e1ccc6547111949c4465073018f1c4465072e18e9c4462871101b1c4406a71131a1ca06387280151c4465072600f1c440247110089c458707134961c4cc6a713,
0x18f1d5c65075e18e9d5c62875718e1d6c0547570141d640327570091d5c0807456201d452807513141d44c687521941d4406c74531a1d3863874e0151d146387460081d2c0807460081d240687460081d1c05074600d1d1402271018e1d000207420201d00020740,
0x1981dfd2587454a01df0c5077c31b1d14c6a74531a1de4c5474531a1ddcc527453101d146827454a01dc8c5077219b1d14c687701951d1468076d19a1db464a74518f1d14c6876a0211d140827454961d5cc547573149d5cc4075718e1d8c6547571949d5c650760,
0x1941e7c63c7961941e7463a79618a1e5863879a0151e5805079800c9e580107960201e1d8807924a01e48c5079201b1e1cc687900151e1c08078e00e9e1c08078a01a1e2805078a00d1e1c6787880041e1c0247107a21d1588274561c1d1528474549b1d1526a745,
0x31b1e1cc6a78731a1ef4c5478731a1eecc5278701a1ee4c407871a11e1c6827874a01ed0c507b419b1e1cc687b21951e1cc807ad0201eb46687ae01a1eb464a7873201eac62878731a1ea40847870209e1d2587963151e58c527963101e586387a21951e58652796,
0x201f6c6387dd00e1f740687db00e1f6c0367101a01f606687d83181f306987cc19a1f506507d41921f4c6507cc0141f446487cd00e1f3c0307ce00e1f340987cc0099c41e887876209e1d8707874a11e1d26c78749a9e1c0687c41981f0d2587874a01f00c507c0,
0x151c40c507f018e1ff46987f018e1fec0987f018e1fdc0207f80201fdc0807f00201fd40507f018e1fc40207f20201fc40387f00139c40c807e831a1fa06387e819a1fa46507e90081fa40987e800f9c40c507db1941f6c6387e300e1f8c0987db18e1f800387e0,
0x31b2010c6881e3152010c4080419b2010654804194a01125881618a205803c816194201062880431a204463881100e2044054804014203c024804008a011258807314a01cc4080718a201c03c807004201c02080400e201401080400820006508010082004010800,
0x19a20f802083e00f200003a80061c20b526a82d49620b4c6c82d31520b4c4082d19b20b465482d18a20b4c6883100e20c405482d014a0b403c82d00420b403880031a20a463882900e20a402480031a209063882400e2094038824008a00187080449aa011258804,
0x19aa00066885e18f200066885c18ea00187085349aa14d258853314a14cc68856195214c62885300f214c6388001942144628800194213802084e0212000c6884b18e212c0828004a02110c508441942110c6884500e211402084401b20006688410082104054800,
0x1a21f005087c18e21f403887c0199c4128087531421d465087531a21d863887618e21d40567107a2200188280061c20012848004a021bd26c8004962000c8480031b2000c6a80061c2198c40866195219805486631a2000c408004a02184c50861194218466c800,
0xf227c63888a19a227462888a19a226802089a00f222803a88a4962244c40891195224465289118a2244054891004224403888a31a223803888e009222866888b008222c01088a0082214c6888618e2218038886004221406c71031421f063888202621f0638880,
0xf22152808bb31422ec6508bb01422ec0248854a022d4c508b519422d40508b601422d402288561c222926c88a49aa22925888a31b2228c6a88a49622acc408ab19522acc6888a31022286508a819b22286688a618f222863a88a496227cc5489f194a27c62889f,
0x4a02368c808da19a23746388da19a236c0388da01b2214c808d618e23580388d601522158808d3020234c05288561c231526c8c549aa3152588c531b2314c6a8c5310231466c8c518a23140548c500923140228c500423140508854a02300c508c019423000508c0,
0x3102214c808fd18e23f4654885194a2158708f331b23ccc6a8f331023cc66c8f319523cc6288f301523cc6508854a023c06508f018f22152808ed19423b463a88532023a86388ea18a22152688e431a23906388e419423940388e40212214c508e11942384082885,
0x194246c05091b18e247003891c008246c09891a01b9c41e88885621221588288561c22152848854a0a21587090f496243cc6c90f01b243d2808854962214c6890c3212214c8090a3152214c5288561c240926c90231aa408c4090219524080549023142214c80900,
0x19b24bcc6893e19524bc63c92f18ea4bd25893131524c4c5293131024c463893619524c465093418f24c462893100924c463892f18a24bc0827107a6246989891a49a246928092a31a246928092819a24698809224a02488c5092231a248c65092218e2468c5091b,
0x8257c64a95118f254402095c192256c63a9513142564628951014a544650955008255403c95100e254c024951004254402094f004253c08471061c24bd26c92f49aa4bd25892f3142524c6c92f31aa4bcc6894631524bcc68944314a4bcc4092f1a124bcc50940,
0x31025d063c97418ea5d062897400825ec03c97400ea5d003897800925d0038976008a5d001097401a253d26897031a25c0638970015253c65096e00f253c66896b01a25ac02494f01a25a402294f61c254403896600c2595258951314a544c40951195254465095f,
0x192267d87094f49aa53d25894f31b253cc6899818e2660038998318a53cc5494f18e2650038994318264cc5294f49a2644c4094f19aa53cc6898d18e263465494f19a262c65294f194262463c94f194261c63a94f18a253c08494f194260c06c94f01aa53d258974,
0x1a026f86389be18a9c418709a84a0a6a126a9a849626a0c829a831b26a0c549a8314a6a0c409a81a0a6a067c9a831a26c06389b019526a06529a819426b463c9a819426ac63a9a849e26a46289a818a1c412809a31a0268cc689a418e268c0867107a2253c0509a0,
0x19527646529d9496276c6289db00f276c6509d918a276463c9c81a027546689d500827546369c818aa7218709ca31aa728c529ca310272866c9ca194a72863c9ca18ea7286289ca18a27200269c818e1c40c509c21a627086809c219a27080209c218d9c40c909be,
0x49627acc6c9eb31aa7ad2589f931027e46549f901527e4c689eb31027ac6509f619b27ac6689f418f27ac63a9eb49627b8c549ee18a27b803c9ee18e27ac6689ec18a27ac6549c81a0279c6509e7008279c64e9c831a279463e9c861c276526a9d94962764c409d9,
0x18e2878038a1e3192868654a1a00e286c054a1a314a720c50a151982854068a160182854c429c861c282d26ca0b31aa82cc40a0b193282c648a0c00c2834068a0c013282cc409c831a282466e9c819a2814650a0500828146669c84a02808c50a02195a7218709eb,
0x61c28f1262a3c19328f004ca3c4962720c6e9c861c28d5258a35314a8d4c40a3501b28d4c6c9c831a28c4638a3100e28c4c669c84a028bcc569c819428b5870a2249b2888c6aa2218e28a0038a283192888c60a263102888654a2200e288c054a223152721870a1a,
0x4a0296cc50a5b31a2970638a5c19a296c66ca5631a295c650a58194295c654a5618e9c40650a54192294d8729c819b293c668a50192a93d8709c849ba721870a4a31b292806ca4a49aa720c50a461942918050a46499a721880a4149e2904648a41012290525a9c8,
0x31b29c4c68a7e31529c4c40a7131a29ec684a714a029e0c50a7819b29c466aa7131a29d4654a7119a29cc652a7118a29c463c7107a22959882a5661c2959284a5649b295926aa564962959280a67314299cc6ca5631a2994c54a563102958c68a621a12958682a56,
0x3102a45280a9d1942a7466ca9119aaa44668a9a1952a44668a9818f2a44668a9618eaa44650a9418a2a44668a920152a446547101a62a30680a8c1942a30020a8c1939c4063e7107a229c5882a7161c29c5284a7149b29c526aa7149629c4c84a714a02a00c50a80,
0x3202af8638abe18a2ae1280ab93202ae4668aba18e2ae406cab819b1c40698ab319a2acc650ab30082acc6667104a02ac46567107a22a45882a9161c2a45284a914a02aad26ca914962a44c84a9131b2a44c6aa9161c2a84c40aa11952a84038aa20152a84c68a91,
0x31b2b7806cade4a02ae1258ab831a2b6cc84ab83202b64c54ab8314aae1870ad049b2b40c6aad03102b40654ad000e2b44054ad03142ae0c80ace3102ae0c80acb18e2b2c66cab83202b20638ac81952ae0652ab84a02b10650ac418f2ae1280ac11942b0463aab8,
0x18eabf4628afd0212bf468471061c2bbd26caef49aabbd258aef3142bdcc6caef31aabbcc68af43152bbcc68af2314abbcc40aef0212bbc6827107a62ba5898ae949a2ba4c50aea1a62ba466e7107a22ae1884ab8620aae1870ab84a12ae1282ab861c2b79258ade,
0x31a2c70c50b1c0082c74678b1c3109c41e88b114a0ac45258b113212c44c54b11314ac44c40b1119aac44020b121992c44c407104a02c3c68671061c2bf526aafd4962bf4c6cafd3152bf4c52afd3102bf4c68b0518e2c14654afd194abf4650b0218f2bf4650b00,
0x7a22cc5882b3161c2cc526ab314a02cecc6cb3131aacc5870b351952cd4038b360152cd4c68b313102cc4668b321952cc4c547107a22c85882b2161c2c85284b2149aac85280b2a31b2c84c6ab2161c2c94c6cb251952c94c68b2131a2c88668b221952c84c52710,
0x4962d34c68b5e3212d34c80b5c31b2d34c80b5a3152d34c52b4d61c2d4d26cb531952d4c038b540152d4cc50b4d3202d44c40b4d3202d38638b4e19b2d34c6c7107a22d11284b4449b2d11258b4431a2d1cc84b443142d1466cb4431a9c41280b413202d04c56710,
0x7a22ddd884b774a0addd258b771992ddc660b780122de4080b780192ddd2587104a02dd4c867104a62db4c80b723202db4c68b6d18e2db4c80b6e00e2db4c7e7106262da9268b6a31b9c41e88b4d4a12d35282b4d61c2d84c6cb6119b2d84050b6201b2d85280b4d,
0x31a2e7de88b916212e45282b913142e64650b990142e6527cb9149e2e5d258b9131b2e4466cb911942e48050b9201b2e4526c7107a22e18c50b8c1942e30050b8c49f2e18c6cb8619b2e18650b870142e1c06cb8649a9c41268b8119e2e04080b8201e2e0525a710,
0x6209c41268bbb31a2eec668bbb01a2eed87e7107a62ed9890bb61982ed8060bb661c9c41e88bb161eaec4664bb10192ec58707104a19c41e88ba861c2ea126aba84962ea0684ba801a2ea4084ba84a11c41280ba33142e8c650ba30142e8d27e7106262e8526e710,
0x3142f60638bde0262f60638bdc0202f60638bda01a2f60038bd80092f38c50bd318e2f54098bd300e2f4c022bce18e2f3c068bcf0142f3c010bce1e58000668bcc3182f2de8a7103212f1c680bc8318af1de887106219c41e88bc04a12f00684bc001a2f04084bc0,
0x4a02ff0c50bfc1942ff0050bfc0142fec084bce4a02fb8c50bee1942fb8c68bf518e2fd4638bee18e2fc8038bf20202fb9268bef0082fbc050bee01b2f38698be70202fac080be70202fa4068be70082f9c03cbce1a02f84668be101a2f88050be20262f8403abce,
0x1a03078668c1e18eaf39890c184a43061278c1931e3064638c1818a2f38680c0f18e303c020c14020303c068c1201a303c068c10014303c09cbce314302c680c0b19a302c09abce6262fed268bfb31a2fec668bfb4a0300cc50c03194300c638bfb0083004068bfb,
0x19b30dcc68c3e19530dc63cc3718eb0dc628c3731a30e0038c3801530dc668bce31430b8638c341a030b8650c2e18e30c4638c2e18e30bc020c2e1992f39280c2a49a30a8638c2a1952f38c50c251a03094668c2518e309464cbce1a63088650c2218f2f38698c1e,
0x194316c638c5e18e316c638c5c008316c67cbce6203151280c5431a315c650c5431a3154638c5419b2f38c50c5018e3144680c5019aaf39e88c37620b0dd870c374a130dd26cc3749ab0dd258c374a0311cc6cc3731ab0dcc40c371a130dc682c374a03100c50c40,
0x31431f4638c7e1a631f4682bce7a23199882c6661c3199284c6649b3199258c663153198c52c663103198684c661a0b199280c6f31431bc66cc66195319863cc6618eb198628c664a0319cc50c67014319c06cc661a02f38c50c5b18e318c698c5b18e3184668c5b,
0x3152f38c52bce7a23239882c8e19a326d870c8e4a1323926cc8e49ab238668c964963239280c93314324cc6cc8e31a3244c54c8e310323863cc8e3142f38c40bce1a03228638c8a1a72f38c50c881a6af39898c8149a3204668c814a03208c50c8218e3204684bce,
0xe32fc022cba18e32ec068cbb01432ec010cba1e680024a0bce7a6af38680cb67a22f3989cbce6212f39882bce1a032c5870bce62632b9268cae4a12f39282bce4a032ad26cbce4a032a526abce4962f38c9cbce326af39898ca349a328cc84bce4a03284c6cbce,
0x18e3378038cde0203369268cdb008336c050cda01b32e8698cd3020335c080cd30203354068cd3008334c03ccba1a03334668ccd01a3338050cce026333403acba3143310638cca0263310638cc80203310638cc601a3310038cc400932e8c50cbf18e3304098cbf,
0x2033ec068cfe01a33ec068cfc01433ec09ccba31433dc680cf719a33dc09acba626339d268ce731a339c668ce74a033bcc50cef19433bc638ce700833b4068ce74a033a0c50ce819433a0050ce8014339c084cba4a03368c50cda1943368c68ce118e3384638cda,
0x1a03468650d1a18e3474638d1a18e346c020d1a19932e9280d1649a3458638d1619532e8c50d111a03444668d1118e344464ccba1a63438650d0e18f32e8698d0a1a03428668d0a18eb2e9890d044a43411278d0531e3414638d0418a32e8680cfb18e33ec020d00,
0x19b32e8c50d3c18e34f4680d3c19ab2e9e88d23620b48d870d234a1348d26cd2349ab48d258d234a034ccc6cd2331ab48cc40d231a1348c682d234a034b0c50d2c19b348cc68d2a195348c63cd2318eb48c628d2331a3490038d24015348c668cba3143468638d20,
0x3103548684d521a0b549280d5b314356c66cd52195354863cd5218eb548628d524a0354cc50d53014354c06cd521a032e8c50d4718e353c698d4718e3534668d47194351c638d4a18e351c638d48008351c67ccba6203501280d4031a350c650d4031a3504638d40,
0x31435fcc6cd7a31a35f4c54d7a31035e863cd7a31432e8c40cba1a035d8638d761a732e8c50d741a6b2e9898d6d49a35b4668d6d4a035b8c50d6e18e35b4684cba31435a4638d6a1a635a4682cba7a23549882d5261c3549284d5249b3549258d523153548c52d52,
0x62132e9882cba1a03675870cba6263669268d9a4a132e9282cba4a0365d26ccba4a0365526acba49632e8c9ccba326b2e9898d8f49a363cc84cba4a03634c6ccba31532e8c52cba7a235e9882d7a19a361d870d7a4a135e926cd7a49ab5e8668d8249635e9280d7f,
0x19a36fc652daf01436f4628daf01b36bc06adaf31a36e0638db801536bc650db600f36bc022daf01436c8038db200736bc060db000436bc050daa02036ac068dab01436ac022daa0083698068da7014369c010da61e700024a0cba7a6b2e8680da27a232e989ccba,
0x1ab754c68ddd18e3774054dd500f3754022dd50143760038dd80073754060dd60043754068daa49a3740c68dd01943744038dd001536a8068dce014b6a9870daf49ab6bd258daf18e3724c62daf31536bc638dc63183714c52daf31036bc66adaf31a3704654daf,
0x31a37fc654daa18eb6a8668dfa19437e8020dfa18d36a8678df818a36a8082daa4a037ccc50df301437cc06cdaa02037c406adaa19237bd870dd549ab755258dd531b3754638dea318b754c54dd549a379cc40dd519ab75463cdd518eb754050de218a375406cdd5,
0x19a387cc60e1e7a236a9882daa61c36a9284daa4a03860c50e1849eb6a926cdaa3143855278e1449ab6a9880e1249636a8c82daa4a03838c50e0e31b36a8c80e0c31ab6a8c68e0a31536a8c68e08314b6a8668e0631036a8684daa1a0b6a9280e01314380466cdaa,
0x2638ec050e3e02038ec068e3c01a38ec03ada61a038bc668e2f01a38dc098e2f01438d4080e2f01a38cc068e2f01a38c0050e3000e38bc024da61a03884668e2101a38ac098e2101a38a0050e280203884068e250143894068e2101a3888050e2200e3884022da6,
0xe397c01ce5c0183974010e5c01a393d268e5731a395c650e5800e395c054e4f0203950038e54009393c080e5101a3944022e4f004393c068da61a63914650e450203928038e4a0203914080e4700e391c068e45008391403cda61a038ec668e3b01a3900050e40,
0x19e39fc628e4f01a39f4084e4f020b93d280e7831439e0050e7801b393c080e7601ab93c648e7461c397126ae5c4963970c6ce5c18e39bcc62e5c3153971268e6c310397066ae5c01439a4628e5c01b397006ae5c31a3990638e64015397003ce5c008b970050e5f,
0x3183a7de88e4f620b93d870e4f4a1393cc50e9a49eb93d26ce4f3143a5d278e9649ab93d880e94496393cc82e4f4a03a44c6ce4f3203a3cc6ae4f19a3a34c40e4f1a1393c682e4f4a03a20c50e8819b393cc68e86195393c63ae4f19a3a04650e810083a04634e4f,
0x153adc650ebe00f3adc022eb70143ae8038eba0073adc060eb80043adc050eaf0203ad0038eb40093abc080eb10143ac4022eaf0043abc080da66203a95280ea531a3aac650ea500e3aa4080ea549a3a98c68ea60143a9406cda61a03a88080ea201ab698668ea0,
0x83b7c634eaf19e3b74628eaf01a3b6c084eaf020babd280ed63143b58050ed601b3abc038ed40153abc052eaf1923b45870eb749abadd258eb731b3adc638ecc318badcc54eb7314badd268ec83103adc66aeb70143b14628eb701b3adc06aeb731a3b00638ec0,
0x3143bf8050efe0143bf4084da619a3be4050efa0263be4082da63183bdde88eaf620babd870eaf4a13abcc50ef249ebabd26ceaf6203bbd258eaf320babcc54eaf314babc668eea3103abc684eaf1a0babd280ee53143b9466ceaf1953abc63aeaf19a3b7c650edf,
0x1943c78020f1e18d3c60678f1c18a3c60c68f1900e3c64054f1819a3698698f151943c5463cda61a63c44680f1119a3c4463ada618a3698680f090203c24068f0c01a3c24068f0a0143c2409cda61a03c18668f06026b699898efd49a3bf4668efd01a3bf5280efe,
0x1a03cfc66ada619a3cf4c60f3c7a23c61882f1861c3c61284f183143cdd27af1849b3c60c50f3449e3ccd26af186203cc5258f18320bc61280f2e31b3c60c80f2c31abc60668f2a3103c60684f181a0bc61280f253143c9466cf1831a3c8c654f1818ebc60668f1e,
0x49ebd1926cf466203d75258f46320bd18c54f46314bd18668f583103d18684f461a0bd19280f533143d4c66cf461953d1863af4619a3d34650f4d0083d34634f4619e3d2c628f464a03d1cc50f470143d1c06cf461a03699880f414a03d04c68f421943d0466cda6,
0x3203dfd258da63273698c9ada66263de9268f7a3213699280f7831b3698c52da63203dc8c68f7218e3dc8038f723133698c90f703103698680f6e1a7369869ada66263da5268f6919a3da4684da61a63d9c682da63183d95e88f46620bd19870f464a13d18c50f60,
0x4a03e7cc50f9b4a03e74680f9b19a3e6c638f9a1e78000c80f9849e3e5e4a0da67a6b699e88da66273699898f9149a3e45892da66213699268f8e6243e35882da67a63e2d870da64a6b699898f8749a3e1d284da64a63e15282da64a03e0d26cda64a03e0526ada6,
0x19a3efc698fad1a03ef4680fad3263ee0680fba1a03ee0668fb818e3eb4680fae19a3eb8050fb40203eb8068fb201a3eb8068faf0143ebc020fae0143eb47ae0007ac3e69898faa49a3e69898fa83263e68c80f9a6263e90668fa41a63e68680fa21a03e69898f9b,
0xe3f7c084fc64a03f60c50fd80143f60c68fd918e3f64038fd801b3f18650fd400e3f54098fd400ebf18c50fcf18e3f44098fcf00e3f3c032fc60263f30038fcc0093f18098fc900e3f24022fc600e3f1c010fc61ec80012b0fad3263f0cc98fad3203eb4c98fbf,
0x19b3fe066aff831a3ff4654ff819a3fec652ff818f3fe0628ff81943f18698ff51943fd463afc63143fc0698ff01943fc0020ff018cbf18628fc61a03fa8080fea01a3fac038fea0273f18650fe8026bf19898fdf49a3f7cc68fdf01a3f7d280fe03143f80650fe0,
0x314bf18c40fc61a0407469cfc61a6bf1989901949a4064684fc64a0405c66cfc618e4054654fc6194bf19e88ff8620bfe1870ff84a13fe126cff849abfe1258ff84a04028c5100a31b3fe0c690083153fe0c40ff831a4014684ff8194400802100219f3fe0c51000,
0x6213f19882fc661c3f1989903b49a40ed284fc64a0bf1928103849b3f1928103649abf19258fc64a040ccc9cfc631a40bc63902f00e40bcc94fc649a40b0c6902c3213f18c82fc64a040a0c5102831b3f18c8102631abf18c8102331a408cc54fc63204080c69020,
0x8417c06905e00841747bc00031a41446990511a041446510581944144c5105218e415468105218e414c66905219241447ba00031a41146990451a0411465104c1944114c5104618e412468104618e411c66904619241147b60009283f19e9afc67a23f1989cfc6,
0x1a041dc66907701441f408107701a41ec06907701a41e005107800841dc0510761f380012b105d3144174c9907118e41c469905d18e41bc68105d32641a863906a00841ac06906a0264174639066008419c0810660204174c9905e18e4178681061008418408105e,
0x194427403909e026427403b08f314426063909a026426003909800cc23c09909500e425402508f0264248039092008c23c039090004423c7d20004ac41d8c9908c32641d8c8107632642206690881a641d86810861a041d8c990811a0420c68108119a4204639076,
0x1a642f86510be18ec23cc510b91a642e46510b900842e463308f18a423c6810b302042cc0690b400e42cc09d08f19442c409b08f62642a12690a831a42a00690a84a042a4c510a919442a40390a8021423d2810a131442840510a131a42886390a200e428406d08f,
0x19b423c6390de195423c65308f7a243058830c161c43052850c149b430526b0c149643052810d3314434cc6d0c131a4344c550c13104304c690ce1a143046510cb008432c67d0c1314432466d0c119ac304c690c619543046690c4194c30463d0c118a430465108f,
0x4a043fd26b08f496423d2810fc327423cc690f818e43e00390f8325423d2690f531a43d4c8508f320c23d2810f131443c4c6d08f32043bcc6b08f32043b0c690ec315423cc810e931a43a4c5308f310423c6810e61a7423c69b08f62643892690e21a1423d2810e0,
0x314446c63911e1a0446c63911c19a446c64911a1f68000c6910e1a6443868110e194445465110e314443c6391121a0443c63911019a443c64910e1f580024a108f7a6c23de8908f627423d88508f620c23d87108f62644112691044a1423d28308f4a0440526d08f,
0x2044fc7f20004ac4498c5112632644e863913a1a644986391381a04498c9913318e44cc02113401a44cc09912618e44bc02113002044bc081126326449c6391271a044a802112a020449c02112801a449c0211261f70000c6911a1a6446868111a194448465111a,
0x92c44fde991541a04554639155008455463115431444fc6391521a644fc6391501a044fde9914c620453463914c19a44fc6391460084524069146008451c05114602644fc639140008450c0811400084504051140
]
def linkIndex : Array Nat := #[
0x17050158601541014c20148101402013c10134201244012400120101200011c10108501041010400100100f8200f4100f4000f0100e8200cc700c4200c0100b8200b4100b4000b0100a82009c300027,
0x2c4102c4002c0102c0002bc102a8502a4102a0102a0002a00029820298002884028410280102800027c10270301d6701c8301c0201bc101b4201ac201a8101a8001a41019440190101900018c101842,
0x398003902038c103881037c3037c00378103741037400368303506034820340203400033820324503201031c1031810318003180030c3030c00308102f4502f0102f0002e8202d8402cc302c8102c80,
0x4a01049c1049c004981048c3046c804681045c30458104502044c104442044400440104400043c104303041c5041030404303f8303e0603dc103d8103cc303c0303b8203b4103b0103a4303a4003983,
0x5800057c1057810574105701056c105681056800568005680056800558405406052c505185050c304f8504f4104e8304e4104e0104e0004dc104d0304cc104c8104c8004c4104b8304b4104b0104a43,
0x68810688006880067c30670306700066820668006680066410664006640065c2065c0065c0065c0065c0065420618f06180060c3060c006042060400604005f8305f8005f8005f8005f8005ec30581b,
0x74c107385072c30728107280072410724007201070c5070030700006fc106fc006f8106f8006f4106e0506e0006d0406cc106c8106c8006c0206b8206b8006b0206b0006a4306a0106a0006943068c2,
0x8641085c20858108580084c308442084010840008400083430828308280082020820008143081400814008140081400808307a98079c30798107845077c2077c0077420774007605075430750107500,
0x9a01099c109942099010990009843097c2097810978009780096c3096c0096c0096c0096030901808fc108e8508e0208cc508c8108c4108b0508ac108a8108a4108a01088c50878508780086c308681,
0xadc10adc00ad420ac830ac410ac010ac000abc10ab030a9c50a9810a8060a7820a6c30a6810a5c30a5030a4c10a3c40a3810a2450a1830a1410a00509ec509e0309dc109d8109c4509b0509b0009a43,
0xbc420bc010bb820bb020bb000bac10ba030b9c10b9c00b9810b9020b7c50b7030b6c10b6030b5c10b5030b4c10b4c00b4420b3830b3410b3010b3000b2c10b2030b0c50b0030afc10af030aec10ae03,
0xcfc10cf420cf010cf000cec10ce420ce400ce010cd040cc430cc400cc010cc000cbc10cbc00cb810ca840c9c30c9c00c9810c9800c9410c9400c9010c8040c7c10c7c00c7810c7020be240bd040bcc1,
0xdd410dd400dd010dd000dd000dd000dd000dd000dcc10dcc00dcc00dcc00dcc00dcc00dc030d84f0d8400d8400d8010d8000d7c10d7c00d7810d7410d7010d7000d6c10d6030d6000d5c10d0d40d003,
0xe9440e9400e9010e8c10e8c00e8810e8020e6c50e6030e5c10e5420e4440e4010e4000e3820e3800e3410e2830e1c30e0c40e0810e0410e0010dfc10df810dec30de810de800de800ddc30dd810dd80,
0xfcc00fc810fc800fc410fc400fc400f8ce0f8c00f8c00f8810f3940f2c30f2810f1c30f1810f0c30f0810f0800f0020ef430ee050edc10ed420ed010ecc10ec810eb840eb020eb000eb000ea820ea41,
0x10f8310f0210ec110e8110e4110e0110cc51059d1050210482103c3103421028310241101c2101421008310041100010ff820ff410fe830fe410fe400fe400fd830fd410fd400fd010fd000fcc10fcc0,
0x11e4211e0111e0011d4311cc211c4211bc211a4611a401194411940118c2117c4117c01174211644115c211581115411154011444114401138311302112821120211200111c111181111411104411040,
0x130c01308112f0612e0412e0012dc112dc012d8112d4112d4012d0112d0012cc112b4612a8312a021298212902128c11274612701126041250412404123431230112243121c21214211fc611fc011ec4,
0x13e4213d8313d0213cc113c4213b8313b4113b0113a43139831398013941138c2137c4137811378013741136c2136811368013641135c213485132c7131c4131c01318113180131411310113100130c1,
0x15341152c2152031514315101150431500114f4314f0114ec114e0314dc114d8114d8014d4114c8314b061480c147821470214604144c51448114402143041418614102140c11404213f8313f0213ec1,
0x16543163c6162c416242161441610116100160c1160421600115f4315dc615c8515bc315a4615a0115a00159c1159421590115900158c1158421580115743157011570015682155c3153c81538115380,
0x17f4717d0917b8617949178c217881178021774317644175c217503173c5172c4171461704416fc216ec416d4616c4416bc216b0316ac116a4216a0116a00169c1169421680516704166c11664216601,
0x19a8019a41199c21906618f4418e4418d8318c4518bc218b4218b0118a8218984189021888218841187c2186c418642185c218581184c3184811844118440184011834318205181c1181c01818118102,
0x1a5821a5411a5401a5011a4821a4801a4411a3441a2831a2411a1c21a1811a1801a1411a0c21a0c01a08119f8419f8019f0219e0419dc119d4219d0119d0019cc119c4219c4019c0119bc119ac419a81,
0x1b7001b6c11b6811b6801b6801b6801b6801b6801b5c31b1d01b1c01b1811b1411b1401b1011b0431b0011af821af411af401aec21ae421ae011adc11adc01ad811acc31acc01ac811a7161a6431a601,
0x1c2431c2401c2011c1041c0041bfc11bf421be051bdc11bd031bcc11bc811bc021bbc11bb031ba431ba011ba001ba001b9431b9401b8831b8411b8401b8011b8001b7c11b7c01b7421b7401b7401b701,
0x1d1831d1411d0831d0411cf831cf411cf401cec21ce031ccc51cc811cc021cb821cb021cac11ca031ca001c9c11c9811c9411c9401c9011c8431c7051c6041c5821c4c31c3851c3411c3011c3001c300,
0x1e2411e1c21e1811e1411e0831dfc31df811df801df801dec31dec01de031ddc11ddc01dd811dd801dd411dd401dd011dd001dd001dcc11dc811dc801dc801d8cf1d8c01d8811d8801d8411d7c21d256,
0x1f9c21f8c41f8c01f8811f8411f8011f7041f7001f6431f5c21f5811f5411f5011f4c11f3851ec1e1eb821eb021ea821ea411e9831e8451e7831e6841e6411e6401e5c21e5031e4431e4011e3821e284,
0x2098020884208022078220606205c1205c02050320482204022038220206202002010420100200821ff841ff801ff021fe041fe001fd431fc831fc801fc801fc801fbc31fbc01fb811fb801fac31fa42,
0x21bc121a4621944219402190121900218c121881218802184121840218012168621641215442144421401213c1213812128421241211c2211812104520f4420e8320d0620cc120c0320b8220b0220986,
0x229c222942229012288222784227022268222641225c2224c422442223c222381222c3222c022281222412220122200221c12210321fc521e0721d0421d0021cc121cc021c8121c4121c4021c0121c00,
0x242c1242c02428124202240c524081240802404123fc223627235822354123444234012340023343232442320123200231c1231422310123100230c12304222f0522e0422d0422c4322b0522ac122a42,
0x254412538325341253402530125300252432524025201251c124c1724b4324b0124a4324a4024a01249c1249422490124900248c1248422470524643245c2244c42448124402243c1243c02438124302,
0x25f4125f0125f0025ec125e8125e8025e8025e8025e8025e4125e4025e4025e4025d8325951259402590125900258c125842258012574325701256c1256c0256c0256422558325541255402550125482,
0x26a04269c1269812698026980269022684326705266822664126583265802654126444264012638226302262c126242261c22618126102260c1260c0260c026042260012600025fc125fc025f8125f80,
0x279c0279812798027941278c227881277c327781277412774027740276c227603275c12754227501274432740127400273c1273c02730327300272c12728126cd726c4226bc226b8126b4126b0126b00,
0x28405283c128342282c22828128202281c128142281012810028100280822804128040280012800027fc127fc027f8127f4127f4027f0127f0027f0027f0027f0027ec127ec027ec027ec027e03279d1,
0x295c229503295002944329287292412920129200291432904428f4428f0128f0028e4328e0128d8228c8428bc328ac428a8128a4128a4028a4028944289012888228745286c228681285842858028541,
0x2b5002b4432b4402b3832b1c72aa1f2aa002a9432a8832a8022a7042a5c52a4c42a3462a2c22a2422a2012a1c12a0c429f8529f0229e8229e4129e0129d0429bc529b0329a4329887297c32978129645,
0x2c6c22c5852c5022c4042c3432c3402c3012c3002c2c12be912be412bd442bc442bc402bbc22bbc02bb422bac22bac02bac02ba032ba002ba002b9432b9012b9002b8432b7442b6832b5c32b5c02b503,
0x2d6032d5c12d4c42d4032d3822d3412d2052d1c12d1c02d0c42d0c02d0032cfc12cf812ce842cdc32cd422cd012cd002cc822cb452cb012cb002ca042c9c12c9812c9802c9022c7c52c7812c7412c740,
0x2ec402ec012eb042e9c52e9812e9802e8c32e8c02e8812e8802e8412e7442e7012e7002e6432e6402e6012e6002e5c12e4c42e4032e2c52e1c42e1812e1022e0c12e0422da972da022d8862d7062d6c1,
0x30342301c630181301413010130100301003010030043300402ff052fe822fe022fe002fd822fd802fd022fd002fd002fc822fb452f02d2ef822ef412ee832ee022edc12ed422ed012ed002ec822ec41,
0x3104330e4830dc230d4230cc230cc030cc030c0330c0030c0030b4330b4030b4030ac23094630901308c1308c0308c030803306c530603305433054030540304c2304c03044230440303c2303c0303c0,
0x320c03208131f8431dc731cc431bc431b8131a8431a4131944318c231842317053168231602316003158231580315023150031500314823134531301312c1312c031281311c331181311413114031101,
0x32f8332f4132f0132ec132e8132d4532d0132cc132c8132c4132c4032c4032c4032b8332a453284832783326c332681325843254132483324413240132304322c132281321c3321813214132140320c2,
0x33fc033f0333f0033f0033e4333e4033e4033d8333d8033d8033d8033cc333b0733a433398333980338c3338c03380333800338003374333587334c33340333343332833324133201331c13308533041,
0x351c03514235140350c2350c0350c03508135041350403504034fc234fc034fc034fc034f8134b5134b4034b4034ac234ac034ac034ac034ac034a033429e342803428034202341433408333fc333fc0,
0x35ec135ec035dc435d0335d0035c4335c4035b8335b0235a8235a0235a0035a0035904359003584335840358013580035800357c1357c0357813578035780357803578035702352d13528135280351c3,
0x36d8236d8036d0236d0036b8636ac336a4236a4036a0136a0036982369803690236786366c3366423664036601366003660036582365803658036502363863630236204361c1361423604435f4435f01,
0x38002380003800037f0437f0037e4337e4037e0137e0037e0037dc137dc037dc037dc037dc037d423795037901379003784337840377c2377c0377813774137740377013764336f1d36e8236e0236e00,
0x3970239700396c139681396413964039640395c2394c438d9d38cc338c4238b8338b8038b8038ac338946388c23884238705386823858438541384c2384033834338301382c138203381823810238082,
0x3a6433a6403a5c23a4463a3c23a3033a2c13a2423a1833a1413a0c23a04239fc239f4239ec239ec039ec039dc439d0339c8239c8039c4139c4039c4039c0139bc139bc039bc039bc039b813979039780,
0x3c0423bf833bec33be813be413bd833bd023bc823bc803bbc33bb813bb413ba833b35d3b2c23b2423b0c63b0423b0403afc23af423adc63ad423acc23ab853ab023aa823a9c33a9c03a9c03a8c43a707,
0x3db863da453d9c23d9423d7873d7023d5863d5023d4433d4013d3823d2c33d2813d2023d1823d1023d1003d1003d0043cfc13cf813cf413ce443c71d3c6433c5c23c4463c3c23c2853c2023c1043c0c1,
0x40740407404074040701406c1406c0406c0406c040642406404060140600402cd402c03fd173eef93ed853ebc73eb033e9c53e8073e6473e5833e4c33e4813e3063e1863e1413e0053dfc13de463dd05,
0x40fc140f8140f4140e8340e4140e0140dc140d0340c4340c0140bc140b8140ac340a8140a41409c2409c0409814098040980409804094140901408434080140782407804078040780407804078040741,
0x420c04208142080420804204142040420014200041c4f41c0141c0041c0041c0041bc141ac441ac041ac041a42419834198041941419404190141900418c1417c44115a4110141100410c1410c041003,
0x4298242941429014280442782427414268342641425c242581425804258042541424834248042441424404240142343422c2422c042281422804228042202421c1421c0421c0421424210142100420c1,
0x43a8143a8043a4143a4043a4043a0143a00439c1439c04364e436404364043640435834358043541435404350143500435004350043443434404340142d9a42d8042c8442c4142c0142b0442a0442a00,
0x44242442014418244141440c2440c04404244040440014400043fc143f0343f0043ec143e8143e8043e8043e0243d0443d0043c8243c8043c4143c0143c0043b8243b4143b4043b4043b0143ac143ac0,
0x4514145101450434500144e4744e0144d8244c8444c8044c8044c4144b8344b0244ac144a4244a4044a01449c144942448054480044704446c14468144584444844448044441443c2443c044381442c3,
0x45f4445ec245dc445dc045d8145d4145d4045d0145c8245c4145bc245b8145b8045b4145ac24594645901458c14588145880458804588045784456064550445404453c145381452c3452814524145183,
0x47280471c34714247140470c24708147080470804708046f4546f4046f4046f4046f4046e4446e4046e0146e0046e0046e0046e0046e0046e0046e0046c4746c4046c01468104680046800467824605d,
0x47dc147d0347c8247c4147bc247b8147b8047b4147b4047b4047ac247a8147a8047a80479c3479c0479c0479c04760f4760047600475c147503475004750047500474c14740347382472c34728147280,
0x48c0148b4348b4048a4448a01489434890148900489004884348801488004841048400483824838048380482c3482c0482c048242481c2481424810148100481004804347ec647ec047ec047e4247e01,
0x4a3014a3004a2c14a1854a0c34a0424a0014a0004a00049f8249e0649d0449b8649ac349a42499c24984649744496c249585494c3494814944149401493c14900f48fc148f4248ec248e8148d0648c43,
0x4b6c74b6c04b6424b6404b6404b5c24b5c04b5c04b5c04b5c04b5c04b5c04b5c04b5c04b3894b3804b3804b2844b2804b2804b2024ad534ad404ad404ad404ac834a4a04a3c34a3c04a3814a3804a341,
0x4c1804c1804c1804c1414c0444c0404c0404c0404c0404c0014bf044be824be414bdc24bd034bc824bc024bc004bc004bc004ba474ba404ba404b9834b9804b9024b8824b8804b8804b8804b8804b880,
0x4cec04cec04ce814ce804ce414cd444cd014ccc14cc814cb844cb804cb804ca844ca414ca404ca404ca404ca014c9c14c9814c9414c9014c9004c8824c8804c8804c4514c4014c3c14c3814c3024c186,
0x4df414df014de044dd044dcc14dc424dbc24db814db414db404db014db004d6924d6024d5c14d4464d4404d4404d3444d3404d3404d2834d2414d2404d2404d2404d2014d0c54d0814d0804cf454cec2,
0x4fac14fac04fac04fa424f9054f6c94f5c44f4c44f3854f2454f1054f0044efc14ef814ef414ef404eb114eac14ea814e9454e9014e8044e6c54e6814e6414e5c24e5814e5414e5014e0d14e0814df84,
0x5104150fc250f4250f0150f0050e8250e4150e4050e4050d8350d8050d4150d4050d01509cd509c05035a502445018350084500024ff044fec14fe034fdc14fdc04fd814fd804fd024fbc54fb424fb01,
0x52783527415274052701526825268052641526405264052640525835258052541525405218f5218051a9c51a02518c5517c451742516c251585514c3514425138351341512835124151240511c251085,
0x531c153181531805318053102530c1530c05308153080530415304052cce52cc052c8152c4152b0552ac152a0352a0052a00529825298052941529405294052901528c15288152880528805288052841,
0x541425404453fc253f4253f0153e8253e0253cc553bc453b8153b4153a835394553901538435378353741536c25358553580534c3534425338353341532c253281532805328053241532015320053200,
0x54f0054e0454e0054e0054d8254d8054d8054d8054d0254c8254c8054c8054c8054c8054c8054bc354b8154b8054b0254b0054ac154ac054a815451654482544805448054441543055428254241541c2,
0x5670156700567005670056547565405615056140561405614056083560805608056041560405604056040560405600155fc155fc055c0f55b43551e6551c05518155141551015510054f8654f0254f00,
0x576c457642576405764057640576405740957400574005734357340572c25724257240572405724057240570485704056fc256b1356b0056b0056b0056a4356a40569c2569425688356841567c256742,
0x58780586c35864258640585c2581d0581c0581c0581c05818158045580405800157f8257f8057f4157f0157f0057ec157e4257b0d57b0057a8257a8057a8057a80579c3579c0579c05790357882577c3,
0x59c4059c4059c405990d598825988059880598025980059800594cd5948159402593c15928559202590475904058f8358f0258e8258e8058e8058e0258e0058dc158d4258d4058cc258852587c258781,
0x5b5815b5805b5805b4c35b3c45b3815b3805b3025b2435ac585ac015ab825aac35aa815aa805aa415a70d5a5865a5025a4825a44159fd259fc059f8159f4159e4459e4059e0159e0059e0059c4759c40,
0x5c5005c4825c4805c4805c4025c3c15c3815c2845c2415c2015c1435c1405c1015c1005ba9a5ba805b9c35b9c05b9815b8c35b8035b8005b8005b8005b7435b7405b6c25b6c05b6c05b6425b6015b5c1,
0x5d7025d6c15d5855d4c35d4c05d4425d4015d3435d3405d2c25d2c05d2425d2405d2015cb1c5cac15ca815ca415ca015c8c55c8815c8805c7c35c7c05c7815c6c35c6035c6005c5c15c5c05c5c05c503,
0x5f1805f0c35f0815f0805f0805f0415ef835e7df5e7815e7415e7015e6c15e5855e4845e3065e2435e1055e0825e0415e0015df045de825de415dd445dc835dc415dc405dc015dc005db825d7cf5d781,
0x60601601d1601816014160044600015ff045fe045fdc15fd815fd415fd405fd015fd005fc825f8515f8015f7435f7405f7405f6835f6415f6015f5045f4825f4025f3c15f2855f2805f2805f1845f180,
0x623016230061d1861cc161bc461b0361ac161a81619c361942619016184361801617826174161740611d6611426104460f0560ec160e0360bc960b0360a82609c360903607c5606c4606816068060641,
0x634c0634c0634426334463340632c2632c0632c063242631c2631c063181631806314162bd662b4262a0562a006294362901628c1628036274362701626c1626816258462502624c162403623c162342,
0x650c6650426500164fc164e8564dc364d8164d4164d4064cc2648d06488164880648026415b6410164043640406400163fc163fc063f0363ec163ec063ec063ec063b4e63b4063b4063ac2634d8634c0,
0x6708166f8466f8066f0266ec166dc466cc466c8166c4166c0166c0066b8266751667016664366640666406658365e1e65dc165d4265d0165d0065d0065c4365c4065bc2655d865542654c26530765243,
0x68c8268b8468b4168ac268a4268a0168982688c36831768282680c7680426804067fc267f8167f4167f4067ec267d4667c8367c0267a0867943677c6676c4676816764167601676006758267112670c1,
0x6afc56aec46adc46ad816ad416ad016ac046abc16ab426aa446a9446a8c26a8426a70569f5f69e4469dc269d4269d0169bc569ac4699c469942698c2697856905d6900168fc168f8168f0268d4768d01,
0x6d0c16d0426cfc26cf426cdc66cd816cd026ccc16cc816ca496ca016c9c16c9816c9416c3976c2456c2016c1c16c0c46c0816c0416c0406bfc26b9996b9026b8436b7836b7026b5476b4056b14b6b101,
0x6f7c06f7816f7806f7416f7406f7016f7006f5c56f5816f5806f5416f5406f4836f4806f4806f4806f3c36e8ec6e8426e7836e6456e5c26e5816e5026df576dcca6dbc46dac46da036d9c16d8c46d11f,
0x704407044070440703447018770102700827000270000700006ff436ff406ff406fe836fe806fe806fe026fc866fc026fc006fbc16fbc06fb816fb806fa846fa416fa016fa006fa006f9826f8846f7c3,
0x70f4070e4470e0170dc170dc070dc070d4270c8370c0270bc170bc070b8170b8070b4170b4070b01709c5709817094170901707c570742706c270642705c2705c0705c0705c0704c4704c07044270440,
0x71c4071bc271bc071bc071bc071bc071bc071b4271519714437144071401713c1713c071381713807134171205712007120071200711437114071140711407110171004710007100070f4370f4070f40,
0x726407260172600725c172446723c272381723807234172340722c2721857210272100720c171fc471fc071f0371f0071f0071e8271e0271e0071e0071d8271d8071d8071d4171d0171d0071d0071c43,
0x733807334173205732007318273180731807310273100730c1730c0730c07308173041730407304072f8372f0272f0072f0072f0072f0072f0072f0072e43728197270472700726c1726c07268172641,
0x7458374580744c3744c07448174480743c37430374300742c1742c0742c0742037420074182741807418073a9c73a0273a00739c1738c4738427374473701736c1736817368073680735c37344673383,
0x76683766807668076680765c375aec75a03758867584175783756c375546753c675381752c37524275201750c57500374fc174ec474ec074e0374d8274c8474b8474b0274a8274906748827474574644,
0x771407708377080770807700276e8676e0276e0076dc176dc076d8176d8076c8476c4176c0176c0076c0076b8276a84769c3769c0769817698076941769407690176900767c576781767807674176740,
0x77d8077d4177d4077d0177bc577b8177b4177b01779c577942778c277842777c2777c0777c0777c0776c4776c07764277640776407764077640775447738777302772827720277200772007714377140,
0x785c1785c078581785807854178405784007840078400783437834078340783407830178204782007820078143781407814078140780447800177fc177fc077fc077f4277e8377e0277dc177dc077d81,
0x7930279300792c1791c4791c07910379100791007908279002790007900078f8278f8078f8078f4178f0178f0078f0078e4378e4078dc278dc078dc078dc078dc078dc078d4278719786437864078601,
0x7a2817a2417a2407a2407a1837a1027a1007a1007a1007a1007a1007a1007a04379a197990479900798c1798c07988179841798407980179800797c179646795c279581795807954179540794c279385,
0x7b4037b4007b3827b3807b3807ac9c7ac027ac007abc17aac47aa427a9447a9017a8c17a8817a8807a8807a7c37a6467a5837a5807a5417a4057a4007a3827a3807a3807a3027a3007a2c17a2c07a2c0,
0x7c5c67c5817c4c37c4427c4017c2c57c2037c1c17c0c47c0c07c0037bf827be847bd847bd027bc827bb067ba827b9457b8447b7837b7807b6c37b6c07b6817b6807b5c37b5037b5007b4c17b4c07b4c0,
0x7e8017e8007e7c17e7c07e7c07e7c07e7c07e7427e7407e7017e7007e7007e7007e6827e6807e6417e1937e1807e1807e1807e0c37d8e07d8c07d8c07d8427ccee7cc037ca867ca417c9837c8c37c746,
0x7f4007f4007f3827f3417f3407f3407f3407f2c27f2c07f2817edd37ed427ed407ed407ed017ec047ec007eb827eb417eac27eac07ea817ea027e9c17e9c07e9817e9027e8c17e8817e8807e8417e840,
0x7fd837fcc37fc427fbc27fb427fa057f9827f8c37f8427f8407f8407f8017f7047f7007f6437f6017f5c17f5817f5807f5807f5417f4c27f4817f4807f4417f4407f4407f4407f4407f4017f4007f400,
0x80ec380e0380d0480cc180c4280c4080b8380a45809448090180882807458070180682805c38058180580804c380481803c3803c08034280340802c28024280183800c3800037ffc17ff817fe847fe41,
0x81b4081ac281ac081a42818c68180381782817808174181740816c2816c0816428164081640815c281446813838130281300812c1812c0812c0812428124081240811c2811c0811c08114280fc680f81,
0x83042830408300182bd182b4282b4082b4082b0182a0482a0082a00829828298082980828c3828c08215e8208381fc381fc081fc081f4281f4081f4081ec281ec081d4681c8381bc381bc081bc081b42,
0x836c3836c083642835c2835c0835c0835818348483480833c38338183341833018330083300832c1832428320183200831c1831c0831c0831818318083180831808318083102830c1830c0830c0830c0,
0x849c3848c4848818480284743846448458384541844c2843c4843818430284243842018418284141840c28404283f8383ec383e0383dc183d8183c8483c4183b8383ac383a42839c2839428380583782,
0x86200861c1861c0861c0861c086142861408610185cd185cc085cc085c4285c4085c4085b8385b808541e853048528285241851838514185044850408504084f8384dc784d4284cc284b8584b4184a83,
0x86a8586a028694386940868c28684286840868408680186704866c1865c48654286501864c186481864808648086441863c2863818630286300862c1862c0862c0862818628086280862808628086202,
0x87fc187ec487d0787c4387c4087bc287a4687983878c387803877c1877428768387584874c3874818740287382873418730187282871c387103870438700186fc186ec486e0386d4386cc286c4286bc2,
0x899c289885898028974389740897018960488e9e88dc388d0388b8688b0288a8288a028888688802887438874088740886c2886c088642884c688442883c2882858820288182880c3880038800088000,
0x8ac058abc18ab038aa438a9448a9018a8828a7c38a6c48a6038a5c18a5428a4448a4018a3828a2c38a2818a2028a1c18a1428a0c28a00389f4389e8389e4189e0189d0489cc189c0389b4389ac289a42,
0x8c6438c6018c5828c5028c4c18c4818c4028c3438c2838c1c38c1818c1418c0448bf838bec38be428bdc28bd428bc058bb828bac38bac08bac08ba818b9848b21e8b1048b0828b0418af838adc78ad42,
0x8e9868e7c78e6078e5438e4838e2c78e2038e0868dec78dd858dc458db058d9c58d7898d6458d4c68d4038d2868d1458d0c28d0428cf838cdc78cd428cbc68cb038ca438c9838c9418c8c28c8038c704,
0x90a0190a00909c1909c0908c49070790643904c69034690187900c38ff858ff418fdc68fbc88fa078f9438f8448f6488f5838f4848f3068f2438f2018f0c58f0038eec58ee818ed848ed418ec448eb05,
0x91804917c191703916c1916c09164291601915049148291402914009138291380913029130091300912829114590f8790e8490e4190dc290d8190cc390c4290c0190c0090b4390b4090ac290a4290a40,
0x92c4592c0192bc192b8192b8092b8092b0292a04929c1929c092981928c39288192880928419284092783927809278092702927009270092682926809264191c6891b8391b4191a44919839194191901,
0x93a8193a8093a4193a4093a0193a0093a009339a9338093380932c3932c0932c09328193280931849318093141931409314093101930439300192f4392f0192ec192e8192e4192e4092e4092e4092d83,
0x943c1943c094342942c29428194241941449410194043940409400193f8293f8093f0293f0093ec193e0393d4393d4093d4093d4093c8393c8093c0293c0093c0093b8293b8093b8093b0293b0093ac1,
0x9500594fc194f8194f4194e0594d8294d4194c4494c4094bc294bc094b8194a8494a4194a4094a0194904948c1948c094803947439470194700946439460194543945409454094483944809448094402,
0x95ec195dc495c0795b8295b8095b8095b8095b4195ac295ac095a8195a8095a419598395845957c2957c0957c0957c0957819570295700956c1956c095681955c3954859544195344953019528295145,
0x96d4296d4096cc296cc096c4296c4096c4096bc296a85968c796803966c596681966029650496482963c3963819630296300962c1961c4961429614096101960439600195f8295f8095f8095f0295f00,
0x98300982c198203981c1981c09818198180980c3980c0980c098042980409804097fc297fc097f81975a8974c39748197384972c39728197241971449710197043970019700096f8296f4196e4496dc2,
0x98cc098c0398c0098c0098bc198bc098ac498ac098a8198a8098a8098a419898398941988839884198801987c198781987809878098780986c3985859854198501984c1984c0984c0984429834498301,
0x9998099941998c2998c09984299840998019974399683996809968099680995c3995c0995429954099540994c2994c0994c0994429944099401993c1993c0993819938099341993409934098cda98cc0,
0x9a5029a5009a4c19a3c49a3819a3809a3419a2449a2019a2009a1439a0839a0419a04099f8399f4199e8399e8099e8099dc399dc099dc099d4299d0199d0099c8299c0299bc199b8199a8499a4199983,
0x9b4009b3c19b3c09b3819b2c39b1859b1029b1009b1009b1009b0c19b0429b0409b0019b0009afc19af039adc59ad819ac849ac419abc29aa859a9459a9019a8c19a8819a7459a6c29a6819a5849a580,
0x9c2079c1439c0059bfc19bf429be449bdc29bd039bcc19bc429bc409bc019bb049ba829ba809ba419b9839b9419b8c29b8c09b8c09b8429b8409b8019b7049b5479b4c29b4c09b4c09b4c09b4819b402,
0x9cd829cd419cd409cd409cd409cc839cac79ca819ca029c9c19c9429c9019c9009c8439c7449c6c29c6c09c6819c6809c6419c5839c5029c5009c4c19c4c09c4819c3c3
]
def linkData : Array Nat := #[
0x8280f760883db7e28f65f583d77cc8f3db4a3ce65c8f3579a3cb3878f24ad23c72ad8ef8aa63bd2a58eec82a3b92028edc7d037e1ee8df47a437b16d8de457c3771368bfc48e2fe11e0bf44622fb0b08be42a62f70a207bc26a1df016073c03c1bf00405fc0000ff,
0x824d001c010005804001662800624d001401000eb10003695800c996002e3580088c7001a058004813000c31c002010000603400324d0004040001804000662800224d0004010003b10000a31c000813227c3f98928fba2323ed8868fae11c3e983a8f9e0b83de,
0x1525000509340118c7003e05800e253003464c00c0d3002c31c008013001804000a8c7003893400a0c7002634000d24d002434c0098d000309340090d3002a6400098d0001e04000580d002a62800998a002c93400a193002434c0070130014040007804001e628,
0x4e8c5012404e03c80f80da03602a00a809e029023007808401d01c804806401101680200529340138c7004404c014a4d004c31c0128c700529340120c7004a628010810004a62801298a004e93401318d0048628010013004201001098a00449340100040056c40,
0x1780d0062340018010005c01009a4940266f4e0993d34262f44097b13825cc4d0963108254c41094b0e024e94e09324d424a92c091193824264d087993021a64108598a8210629083988020634e0810d341d434c0738d041c432a06e8ca41ac31e0670c7413e31c,
0x260ca009204c023804008801c022010006a0100228d3006e31c02180a006601001d810007e03401e807007634001f8d0007a34001d8d0008264c020013007c04001e00a007401c01b007006a01c01b0d0006a01001c193006e31c01a00a006601c01780d005e034,
0x2d80400b202802c0c900b463002b81000ac010034a4f00ca34c0320c700be04c02e80700aa0100288d0006c0100288d000880100288d0006a01002999300a434c0280c7008601c01a00400900400258100094040024010009603402500700903400270d3009a340,
0x3380d00b601003619000cc3400358c700c204003500700b401002c80a00b20280340cd00b003403380400cc63002b81000bc01003001000ac01c02c80a00b20280318cd00b003403100400c263002b81000c001002f01000ac01c02c80a00b202802e0cd00b0034,
0x46013010e03404100a00fe01c03d00400e401003b0d000e804003880400e003403b18d00de04003800d00e863403781000e00340380ca00e464003898d00de04003c25300ee94003a8d300e604c03700400d033403180d00b80100340cd00c403402d80400c6334,
0x4180700f601003e00d010234003e810011a01004480d011203404480d0116340045010011001004200d010803404200d010c340042810010601003e00d00f80340408d0010004003d80400f803403e00d00f803403f0d000fa04003d804012264c0480d3011c31c,
0x4f0d0012e01004b004012a01004a010012804004ba4d012c63404a8cd012803404e310013694004d190013234004c01001260100478d0010204004580a010c01c03f004011e34003e8100114028042807010001003e00d011201c042004011e3400468100110028,
0x530cd01420100518100144034050807019af440663108196c4106530e0190942063a50418a936061a4d418492c060190817e62905f188017634205d0d041583400550cd415031e0528c74148314049810811c03203700a80aa01e028007414001201b804405c008,
0x4a00d01563340538c701460100598ca015e028038007016662805700a015e62805700a0172c3805c24d816e92c05b18a816a62905a18801643360588c7416031405680d811e02603780780ae012028804405e0080558d0014c31c051004015232802b004014e340,
0x6a0d001a43400680d001aa64c0698d301a23400678ca0074010064a4d018263405e8cd012e03406324d016e334064a4d012c03406224d00e4028063250016c340062250016a34003880a0168334060a4d017833404a80d01623400548c7016033405ea4d0178334,
0x548c701ca32802f00401cc6340720d301503280718c700ba01c0680d001be33401e80401a034006f8d001c264c0700d301bc3400678c7007801006d0cd01b031c02400401a834006d0d001b034006e19301b634c06c8d001ae32802380401a43340680c70076010,
0x7fb0e01fc93607ea4d41f892c07d19081f262907c18801ea34206e0d0415834007a0cd41e431e0780c741de314075810812003203980a80be01e029007409201202280440600080690d001be31c01f80401a434007499301d034c06f0ca01a231c01f00401ca340,
0x698c7008001007d98d01ee33407700d016e33405b0d0016a34003a00a016833407da4d01ec33407680d01623400798c7016033407ba4d01ec33407600d01b43400788c700960100798ca00c001006c0d001e233402500401dc9340768cd01d8034080bd10200c42,
0x6d0d0021c64c08498a01e834c06c8c7009a01c0798d0015231c08618d01e434c0540ca01c631c03200701b03400788d0021464c08499001e034c06b8c7009801c0778d0017a33405e0cd01a8c40083310020a64005d8d3020834004c01001aa64c0740d001c0328,
0x728c7016033408b24d022a33408880d02269340890cd02220340903d1023ec4208f30e023a93608e24d423692c08c990823062908b988022834206a8d041583400748cd41c831e0708c7413c314088010812203203a80a80ca01e029807408201201c0044062008,
0x8c193021862807c8d301cc32805f8c7022e64007c0d0017c31c05e8cd0178334092310024664005d8d3020834004c810021c64008518a01b834c06d8c7009c01c08d18d022c33408980d016e33405b0d0016a34003b00a016833408d24d022a33408900d0162340,
0x96b10019631c08f19001fe3400650c7019231c098310019031c04d8100256c400638c700f00340630c7025ac4c08e99301fc34c0628c7018831c095b13023864c07e8d3018631c03b80d023664007e0d0018431c0608c70250c40091990020a3400600c70134040,
0x9e8d0028462809e0d3027402809e8d0028062809e0d3027202809e8d0027a31c09c007027c62809e0d3026e02809c010027004009c010027434c09c813026e0100a1a4d028265809f8d6027631c09b00d019a31c0983100250940092190020c3400660c70138040,
0xaa01302a264c0a78d3029a31c0a60d002a26280a58d302920280a60d0029e6280a58d302900280a60d0029831c0a3807029a6280a58d3028c0280a3810028e0400a3810029234c0a4013028c0100a924d02a06580a70d6029431c0a280d028464c0a00d3027c31c,
0xd9813435a0420d581043000400bb00d42dc0120b300442c40080af99002ba3400ad8c702ae0400ad0cd02be6280ac8d002b43340ae98a02b23400ad0cd02ac0340ad0c702b66280ac8d002aa0400ab00402ac31c0ab98a02aa0100b024d02bc64c0ae0d302b031c,
0xb200a02c80100b28c702c60341184940456f4a1153d10452c4e114310844ec4111330e0448942111a50444293610fa4d443c92c10d990843464110b98d842a63510918a841e6290fb98a03ec6200fa0d383e434d0f80d083dc3410ea0d003943360e40c5036e04e,
0xbd80d02fc31c0bd01002f60280bd80402f831c0bd00d02f031c0bf98a02fa3400bc81302ee0400ba0cd02e40400b800d02e831c0b90c702e031c0ba98a02e63400b881302de0400b60cd02d40400b400d02d831c0b50c702d031c0b698a02d63400b481302ce040,
0xc58c703120100c2807030a01c0c2804030e31c0c300703080100c10040354f440d4b0e03509420d3a4d834c92c0d298a83486290d1988034232a0d00ca433c31e0ce0c7431e31c0c70c503180420c501043100360b980d430602a0c080202fc3340be01002f0034,
0xcc0c7032e31c0cb0ca034431c0c3807033e31c0cb0ca034431c0c3007033a31c0cf8ca033a3280c280403260340c900a032201c0cdb0e033492c0cc98d833062a0cb988032c31e0ca8c743283140c680d83160350c480a82e80290c2007832000e0c1002031a010,
0xe230f03869400df0c703780400dc00d036a3340be00a02d40100bd807036a31c0bd00a036c6280da0d002f20340b4804036231c0d898a035e0280d780403649340d80c7035c0340b60cd02f00280b400403586280b58d002ee0340b380403366280cd0c7033231c,
0xe724d039831c0c200d03a6c400e898a039e3280e58c703060400c100a039231c0c080d03843280e10ca03820100e398d038c3340e00c7038a0340df8c703760280e10ca03820280dd00703809300df98d037a0340dc80a037a0100dd00403743280dd98d0372010,
0xf5a5083a69350f524b03d262a0f418a43ce6200f28ca83c83290f10c783c031d0ec0c703ae3140dc01083680410ea80d82d60350be80a42c60080e918a03a03280e70c7039a31c0e918d03983280c380d039a31c0e818d03983280c300d039a31c0e68ca030a028,
0xee8c703760340ee0c703a46340ed8ca03cc31c0f18c703a06340ed8ca03cc31c0f08c703c63280f08ca03740280e68ca03bec380ef24b03ba6360e718a43b86200ed8c783b431d0ec8c503720360da80d43ac02a0b600a42fc01d0b200203ac0100f6bd103d8c38,
0xe48c5037c0420db01043600360d600d431e0340bf80a42ea0120b680442ca0080eb8cd031c0340de80d031a0280fa8c703780400c600d03160340b900403e66280c501002e20100d780a03e231c0d700d02e80340b800403de6280b981002de0100ef98a03bc31c,
0xed0cd032a0340ec8ca03280280c980a03240280c880a03240280fe0d003f63340fd0ca03200340fc804041cf4410530f8412c38104250840e93610324d440a92c10198d840463510018a83fc6290fe98803ea3420f98d043e23360f78cd43b03340e58ca83f031a,
0xcf01003c23340ce80d042264010818d03c03400ce01003be3400cd81003840340e080d041a6341060cd038004010580d03ba3280df80d033202810218a036202810098a039c3340ee0ca032e02810218a03fe6280e68ca04026340ed8cd039831c0cb00d03fe634,
0xd2810044094010998a03d03400d201003ce3340d180d040862810ea4d040664010e18d042c63410898a04026280e80cd03cc3340d100d043294010018d04306280f28d0039e3280d0810042c64010818a03c83400d001003c63340cf80d042864010998d03c4340,
0x1168d0038804c116010041262810418a03d63340e18100350034112a4d043a63410398a036403411124d043263410318a03a634010298a03d43340d300d0408628112a4d040664010e18d044093410a18a04026280e90cd044494010018d04306280f48d003a2328,
0x1210d3048233411f8ca047a04c11d190047034011a8ca046604011d18a047062811a98a046a62811998a047693411c993046e34c11b0cd0468328119013041c9340f68d3035404c10698d038e04010698d038c0401060c7038a0401058c7045e9401171900414628,
0x12500d049e31c12798d04a09401270c7049631c12598d04989401250c704acf4812ab1304a26281268d0049204013549504d2f58132a4d04c264c12e8d304b204c124004048a6401218d0048032811f010048a62812198a048062812018a047c62812324d048864c,
0x13118a049a01012f98a049803412580a04be94012500d04c0c4c12f18a049204012d98a049803412580a04b694012500d04b8c4c12d18a049204012a18d04a863412c25004ae64012998a04a46281280cd049803412a18d049e32812580a04a6c3c129250049c334,
0x13425004b001013425004ae01013631304d694c133a4d04ac01013324d04c86401300d004b804012a80404a801013425004a601013198d04be33412d80d04a4010133bd204ccc4c13119004bc34012d01004a201013198a04a001012780404c694012700404c8c4c,
0x13b18a04e402813c00704e201c1388c704ec62813a80a04e001c13880704e231c1388c704e662813900a04e001c13e24d04f633413c8ca04ee03413a00a04de01015ec990576c4015ba560566658158990055a6341518d6053a3401498cd050231c13e81604dc04c,
0x143b13050662813900d050862814225004e2028142b13050662813800d0524f5814824d051864c1440d3050c3341410ca04fc04c13781004fe01013f98a050093413f00404f432813b00a04e601013d18a04e402813a80704e201c13d18a04f002813800704e231c,
0x14ab13050662813a80d0538f5814d24d052c34c14a0cd050432813a010052293414799005163401438cd050a32814718d05143341420ca0522c4c14699005123401418ca04fe04013980d051c628147250051ec4c14698a05146281452500516c4c14498a0508628,
0x14da4d05423401438cd053e32814c18a0542c4c14b98a050862814fb13050662813c00d0544f5814d24d054034c1430cd053c32813b810053693414c8d0052a3341428ca05303341420ca0536c4c14b8d0050632813b00d053062814c2500532c4c14b98a0508628,
0x1420ca055ec4c1528d0050632813d00d0560f5815724d054834c14f0cd050432813c81005569341458d005523341538ca05143341530ca0556c4c1448d0054a32815318a0552c4c15298a054c628153250054ec4c15298a0558f5815524d051034c1540cd0548328,
0x15d3d605709341460c7056a9341458d0054233414c8ca051433414c0ca056ac4c1448d0052e32815b3d605689341440d3054033414b0ca055e9341548d0050e33414a8ca0564f5815724d055034c1430cd052832813d810055e9341538d0053e3341428ca054c334,
0x1668d3058631c15f8130578c4015d253056c64c15919005606341560d3054434014e0cd052431c15ca50056a64015798d055634014d8cd052231c15e3d6057094c15a193055c6341550d305343341480c7050004c13e01005729341478c7051c31c15cb13051a31c,
0x1628cd05a294c168193059c6281620d005946401640cd05946401638cd058c328165190058a33416080d058c3341630cd058c334164190058e3401628c7059894c16599305926281620d00580040160804058231c16118a058001016d31605b295816ba4d05a464c,
0x16b19005a23401660c705b094c16a99005a03401658c705a86341678cd059431c16c25305a66401670d0059231c16101005a86401640cd05a86401638cd058c32816a190058a33416b25305aa64c16998a05883401679900590334167990058e3341630ca059e640,
0x1e225387849421e0a50477e9361dea4d477892c1dd193876e6421db19047666361d898d475c62a1d598a471e6281c7188071234e1c38d347063421bf8d046be3401aa8cd86a63141a3813868604d19d810866e04118081005ee03517680485c001116e00205b094c,
0x17801305dc0401760cd05c60281748cd05d631817381005c403417300d05d231c17281005cc02817300405ce31c17280d05c600c1710c705d46281740d005c804c17081005bc02816f00405be31c16e80d07a12501e7bd34796f4a1e4bd1078ec421e3310478ac38,
0x18480d85e803518200a860400817f8cd05fa04017c80d05f803417f8c705f604017e00a05f801017e8c705f603417c8c7060062817f0d005f404c17c01005ea33417981005de03417900d05ea31c17881005e402817900405e631c17880d05de31c17b18a05e8340,
0x1870c705e203418580406166341718090618940185004060c01c183007060c0101840c7060e01c182804060601019b3d1066ac4119a30e0664936198a4b066064219798a865c62919698806563421948ca86503291930c7864831d18a8c70628314187810861a041,
0x1928ca064062818580a064063418880a060c01018c80d063002818b8070646c3819124d464292c18f98a863c62018e8cd863831e18d8c7463431418800d861c03518500a85ea029182807862c00e181802062202818880a06220281898cd062403418800405e4028,
0x17300a067231c17280d06746281740d0067004c17c00d05c201019198a06669341910c706180341908c7064031c199a50063e31c18f0c7063a3401960cd062603418e0ca065431c184007064e31c18e8d0065833418900d06383281950c7060e01c1928c7064e328,
0x1a88d0069e31c1a681006900341a28cd067203417e80a05ce01017300a05f801c1a28c705ca03417d80a068c6281a20d0067004017d00d05c80101a00c7067e31c1a0250067e62819e80a067a0101a1313068293419f0c706780341748cd067204017c80a05c4010,
0x1ab8ca060e0341ac0c706b032818300a06b29341ab8c7060a0341af31006b86281ad0ca06ac31c18201006060281aa0c706040341a80d006980281a80d006960281a500706a03341a700d06920281a700406940341a500d06940281a60cd06960341a480406a4640,
0x1b080406fcf441beb1046f8c381af24d46f692c1bd19086f262a1bc18a46ee6201ba8d086e632a1b90ca46e031e1b70c746ca31c1b20c506900421a201046c003617400d45fc02916e80206ba6281ad8ca06b231c1ac0c706ba6341ab8ca06100341ac0c706b6634,
0x1ba0c706e231c1b48d006ec3341a580d06b66341b40ca06e831c1b78c706e23281b78ca06c40281a500a06b03281b6b0e06d89351b5a4b06b26291b518806d23361b40c786ce31d1b30c506920361a280d46c202a17480a45fe01d16f00206c40101b118d06c6940,
0x18700d05e60101c418a070034018681005e00101c28c7070a94019e80a070cc4c1c20c706780341c08d005ea03417780405e40281c08c705e20341c118a070034c17a01005dc0101b698a06d831c1b180d06d631c1b50c706d23401bb0cd06980341ae98d06d0328,
0x1c40d047083361c10cd46ca3341ab0ca872031a1aa0c5069e0421a3010467c03619d00d462a03418000a45ec01217500445be0081b20cd06280341c58cd06260281c58cd062402818880707163341a700d06200281c699007183401c50c7069a04018780d0702334,
0x1cc98d06d03341ab8c706380341cb98d06ce33418d80d06cc32818d00a063202818c00a062e02818c00a07283401c98cd072432818b00d07220101d4bd10750c411d230f8744c381d024d873e9351cf24b073a6421cd98d87346351cc18a872c6291ca9880714342,
0x1b80d0064c0401b78cd064a0341d699007586341b70d006480401d519006da34019181007429341c28cd06800341d3a4d074c3341d280d0746c3c1d0a50073862819f80a07326281ac8cd06d432818f00a07163341b48ca06a003418e80a07386281cb98a06b0328,
0x1bb0ca06580281ce99307766401c60d006ea3341a881006560341ce18a07729341cd99007706341d918d075a6281cc98a06b63341ba0cd06540341daa5007306341da18a06e63401ad0ca06520401d919007586281b90d006500401b88cd064e0341d8190075e634,
0x1da98d073e6281af0d0073c6281bd8cd06620341ce99307766401c68d006f43341a901006600341ce18a07869341cd99007706341df24d07606281cc98a06ba3341e025007306341da18a06f23401ae0ca065e0401df250075e6281bc0d0065c0401bb8cd065a034,
0x1ee24d07b464c1ec0d307ae3341ea8ca07a604c1d518a07529341e899306fc34c19b0130790c401d418a070c3401a1010074e6281d30c7074a31c1e731007486281e68d007980401d198a0794f481d118a07426281e431307869341dc98d07406281a080d0780934,
0x1f50100808c58201a5608029341ff99307f434c1fa81307d20101f319007c83401f08ca07be0401f318a07c86281f098a07c26281ef98a07ce9341f299307c634c1f10cd07c03281ef01307b66401ec8d007ac3281ea01007b66281ec98a07ac6281eb18a07a8628,
0x1fd98a07d40401fb99007dc0341fb99007da0341f600a07ee6401f580d07f294c1fc19307ec6281f501007e46401f700d07e46401f680d07d80281f919007e03341f580d07e031c1f60cd07d83341f60cd07dc6401f68d007d631c1fa25307e664c1f898a07de340,
0x20924d081c31c205013080c04020125307fc3401fc81007e801020125307fa3401fc01007e60101fe0cd07ee0341f9004080494c20019007f63401fb01007e20101f800408006281f780407f86401f700d07f86401f680d07d80281fe19007d60341ff25307fa64c,
0x25f010490a04023b80d88e203521a00d085001220d004482c008209a4d082231c2080c70826f4c2078c7081a04020480d0820628208310081803420400a0822f4c20798a081604020380d08180102060c7081a62820580408100102040c708126282038040829258,
0x20b8c70a952502a4bd38a90f4d2a1bd30a84f442a0b108a80c4129f30e0a7894229da504a7093629aa4d4a6692c2981908a5e64129518d8a4e63529118a8a3a62927c98a09ee6202798d389e234d2758d089ca3362710ca49b431d26a0c5099c04e2660134988042,
0x21898a085e04c21680a085201c21318a084404020f00d084203420e80a084cc40212010084003420e00a0842934211310084831c2108c70842934211310084031c20e8c7083a93420f310083831c213bd3084a628211813083e04020d80d083031c20c24d0832c40,
0x23498d88d063523398808ca3362320cd48c431e2300c748a031c2278c50896042224810488603621f80a887a01d21c004486a00821918a085c028216007085601c2193100860040215007086031c2158c7085cc402150c7085631c215a4d0858c402150c70866f4c,
0x2250c7087c01c21d004088c010222804088c6342228c7089094022398a0888010220804088232822118d088001021d804087831c21f010087201021d80d087601021e0c7087404021c807086e03021b00408e0f44237b1088dcc41236b0e08d8936235a4d48d492c,
0x2318cd08c233422680a088c028222807088201c22b00a08a803422980a08a401c22fb0e08bc93622ea4d48b892c22d98a88b462922c98808b032a22b8ca48aa31422600d889403522200a888001e21e00448a200e21b002089a01022698a089c9342260040876010,
0x241b10090494023f0c708f002823a98a083c01020e80408eac4023980d08380102398c708ecf4c23a18a08e404020d80408be62822f0c7089c03422e8c7089003422e0c708b631c22380a08b431c22100a08b231c22c0cd08cc3282318c708b03342330ca08c231c,
0x2598ca89643292580c7895c31d24f8c7093c31424d010893004124900d892002a2470074912011243002090231c23e80a090031c23e00a08fe31c23d80708f401c240b10090093423f98d08f201c23d80408f401023da4d08f432823eb1008f863423c8040908f4c,
0x245804092a01024a004092a63424a0c7092e94024b18a092601023d0ca08f863424880409180102468c7091e0402450040918034246004091a31c245810091401c24400c090e01025ebd10978c4225db104974c3825ca4d890693525c24b096e62a25b18a496a620,
0x2578ca093802824a80a092801c25280a094603425100a094201c256b0e0958936255a4d495492c25498a8900629254188094e31e2530c7494831424d80d893203524980a892201e246804494000e243802093801024e18a093a93424d804091801024c8c7091e01c,
0x26524d098e31c26280d09846282110040842010261310098004023980a08400102600c70986f4c26098a097e04c23900d083e01025698a095831c24e80d095631c24b80d095431c2548c7092c0282540c7094e32825a0c7096231c2538ca096831c2578c70962328,
0x26a8c7090c03421a80a09a431c25625009a493426800d093862824ea4d09a001025e31309a6c402688c7099e04026131009800342120040986f4c26698a097e040211804099231c2640c7099294022d98d099062826300a088a31c22398a098c010265b1308d8940,
0x216004085601027031009bc34024680d0878028215004091802821d80709bc31c24580d087402826e310091403421c80a09c2f4c26f98a09ba34c26d8ca091204021c00d085201026c0c709ae32426ba4d091002821b80709b093426b0cf090e02821b00709b2c40,
0x26280d08860282740c708fa0282738c708f803423d80708f402827431009ce63424880d08f201c2753d309d29402730c7092004023c00a09c062826e0c7085c01026f0c7091e03421f00a09c8f4c26f98a09c634c26d8c7091c04021e80d085a01027018a09b8328,
0x27aa4d09a003424d80a089801c27b31009e831c267810093403422580a09bc31c24c80d089402821800409e46282718ca09ba31c24c010089203421780409dc31c22400a09da31c22380d088c01c22280a09dc94027698a098c02822200709e0c4c277a4d09d831c,
0x28824b0a1c63628698d4a1462a28398a4a0662027a0d089e43412760cd89cc32a26f8c749f431a26a8c509a2042266810498e03626080d493e03423f00a88e802922800a0862012212804482e00827c313093c03422780a09ea31c24e80d089c02824e00a089a01c,
0x2820cd094802822a8070a0033427f0ca09f801028024d094602822a0070a0093425100a08a601c27f24d094202822900709f893425100a08a401c2813100a0234027f8cd09fa32825000d08a202827d8040a38f4428db108a34c4128ab100a28c38289a4d8a24935,
0x26100d490202a23a80a4864012213004483000822e00a0a1e6282768ca08b603426400a0a166282738ca090003423f80a0a2294025400a0a1e62822c0070a1062822b80a0a18c4028598d094e034284b100a1063425300d0a0a32828298d094a01c22b0040a0c940,
0x23100d0a3e63423080a0a3ec4025780d0a42f4c2901900a3c63425701008c003425681008be03427a8cd095804026900d08bc0282770cd099203422e80a0a2e02828b80a0a32c38288a4b0a1862a28498a4a0c62028c0cd89d032a2700c74a0431a26c0c50a2c036,
0x28798a08cc01c29924d0a1c64029898d08ca02829418d0a4062823200d0a1863429618a0a1662829631009680342973d30a5a94028518d0a566282598100a3e628294bd30a5064028f18a096404029218d08c602829231009620342933d30a4a64029198d0960040,
0x28918a09d2334241810090403428898a0a7ec4c28818a097003428798a0a7a9342871900a6263423480a0a6c93429298a08d003428618d0a5862828598a0a74f4c29ca500a1463429598a096e04029218a0a6ef4c29b2500a4662825b0100a68c4c25a80d08ce028,
0x29fb0e0a7493629ba4d4a6892c29718d8a5263529318a8a4262928a98a09f06202a30d089d43362720ca49c231d26c8c50a88042261810490803623b00d4866012213804483200828a18a08da03429ea4d0a6463428998a09de334236010099403429ca4d0a5a634,
0x2ac24d0aac04c2aa0100aa29342a8bd30a9e0402a680d0a9e6282a698a0aa52582a824d0a9c04c2a60100a3893425e81308e004028d98a09ec34025e01309a604023780d0a346282780d0099604023700d0a3293428c0c70a8a03428b8040a2c31c2a280d0a8ef44,
0x2b3a4d0ac40102b08040acef4c2b218a0ac00102b218a0abe0102af0040ac86282ae8040ac26282b0b100abc31c2af0c70abc31c2b13d30ac06282af8ca0aba31c2b44960acc9342b298d0ac66282ae0040ab29342acbd30aae0402aa80d0aae6282aa98a0ab5258,
0x37e9934df464237c1904dce64037218d8dc463536898d0d9c62a3669880d9234e3630d34d7e34235d8d04d2a3403470cd8d163353310cd0cb432a3288c78c8c31d3030c70c063142f90138bd004d2e78108b760362ce8098b2001e2c50074afa0122ba0044ad4008,
0x2bd98d0af431c2bb0130aea01c2b680a0ade01c2b880a0ad801c2b680a0ae201c2b780a0ad801c2b680a0ad801c2b98cd0ae43282b800d0adc0282b58040e1d250386bd34e18f44385b138e14c42384b104e10c38382a508e0894138124d8e0093537fa4b0dfc64e,
0x2c78d00b1c3342bd0c70b1604c2ba8040b0e0402c000d0b040282c30100b080342bf80a0b0e3342c30ca0b003342c20ca0b043342bf8ca0b003342bf8ca0b126402c418d0b0a04c2c18100b020342bf0070af20402bc0100aee0402bc8cd0af03282bb8040af8640,
0x2dc98d0b6e3402da8cd0b6431c2d40130b460402cf00d0b320342cb00a0b260342ca80a0b300342c900a0b320402c980d0b300282cb0100b2a0342c900a0b263342c90ca0b3834c2cd8d00b343342cb8100b280342c88040b1a0402c60100b1a0342c600a0aee010,
0x2d98ca0b520402d200d0b3e0282d580a0b5a01c2d780a0b5401c2d580a0b5e01c2d680a0b5401c2d580a0b5401c2d88cd0b603282d700d0b580282d48040b4a01c2d28070b4a01c2d38ca0b4c0282d20040b400282d000a0b400282d10cd0b420342cf8040b74640,
0x2df80d0b7a01c2e72500b9a6282e58d00b923282e30100b860282de0040b683342db0ca0b620402d100a0b703342d98ca0b600402d380d0b5e0342da0cd0b703282d70100b420282d680d0b6c3342d98ca0b580402d300d0b560342d00070b540342d280a0b68334,
0x2e280d0b840102e60cd0b900342e08040b800282e518d0b9831c2df80d0b8801c2df00a0b949342e380d0b7a0282e000a0b7c6282e298d0b9031c2df80d0b8e01c2df00a0b7c6282e2a4d0b880342de80a0b7c0282e000a0b7c3282e00040b7c6282e118d0b8231c,
0x2ea80d0bbe01c2ea0070ba60282e90040ba63282eea500bb86282ed8ca0bb40282e88070ba801c2e980a0ba40102e98ca0ba86342e98c70ba401c2ec2500bae6282eb0ca0baa0282e88070bcec4c2f324d0bca6342f20cd0bc03282ef00d0bb20282e80040b94334,
0x2f58cd0bd43282bb8040be26402f818d0bdc3402f60cd0bd231c2c58070aec0102f18ca0bba0282ec0040bc43342ee00d0bae0102f08c70bb601c2eb0040bc46342ea80d0bb401c2ea0070ba60282e90040bc69402f118a0bc23282ef80a0ba201c2e98ca0bb8634,
0x2fa0070bec0402ff80a0bfc01c2fe00d0bea0282fd8070bf20342fc00a0be801c2fb00d0bea0282fa0070c043403008cd0c003282fe8100bf40342fb80a0be60102f58cd0bda3282bc8040bde3342f50ca0af00102f58cd0bde3282c68040bda3342f50ca0b18010,
0x31d98d4c7262a31b98a4c6c62031a8d08c683413188cd8c5e3353110cd0c3e32a30e8ca4c1e3283060c78c163142f98108bd20412e800d8b7802a2d90068c0e0122bd0044ad60083028cd0c083282fb0100bf80282fc8070bfe0342fa80a0bf001c2ff00d0bf6028,
0x2e90070c2232830e30e0c3693530d24b0c3263630c18a8c2e62930b1880c2832a3098ca4c1a31d3090c50be80362f500d4ba202a3080078b6600e2b60020c1c63430698a0c1404030480d0c10028322bd10c88c41321b0e0c84942320a4d8c8093531fa4b0c78636,
0x3120070b8001031298d0c4831c31730e0c5a93531624b0c5663631518a8c426293149880c1c3293140c78c4e31d3130c50bea0362f580d4c4602a2df8078b6800e2b68020b7c01c310a4d0c406342de8070c3c3343040040c2a3282ea00a0ba601c3088070c2a634,
0x3108cd0c403282e100a0c5232830a8c70c7c94031e98a0c2831c2eb00a0c706283070cd0c2632831d18d0c503342e08070c706343138cd0c1a3283130ca0c2431c30c9900bec0343180cd0c14010319a500c3063431918a0baa0283180d00c3c3283048040c4a028,
0x3290cd0b220103270d00c923282c00040c963342bf8040c9c3343260cd0c963283248cd0c903283281900c9e6343268d30c943403238cd0afc0103170d00c3833431f18d0c6633430d8ca0bb003430d0ca0c323403158ca0c7a62830c0cd0c643282eb80a0c74628,
0x2da8068b280122c70044adc0083070cd0cba32832f8cd0c1a32830718d0cbe62832e98d0c1a628330a500cc093432f0d00cb83343060ca0cb631c32b8d00ca63282c98040caa3342c90040cae3343260cd0caa3283298cd0c9032832c9900cb063432b0d30ca8340,
0x30698a0cca0283328ca0cca62833398d0ccc0343320070d14f44344b104d10c38343a508d0c936342a4d4d0892c34118d8d0263533018a4d0062033f8d08cfc34133d8cd8cf23353370cd0cd632a32c0ca4c1e3283348c78cd03142fb8108bd80412ec80d8cc602a,
0x33ea500c3063433e18a0bb402833d0d00caa3282ca8040ce20283380070ce26343380c70cf0c3833ba4d4cec92c33a98d8ce862a33698a4ce66203350ca4cbe31d3390c50bf00362f680d4cde02a3330078b6c00e2b78020cca01c336a4d0cd86343320070cd4634,
0x32798d0d183403238c70b0201033c0d00c3833434198d0cfa33430d8ca0bba03430d0ca0c3234033a8ca0c3033433e0ca0bb80283368cd0cd832833380a0ce632830a8c70d0694030a0c70bb60283350cd0c263283390ca0c2431c30c9900bf203433d0cd0b2c010,
0x34f0c78d3a3142fd0108bdc04134b00d8b8c02a2db8068b2e0122c78044ae00083108cd0d203282e280a0d223343100ca0c4293434898d0b8801c348a4d0d2063432418a0d28c40349a500d2434030f8cd0d1e3282e180a0c923342c10040c923343258ca0d1a640,
0x2dc0038ae200830718d0d3e62834c8070d3002834c0ca0d3263434c0c70d3894034d98a0d3402834b8070d74f4435cb104d70c3835ba508d6c93634a24d4d6a92c33098d4d6862a35998a4d646203588d08d603413568cd8cb23353110cd0d5832a3558ca4d40328,
0x3518c70d4e6402fe00d0cae3342cc8040d5e94035318d0d5c62834d00a0c4293434818d0b8e01c3298cd0b3001034c80a0d3001c3510070d4432835530e0d5293535424b0d4e63635318a8d4a6293521880cba32934f8c74d463142fd80d8bde03534b80a8d4201e,
0x3188d00d863343600ca0bbc03435e8d00c963282c20040c9c33435e8ca0ca064035f18d0d7834c3460cd0c9431c2c18040c5c3403550cd0d5e3343548ca0d380343540ca0d4e3403158ca0d4c3343570ca0d360283148ca0c503342e40070c4e33434f8ca0c4c328,
0x2ff80d0c326402ff00d0d0e94c31a8d30d983403658cd0d943282fe8100c9c3342c38040d7a3342c30040d9064036398d0d783403268c70b0a0103198cd0d843283608cd0c6432832624d0d8263433e18a0d8494030c18d0d826282ef80a0d8ac4c3432500d88934,
0x36b9880d943423638d04d8033635f0cd4d4033436a8ca8c9e3293078ca0cb831e3020c50c000422f80104bc003636900a8b7201a2c40048af60112b90020c1c3343350ca0d3e3343068ca0da0940367a4d0d3c3403348cd0c1832832d8c70d3a3343340ca0cea640,
0x3608ca0bc40283528cd0dac32836a00a0d4832830a8c70db494030a0c70bc202832e8cd0c263283518ca0c2431c352a4d0dac6343698070d4402835118a0da863435080d0da601c370bd10dc0c4136fb0e0dbc94236ea4d8db893536da4b0db263636c18d4d9e629,
0x2dd0068b120122be0044ae60083108cd0d223282e500a0d203343100ca0dccc40372a500d5834030f8cd0d1e3282e480a0ca633432a8ca0dc66403558d00cb03343290c70b3401c3550d00c3833436d18d0d8433430d8ca0bc603430d0ca0c323403538ca0c30334,
0x3388070ce00283380ca0dd694037518a0dd20283378070deef4437b3104deac3837a2508de693637324d4de492c36818d4de262a37818a4dde6203658d08d903413760cd8ca03353110cd0d2432a3468ca4cdc32832f0c78c0a3143008108be204137400d8b9602a,
0x33d8ca0bc803432b8cd0cf432837c9930dc663432c8d00cf233432a0c70b3601c3170d00cf03343770cd0cee32837580d0cec32833a8d00c5632833a0cd0dda32837500a0c523283140cd0b9801c3138cd0cbe3283130ca0ce431c3772500ce863437698a0dd2028,
0x31c0c70e029403781900d9e6343598d00cc033431b8c70dde63436b98a0d643343400ca0c6c31c36f2530c6a34c3660d00d6233433f8ca0c0404037c9900d6034033f0cd0cac31c2ce0070c6633433e8ca0cf83343190ca0df8c4c36ea500df69343188d00d86334,
0x381a4d0dcc64037298d0d283403498cd0c8031c2e700d0de463435a8cd0c7e31c36d18a0d0632831f0c70c7a31c383b130e0c93436c98a0d0432831e0c70bca034380a4d0da064036c18d0cc23403408cd0c7631c31d0c70e069403789900d6834031c8c70b9a028,
0x3e5804cf0c0123a20044e7e0093880020dee64c3709900d7434c3450d00c8a31c383a500df864037018d0d8a3403448cd0c8831c2f38100dbe6343440cd0c8631c36f1930de86343438d30d6e3343210c70e0c93436e9900df66343430d00d883343208c70bcc034,
0x5a018ad66062a59018a5636621588188161c34357e0d095dc3415740cdd56e3365590ccd56032b5480ca95163275450c7d4e031e52a8c7538e31c4e08c6d37a3154d38c513440434a7010925c04148c80dd10803643d80cd0e802b3ff80a8fde0273f3807cfb401b,
0x3988ca4e5e31e3968c74e5831439580d8e5403539380a8e4a01e3920048e460113890040e220085e53d1578cf445e2b10d77ec415dd30fd76ac395d830e175e9435d3a50974493f5d024dd7209365c2a4d570092d5bb24b16e86435b618fd6d26375a618d9686635,
0x3930ca0e2801c38c0070e2e01038a8040e3032838b8040e2a01c39130e0e4292c39018d4e3e62938f1880e3a33538e0ca8e3631e38d0c74e3231438b0078e280123898020e7cf4439eb0e0e7894139da4d4e7492c39c9904e7063639b98a8e6c62939a9880e6432a,
0x3910c70e4201c3900040e6832839480a0e3e01038f0040e3a01038e0040e6631c3940070e360103980c70e4c01c38d0040e3201038c0070e2e01039a18d0e6631c38b00a0e5c31c38a8040e6032838a0070e5c32838c0070e2e01039498d0e5031c38b00a0e2a010,
0x3a300a0f0af443c23104f06c383c12508f029363c024d4efc92c3bd98d8ef46353bc18a8eec6293ba9880c163423ba0d04ee23363b78ca8ed83253b58c78c6a3143b48108ed00413ab0100ea00363a680a8e8a01a3a00020e840343a10040e8631c3a08100e80010,
0x2b30e0eaa9353b3a4b0ecc62a3b298a4ec86203b10ca8ec23293af8c78eba31d3ae0c50eb402a3ac0064eae0122fb0020ea43283a918d0eaac403aa2500ea66283a88ca0e9e6343a70c70e960343a480a0e8e01c3a58040e920103a38040e9831c3a50100e90034,
0x3bb98a0ec20403b000d0ef26343af8100e9c01c3af00d0eee6343ae8100eb80403ad80d0ee69403b918a0eb40403b818d0eb20343b70d00eda3343ac0100eae0403a60030ed46343b18c70eb601c3b00c70ea46343b18c70ebc31c3b00ca0ebc3283ad8c70eb2028,
0x3d60c94f543143d40108f4e0413ca8100f220363c780a8f1a01d3c48068f0e0083be98d0ee63343aa8100ea80343b38100ed40343be18a0ee43283b30100ea60283bc98a0ee03283b28100e9e0283bf8cc0ec80403a900d0ec60343bea500ef86283b10100ea2028,
0x3d00ca4f3c31e3ce0c74f363143cc80a8f2e0193cb0020f28c403c9a500f246283c818d0f1c0403c60100f160343c500a0f1033c3e53d10f92c413e430e0f8e9423e324d8f8a9353e124b0f7e6363df18d4f7862a3dd18a4f706203db8d08f6c3413d98cd8f6232a,
0x3cd00d0f6a9403da18a0f320403d918d0f5c0283d70cd0f300343d81900f2e3403d78100f5a0343d59900f2c0343d498d0f1c01c3d10c70f3401c3cf8c70f4431c3ce8c70f3e3283ce8ca0f3431c3cc00a006ac383ca24d4f4c92c3d298a8f486293d19880f4232a,
0x3e098d0f6a3343ca0100f260343d30100f520343e018a0f683283d28100f240283de98a0f643283d20100f200283e200d0f863303d18100f440343e0a500f806283d08100f766283d00100f3e0343de98d0f3c0403ce80d0f766343ce0100f360403dc80d0f60324,
0x3f318a0fca3283a28c70fc404c3ef8100fb80343ed8070faa31c3ea0c70fa20343e998a0fb23403ec0cd0fa00403e780a0faa3343ea0ca0f9c0343e98c90f9a0403e78040f9c31c3e880a0f9e01c3e70060fa03243e6807014864c3eb98c0fac34c3e90ca0f9804c,
0x3ab8070fd20103f71900fda6343b58ca0fd831c3f40130fca0183a60c70fc80403f080d0fbc0283a60c70fc60403f000d0fba0283a58040e960103f20c70fc601c3a50040e920103a48040fc231c3f00070e900103a38040e8e0103ef0c70fba01c3a30040e4431c,
0x3fd8100ff20343f98070ff00283f90040ffa31c3fb80d0fea01c3f88040ff631c3fc00d0ff00103fc8c70fee0403f90040fe631c3fa8100fe40343f90040fe631c3f88100ffc6283fe0d30ff404c3fb0100fe80283f80070fd60403f50100fd20403f58cd0fd4328,
0x4010ca1002010439bd110e4c41438b0e10e094243724d90da92c43619090d663643518d50ca63443218810c033642f8cd50ba31e42d8c750a431c4280c5109a042425010508603642000a8f6202941e807907801d416007105001241180450060104000020ffa340,
0x40b8c5102c01e40280210266344090c708ac028408807101e02840624b101662940518808ac31e4048c5101001e403802100a01c41130e104293541024b103e63640e98a903862040d8cd903432a40c8ca502a32840a0c5102002a407004901a0114030041008008,
0x41a0ca906631441800a905e029417007905401d403007105a00841280710566344150c7105201c412807104e6344130c7104801c40c18d101831c40f18a1026028405804101401040f18d102401c404004102e31c40380408ac028408807101e01040c24b030a620,
0x42418a106e3344238ca10200344220041084334420804101e01c4128c7107e33440700a107c0104130ca10480104060ca1064028405807101401c22b00a106201c404004100e01041918d08ac3284188071076c3841d24d507292c41c18d906e62a41b188106a336,
0x42d30e10b293542c24b08aa62a42b98a48b062042a8ca90a831442700d909603542200a90a601e413007500c01c42080490020084288ca105a01041c0d0109e32842700410986344258c71026028423004102401c422804102201c42318d08ac3284228071092940,
0x40a0041026028419004102401c418804102201c431a5010c462822a8cd10c232840800d10600100ca18d10b831c417807101e01c42f0cd101c02841f004032893442e0cd1054028414804101802842b0ca108c028405807101401c42b18d108a01c404004100e010,
0x42a0c7106601c40e004107004040d80408aa3344308ca106e03442380a103401042f0c7107e01c40c804103001c40b804102c02840b00a10d2c380cb24b10d06204338ca83283294288c5109e03642600d50cc02a4210078f6401d415804904e01140a8041004008,
0x43b98d10ec31c43d25010f26283b78cd10f032843a8c70e9a010434a5010b462841d80a104401c437a4d10c633442c8c7109203441d007104201042c0c7107201c410004106a01c40f80410ac31c40f00410de9404310ca10aa31c42400a106801c40e80410d0628,
0x4760c751d231447181091c004146c80d8f6603546a80a91a402946200a117e01e45d0049168011444804110a008441010110002843e807110431c4400c710fa31c43e8c7110662844081310fe03443f00a10f801c3b80ca10ee31c3a780410ec3283a700410ec328,
0x4538cd903a3294528c7914831d44f0c7113831444c807913001d448007111a01244500211106344438c7110c01c48c3d1122ec4248b310522ac3848a2509226941487250121a92c48599090dc63548498a921062948098a11fe62047e0ca91f63294790ca11de31e,
0x18318811423294500c5113e01e445802113a334448804113633444d004112e92c44b188112a32a44a0ca512631444900a894a01d409004512200844798d094a31c40400a111c01c4460cd1116010459b0e1164936458a4d516092c45798d915c63545518d1152620,
0x45ca50117062845b8ca116a02845198a112e32844a807114231c44a00711589344500ca11260284510cd11503284530c7113601c456a4b11586204558ca903c31d44e8c5111e01244600211443344540ca11240104530cd113401025280a111c010451a4b114462a,
0x467a4d519c92c46698d919863546598811943364610ca509031d4648c5119002a45e00a5120028463804918c011462802111e01c25280a111c0102528ca106201c461a50118462841a0cd118232846000a111a01c45b00a117c94045e98a117832845d80a116c028,
0x4708ca0f3203446980a11ba31c46d80711ba33446d8cd11be94046f19011b831c46d007113602844d007116c62846c19011ae31c44c80d11ac01c46a310116e334469810116a01044b8cd112a01c44a00a1126028449007112201c2528ca108a01c468b0e11a0936,
0x47980a916e02944800a11b401e460004910c00842b0ca111e01c44700411e294025218a10aa3344780ca118e02844680711dc94018d18a11da32846300a11d66404750c7118a01c47280711ca32847424d11a064047398d11cc31c4720070f3401c46a25011c4628,
0x464807113801044d80a113401c47f19011fa31c44c80d11ac01c18d18d11da31c45e00d117601044b80d11ca02844a807112802846d8071126028449007112201c47d30e094e92c47c98d91f063547b98811ec33647a8ca89483294310c751e831447200d91c2035,
0x2520cd11e031c46100d118201c452004114601c45100411ba01c450804114001044f80a113e028483b0e120c93618e24b120a635482188120632a18d0ca51d431447300d91c403548100a91b801e3da007517a01245c004513c010443802113a01048019011e831c,
0x4568c711580104558041224c38488a4b122063643798a52006204788c791dc31d4758c5121e03646a00d51bc02a3da80a518601e45f004917201145500411100084548041150010483190121863447b0c7119401c453804114c01048519011fa31c46b807114a010,
0x3b88d0124e3344908c7123404c3a8004120e93447d18d11a203445980711f232847400d119a028459004120a62847c0ca11be03446600a1162010488b10120863447b8cd1196034458004120c64048618d11a004047380d115e01048518a11fc32846c00a115c010,
0x495250124433448f8100ea20104918ca12509404910cd123c0404918ca123a03449198d1238034493310124a94049218a124432848d8100eb601c48e804123802848e00a123a31c48e007124062848f8ca0eb403448f00a1236010496bd31258c4c495a4d1252634,
0x4a398d528a62a4a198a52846204a08d0814834149f8cd927a32a49e0c7927631d4980c7125e31448d00d8ff80263f40078f980123b40044eac0103a080212546344940cd124c31c3aa8040ee63344928c70ea80103b90ca124831c4900100ea60104918ca0ea4010,
0x4998ca0eae01c3f48040f9a01049b0c7123a01c49a0c7124663449b0c7123801c49a0ca0f9c318054b0e124c93549d24b127262a49c18a526e62049a8ca926631e4990c5123602a3fe80692620123a10020150f44496b10529ac384a624d92969354a524b1290636,
0x3b2804126e31c3b2004126c31c3b180412549404a498a126a33448f80a0ec40104a218a0fd601c3b0804126831c3b0004128c6344998ca0ebe0103af00412886343f50070eba0103ae004126c31c3ad80712509404a018a126a3343ad00d123c02849a0c7127c634,
0x4cd98d932e6314cb18a93246294c8188131e3354c60ca93143294c40c7930c31d4c28c513080423db81053040364c080d52e60344b780a92da01e4b500492d00114a8004129e00849d0c70ece0104a498a128032849c8c712400283b3004128c62849f0ca127031c,
0x4b00ca12be0104aa80412b80104ad8c912a60104ac98a112a3344ab0ca12aa0104a980712cec384b224b11646354b198a52c462040f8cd52c232a4af0c952ba31e4ad0c752b03144ab80a52a801e4a900492a20084d0bd1133cc3848ba50533a9354ce24b10e0641,
0x4c024b12e463547418a52fe6204bf0c792fa31d4be0c512d80354bd00792f201d4bb80492ea0114ba00212ac01c4aa80412e493446699012e26344b80c712a80284a9804106a3404b70ca12a401c4b60cd12d60344b480d12cc01c4b280612ac01c4ae00712b6628,
0x4b601012d60104ab00712f60284aa80411f26404c718d131a31c4bd00d12a80284c58cd130e31c4bc80d12f00284a980413123284bb80d12a401c4bb00a130e3284ba80d12e80344c18ca12d20104bd80412f00104728ca12f60104bb00412f001c4bb0070aeec38,
0x4b100413060284b080412c00104ca8ca12be01c4ca0ca12be01c4c9a4d13346344cc8c7133001c4af004131a31c4bf00d12e001c4ae80412b80104ae004132a31c4ca00712b60104c998c131231c4be80d12dc01c4ad00412b20104c8a4d12f80344ac0041316328,
0x4d98d0536433e4d78ca935c3294d60c7935431d4d40c5129e03649780d510a02a4000078e220084d20c70ed40104d218d134c9403058d3134a3404d18c70ed20104c001012ce01c4b300412ca31c4d000a133e3244b2007131c3284b901012e20284b180412fe034,
0x3c480713840103910c70f100104e0192137e3404df0c70f0e0104d88ca11100284d80c7110e01c4d68c7100401c4d898d136031c443007135631c4d68ca10020104d58ca135293c39f3d11378c384dda5053749354dca4b13706414db98d936c62a4da98a5368620,
0x50a18854146205040cdd4083335008cad3d432a4f30c9d3c831f4ec0c793a831b4e98c553923144d180dd2a003649800d524202b44480a910602743a807d00601e3ff006d3900133f3003ce860093890020f180103c58040f140104e318a138a34c4e20d01386334,
0x40280413a4c3839124b13a26354e818a539e6204e70cd939a3294e60c7939631d4e50c512a203649900d511401e4020048e260083e998912620403a600314a4c3952730e149a937524a4d548a93352024b547692c51d18dd46863651818cd45c62b51098a9432629,
0x4048041010028447007101e0104eea4b039a6204ee0c512a602a49a00a53b601e38a80213c6c384f124d53c292c28218a93c06204ef8ca93bc3294ed0ca13b23144a900d926603544680a901c01243b004500c01038a00213ae3404eb0cd13aa0104460071116010,
0x4488041400c384ffa4b13fc6364fe98d53f06344fb98813ea3362820ca53e631e4f90c753da31c4f58c512a803649a80d513201e491007512001c4080048e2c0084f48d013d03284f380413ca63440680713ba6344060070a0a62844780a101601040500413b831c,
0x44b00a13e03344fb0ca112a0344ab00a13e831c44d80713f892c4fd98813f432a2828c753d83144fc80a92460294098048e300084f80cd13ec32844900413e833444d004102402840880413e292c4f818a86b06204f78c512aa02a49b00a53dc01e38b80213d8334,
0x4f60c7113a01c507009141a028506806141c32450600d1426c3850924d8e4492c50898d54206205078c993d631e4e50c512b003649b80d541602644e0078e3200850498d12ae0345038cd140c328502804140694050118a11300284f898a112e0284fda4d13de328,
0x40c00a12b802850f8c712b603450f007143601c40b004143601c4ed8041440c380e624b143a63250c188143832a4ef0c793ca31d4ed0c713963144ad00d927003550d00a903201e43b807502a01c38d002142c03450c18a142e3304ec8c7142a03040a00712b2028,
0x5168ca11460284f80c7114401c4fa0c7114c01c5148c7145001c51318c144601c44f804144601c4f70041458c38515a4d86ae92c51518d544e632512988144832a4f98c7940431d4f68c713983144ae80d927203551100a914a01e492007513c01c38d80213ba628,
0x51cb0e147092c51598d546e62951b18814123294fa8c7939c31451a80d92c202a4d200a514e01e38e00212c003450f8ca12be03450f18a143a93451998d146431c4af010146201c2828ca103c028517a500a083344f90ca13be31c40e80d114802840d00713e2628,
0x38f802145231c5140ca144e63452418a148e32852300a144c634522310148693c51298d13ee3345210c91152034520809147ec3851f24c4e4492c51b18d942062051e8c993c231e4e78c512c403649d00d54780264100078e3c00840f810103601c4fb0c7115001c,
0x3910c5116603641100a8e42008515990146e6344ff0ca11640404b180d115e0284fe18d115a0344fd0c7115601c4fc8071498c3852224b149663651518a945e62950898813fa32a5018ca53f03284f10c793a231452500d924c03545700a924a02945500a104201e,
0x53198814c23425300d054b43364f30cc94ac32a4ea0c9937c3144b4010927604145a00d904602a3c68048fa401139180212cc02852a0ca12ca03451c25014a63244b2010145a6285280cd147ec3851624d9440935509a4b14006364f198a93a46205288cd949e325,
0x53425014ce62845b80a14ca63441300714c46344b480d0f1c01052e8ca14b831c52e98d14b831c45b00714be94052f18a14b633445a80a14b031c52c0ca104a01052c98d14ae32841200714def4453731054dac3853625094d693653524d54d292c53318d94c862a,
0x542a4d9508935541a4b150464253f98d94fa62a53e18814f43425020cf94ee33653b0cd54e832a5390ca54e23144b5010927804145d00d905002a3b58074fd80113f30034e4800853418d14be33445c80d14c433453398a14bc32845c00a14ca62852c8ca104e028,
0x45f00d14f633454018a14f032845e80a14fc62853a8ca10560284b600d150294054018a117802853f18d105401c53d98d12d603452e8ca14b831c53ca5014f062852d8cd11760285398ca14b031c53a98d14ae32841480714e6334544bd11510c41543b0e150c942,
0x55318d554063454f988153833654d8cd553232a53e8ca53b032854b8c7952a31d5498c512da04249e810517e03654880a8ede02941e80790f001d4160070e4a0084eb8c713ac31c3910c713aa31c4ea18a151e34c5470d0151a328546004138c31854098d14f2334,
0x39300213b231c28298a106401041880a153c94028218d153a32846000a10600100ec98d152c31c417807153433441700414b031c52b98a153033441f00403b293454b0cd15283284168041524334557bd1155cc41556b0e155894255524d955292c554190954e636,
0x555a500a0833446100a106e01c55218a106c01c41a810153a3284ef8c7106803446080a13bc32854c0c7107e01c4ee98a154401c55100713b6010552b0e03b692c552188154632a0ec8ca553431e53f0c753b431c54a0c512dc03649f00d554202a5490078ee001d,
0x39380213d231c4f40c70e4431c4f38c713cc62855b0d3156a33455a0ca156601053298a14b231c3d900a0f20010558a5014c863452b0c70f6203441e00a0f1e010552a5013c663441d80a155693454f0cd13c432846180d107401c4f08ca107201c41c0070a0a328,
0x55d990157231c573bd115ccc42572b1055c8c38571a5095c494156ea5015b892c56d190955463556c18a95ae62956798a159a6205650cd94fe3354f50cd158e32a5630ca558631e5600c7557a3144b7810927e04155c00d8ee203546a80a924e02946200a108601e,
0x56719013d632846480715986405658c7119001c52e98a14b831c52da4d15926405640c711ac01c1b318d158231c28298a108c01042280a158a94028218d158832846380a108801056125006cc6285608ca118c02855f990157c31c462807157431c55d0cd1578940,
0x56c99013e63285640c711ae01c4f90ca158831c42400d108e01c4f898a13e031c55d00715a201c56880713dc01056b30e15aa9361b424b15a863556998815a432a1b30ca559631e5400c753da31c55f0c512e00364a000d55a002a55c8078ee401d39400213d831c,
0x4b880d15b26284fe8cd159232846c00a13f86344fd0c713f201c570b0e15c092c56f98d9556629567188159832a5408ca53f03285628c7958431d55f8c515bc03649400d557602a3b980a509201e39480213ee3344fb0c715aa64056d98d13ea32846500713e831c,
0x5750d014bc31c3da00a0f240103cd00715d46283cc80d11a6028576bd315d8c4c575a4d14cc6405748d314b431c3d981011a40343c880415ac93450019011a20344b900d11a002856a18a157803446780a15c0c4056998d119c03456a99015b66344ff0ca119a040,
0x57918d0f380103cd804006ef44576b1055f6c3857d24d95f293557c24b15ec63657a98d55e662a57898a55e06205748cd94c031d4df8c515de04205201051c003642500a8f4e0123eb0044f2a01039500211a80343ca00414d063452f8c70f6a0343c980414ce628,
0x5818ca560231e57f8c755fc31457e8108c160414c100d934a0354b980d11c602a4268078e560083d300415ee6285750ca11c40283d280415e862842600a0f480103d18040f4401057b98a11c20283d080415e46283d00040f3e01057a18d109601c3cf0040f3a010,
0x5810c712fa03442780712f803447280a12f602858318d160a31c4bd00d11c801c5800c712f20344bc00a16043284bb80d109c0104bb00a16003284ba80d12e80342bd3d1161ac385732505618935585a4b155864158518d961262a58418a560e6205410d0560832a,
0x58b18a962a62958a18815fc3425780d056263355888cc957a32a5498c793503144c2810928404147480a90a001e3dc0048eea01139600214c431c3d4804161e9405308c70f6e04c4c08100f500105830ca11d003447380a12fe0344c180a160a31c4bf00d11cc01c,
0x57f8d095e23415600cd964232a5390c793543144c3010928604147600d8fda01d3dd0048eec0113968020e4431c58e804163e63458f18a163833c5388c7157e32847580a157c31c475007152831c4288070f720105890041634f4439f30e163294158c24b162e642,
0x5918ca16549405608ca11da0285398c7164ec3810224b164c6361ce18816003365790cd564a32a5910c793563144c380d92880353dd8048eee01139700216466345910cd165ef44597310565ac38596250872a936595a4d473692c59498d965063559218d163c620,
0x59fbd1167cc4159eb0e0a0693659e24d4a1c92c59d18d967263559a18d16666205808d095e63415618cd966232a5320ca53b032854b8c793583144c4010928a04147780d90ba01e43c80750a401c3de0048ef0011397802164e94059518d158433447700d164c628,
0x42b00a16769405620ca13be31c42a80d11e00284ef0ca153031c42f00713ba32859b007166c01c4ed8041670c38100a4b0a1e6205810cd95e833559b8ca966431e5328c753b431c4d68c513120364a300d566a02a3de8048ef201139800213b231c5990cd10a6010,
0x53b0c7935c3144c5010928e04142f80a8fdc01d3df0048ef401139880214fc32853a8c7152c31c42e00703fac405a1250168264053e8cd152a32853a0c710b602859c25013c633442d00a0a0c93459d98d158a3344f10ca11e203442c80713c232842c00710ae01c,
0x4a401051f802a49480a51e40284300078f7e0123bd8044e64008593a4d164c6405a398d168a328593190168e6344c580d168a6285928c71696f44101b0e16949425a4a4d83fa9355a424b168c6425a098a965062959218a163e6205818d095ea3415a20cd953632a,
0x3e00048ef801139980213d831c5a899013d632847a007169e6405a70c711e601c5b43d10a14c385b3a5096cc9415b025016be92c5ae99096b663628198d56b262a5ac18a56a46285a8188160834257b0d0569a3365330cd53d43345638ca953831e4d78c51318042,
0x4fa8ca11ec01c5ae19011ea01c4fa0c716b46404f98ca159031c47e80713e432854e8c710c403443080713e23284f80c716a801c5aa00713dc0105abb0e16ac9361cca4b0a166205828cd95ee3355aa8ca969c31e5338c753da31c4d80c5131a0364a480d56a602a,
0x4c700d16b46284fe8cd159232847f00a13f86344fd0c716c40285b100a13f201c5b2b0e0a1892c5b218d96b862a28318a56a26205b18cd969e32a5340ca53f032854f0c793623145b080d92540354318078f820123be8044e680084fb8cd13ec31c5ab19016bc634,
0x5038c7140c31c3910c716dc64050280716e694c5b899016e06345020ca16de31c5b680716546285408cd14f231c5400ca14f031c5b5b13072a9405b524d165262853f8d0158c33453b8c711f60345aba4d140034047d00d16ac6405af18d160c3344ff0ca11f2040,
0x5bea5056f892c5a818a969062958a188160e34257c0d056f63325668ca950631e5348c7541431c4da0c513200424a501056ee03247f80a8f840123bf0044e6a0085a398a14f631c59625316ea9405b998f168c6345410d314f431c4c781016e46345b700716e4640,
0x50b8c7142c01050a8c717040405c224d16666285c18cf153e32850a0c7170203c43200a14263285090c713220345a898a159c3285088c712000285080c7141e31c5bd00c141c31c5bc80d141a0105bc80914180105bd0cc141631c5bc01016fef445bf3108e7cc38,
0x55080714340105c7bd10400c385c5a4f970892c5c518d83fa63559c98a968462959a18a162a6205840d095f23415c48cd954c32a5588ca55403285420c794d431d50c8c7136a3144c901092960415c300d90d402a43d00a50ca0283e28048f0001139b002143031c,
0x3e30048f0201139b80216709345528cd144032843480d143e31c4ca80d143e31c4ca00d143c0105c718a171a32850e8c713260405c600a14383345518c71710028433807143833459b8c7170e0284330071436028551004143602859b004171032859a8c7170e028,
0x5a98c7172402856800714440105cf3d1173ac421cc30e17389415cc24f972c92c5ca98d872a6355ac98a96d46295a918a162c6205848d095f43415ca0cd95b032a5758ca559e3285428c794d631d5108c7136c3144cb01092980415c880d921202a49580a5202028,
0x48380d16ac62856a8ca145631c48300a16b462856c8ca145431c48500a145231c5148c714500105cd98a17343285138c717320285130c7172e93c5128c714483345690c7172602848180714483345aa8c71724028481007144602856880414460285aa0041726328,
0x5190ca13300405c624d14620105c5b10174c9405d298a17483285180c7132e04c5d180a0a0c63459d98a15563345178c710de0345d0b130a066405ac18d16746285550d015ae3345538ca145c31c437010121003443580a145a31c5aba4d173e63456b0cd1458328,
0x51a804175cf445d6b0e173a9415d624d575692c59619056ea6355ae98a969462958b98817543425850cd961e33556d0ca950c31e5360c7546831c4db8c517500424cd80d934c03548580a8f8e0123c10044e700085198c713340405c718d14643284cc810171a634,
0x59e98a965a62958c188161634257d8d057643325568ca950e31e5368c7547631c4dc8c513380424a6810576203243880a8f900123c18044e740085560d3155032851d0c710e004c43600a147262851c0ca16bc62856d8ca146e31c48600a146c31c5d480d1752034,
0x5238cd173263452300417309405df24d177a6345de0cd148a31c5dd80d148831c5cba50148631c5210c7148231c5dcbd31770c485cb25016be64056e0d0176e3305200c7121a0405db00c147e32851f0c7147a31c51e0c71768f445d9b0f4e7cc385d5a5096f892c,
0x5ce24d97429355bea4b16cc6365b598d56c063459f18a965c62958c98817843425768d055c43365760cd55ba3345570ca951031e5370c7549231c4dd0c51780042496810522603649600d521c03443900a8f920123c20044e760085240c717366285238cd1734628,
0x3e50048f0a01139e802173a94c5d625016ce6345730d316183405718cd149a31c48b813133a04048a00d16ca940570990149862848901016c862856f8ca149631c48800a16c63285e080d121e0285b100716c23285e080d15bc0285250041788f445dcb0e1786942,
0x5e60cd133e0405d6b1317966305868d314a43284cf013173e9345288c714a032852798d17903405da3d1173cc425c7b1056fec385b4250969694159fa4d965e93558d24b17926425e398c4e7c6205738d0955e3365448ca94de3295270ca137831448c01090e6036,
0x65018d993e62a64f18a591a628646188191234e6438d3590034263e0d058ca34062d0cf98a63366278cd586c3346168cc985232a6120c9984231e60e8c7582e314607013981404d5fd01097da0365f300797c001d5eb80497a40115e700214a831c4d000d14a6628,
0x5ed00a17bc31c5ee0c717b431c5ef98a17ba04c5ed81017b20345ec00717aa0405ea8c717ac6285ea01317a601c5e88c717a00345e780a197125065bbd3596af4465a3139966c426593105960c38656a50995894165524d9950935653a4b194c64e6529935944642,
0x5fb18d17ea31c5f780717e06345f98c717e401c5f824d17de0105fca5017f06285fb8ca17e831c5f881017dc0285f580d17d20285f581017d20405f60d317d40405f400d17ce0105f181017c40405f180d17c40285f28d017c83345f081317a60105ef01017b8034,
0x5ea004180a31c5ff80a180831c5ff00d18063345fe80718063345fe007180a94060218a180632860080a17fc63460080417fe9405ff18a17fa3285fe00a1812c4c60424d180e6346030cd180431c60000d17f60285fb0c717e00345fa8ca17e60345fa8ca17e4034,
0x6118d318443285f3804184034c60f8d0183c3345ec004183431c60c8c7183493c60c98f1838c4860da52183031c60900a182001c60a00d182801060900d182003460b0d0182a31c609810182203460780a17aa0105f180417c401060698a18183406058cd17c201c,
0x61f8cd987a32a61e0c7987631d61d0c5181e04260581057f603661b80a97d00125f2004579e00861a0cd186231c617804186831c6188c7186231c6178c7186a6286198d018643286180c7185c01061625018569346150c70e4431c61418a184e3406130cd184a31c,
0x5ec804188e6346208cd17fe0346200ca17fc02861f0ca1872028623a5017fa02860800d17d2010620a5018806285fe00a187c63461c007187263461c007189cf44626b105898c38625a509894936624a4d589092c62318d988a63561598a58886206218d09884341,
0x6318d018c232862f0c718b80106318c718c231c62f0c718bc31c62e0c718c86286310d318c033462f8ca18ba31c62d80418ae3285f800a18aa31c62b98d18aa6345f780718b2c4062c25018ac32862a0c717dc0286288cd17b40106288c718a46286280d0183c31c,
0x63798a18ce02862b98d17e401c634a5018d062863380a18f6f4463d31058f2c3863c25098ee93662ca4d58ec92c61618d58ea62a63a18a58e66206390d098e23416370cd98da32a6360c798d631d6350c5182204260601058cc0365f880a97d40125f280457a0008,
0x63e8d0184031c5ee804190631c6410c71880628641a50190462860080a190cc4c625250190a9346420cd190231c60000d18fc3406288ca17b801063f0c718fe62863e8d318a033460f8c717b60106380cd18d20346378ca18d00285f980718240345f580418e0940,
0x64aa4b192463664818a991e6206450d099103416408cd98fe3356320cc98a832a6290ca586a3266470c7985031a60c0c5182a04260681058040365fa00a97be0125eb00457a20086350cd187432860a00d189694c6458d0191431c60981018fc3345ef0041910628,
0x6368d018ac3285fb80a18d834061e0cd185431c6140c618d634061d8cd184431c64a18d190633460280d193633464998a190432860200a192262862a8ca17ec02864b0cd192894064998a180602864898d17ea01c64ebd11938c4164d30e193294264c24d992e935,
0x64898a195694064818d18ea3405fc00a195294063a0d018563346398cd18883286458d018e43346218ca182c0406388d018843346118c717d801c64a18d188232864998a18803346523131946934649190190833461f8ca180c03464898a18ae334650a501920634,
0x65b0d0189833464c98a189634c63c0cd195c93465198d19306286250d0190a33460400d195693465098d192e62862c8d018b03345fc80d192c31c64a98a196234063b0cd19286346238ca1926628657b13195c934649190188c32860380d19529346160d0188a334,
0x6b40d05aa23406a30cf9a7e33669d8cd5a4433468c8cc9a2a32a6880c99a1a31e6848c75a0631467d01399ec04d67301099b2036669007999801d661804997c01165d002193a63463d8d3189c340657a50194864064e18a190c3406268cd181204064d8c71934628,
0x66200719820406608c71984628660013197e01c65e8c7197803465d80a1b492506d1bd35b42f446d03139b3ec426cf3105b38c386cca509b309416cb24d9b289356c9a4b1b2464e6c89935b1c6426c618d9b1662a6c518a5af26286bc1881aea34e6b98d35ad8342,
0x672a5019c86286718ca19c031c66e81019b402866b80d19aa02866b81019aa04066c0d319ac04066a00d19a6010667810199c04066780d199c0286688d019a0334666813197e010665010199003466300a199431c6640c7198c31c66598a199204c663810198a034,
0x67400719e294067818a19de32867680a19d463467680419d694067518a19d232867400a19eac4c67a24d19e66346790cd19dc31c67600d19ce0286710c719b80346708ca19be0346708ca19bc03467118d19c231c66d80719b863466f8c719bc01c66e24d19b6010,
0x6828c71a0c93c68298f1a10c48683a521a0831c67f00a19f801c68000d1a0001067f00d19f80346810d01a0231c67f81019fa03467d80a1982010667804199c01067c98a19f034067b8cd199a01c66000419e231c67580a19e031c67500d19de33467480719de334,
0x69180a99a801266800459760086900cd1a3a31c68d8041a4031c68e8c71a3a31c68d8c71a4262868f8d01a3c32868e0c71a3401068c2501a2e93468b0c70e4431c68a18a1a263406890cd1a2231c6878d31a1c3286698041a1834c6858d01a143346620041a0c31c,
0x699a5019d202867e00d19aa010696a501a5862867400a1a546346920071a4a6346920071a74f4469cb105a70c3869ba509a6c93669aa4d5a6892c69918d9a6263568b98a5a606206978d09a5c3416958cd9a5232a6940c79a4e31d6930c519f604267b81059ce036,
0x6a40c71aa06286a70d31a983346a58ca1a9231c6a38041a8632866e00a1a8231c6a198d1a8263466d8071a8ac406a22501a843286a00c719b402869e8cd198c01069e8c71a7c62869e0d01a1431c6628041a666346968cd19d60346960ca19d40286950ca1a4a028,
0x6b33105acac386b22509ac69366a2a4d5ac492c68c18d5ac262a6b018a5abe6206af0d09aba3416ad0cd9ab232a6ac0c79aae31d6ab0c519fa04267c0105aa403666e80a99ac01266880459780086a78d01a9a3286a50c71a900106a78c71a9a31c6a50c71a9431c,
0x67680a1ae4c4c69b2501ae29346b80cd1ada31c67600d1ad434069e8ca19900106b50c71ad66286b48d31a783346858c7198e0106ae0cd1aaa0346ad8ca1aa802866f80719fc03466b8041ab89406ad98a1aa60286a198d19bc01c6aaa501aa86286a980a1acef44,
0x6a80cc9a8032a69f0ca5a423266bd0c79a2831a6820c51a0204267c81059dc03667000a9996012661004597a0086ab0cd1a4c32868000d1a6e94c6bb8d01aec31c67f8101ad43346650041ae86286b48d01a1831c6648041ade31c6b70c71a586286b7a501adc628,
0x6938cd1a1c31c6c018d1ade33467880d1b0e3346bf98a1adc32867800a1afa6286a08ca19c40286c10cd1b009406bf98a19de0286be98d19c201c6c4bd11b10c416c330e1b0a9426c224d9b069356c0a4b1afc6366be18a9af66206bb0d09ae83416b68cd9ad6335,
0x6af8cd1a603286bb8d01abc3346978ca1a040406ae8d01a5c3346878c719b001c6c018d1a5a3286bf98a1a583346c83131b1e9346bf1901ae03346958ca19e40346be98a1a863346c6a501af86346ac8d01a8432867180a1ab03406940cd1a2c31c68a0c61aae340,
0x69b0d01ae233467a00d1b2e9346c698d1b066286a28d01a8833467280d1b0431c6c098a1b3a3406b10cd1b006346998ca1afe6286cdb131b349346bf1901a6432867980d1b2a93468c0d01a623346be98a1b2e9406be18d1ac234067200a1b2a9406b00d01a2e334,
0x7828135df804277c0105d5c04075200d9d4203572700d1c8801e71d0075c5c0127100045b520106d30021b126346b38d31a743406cda501b206406c418a1ae434069c8cd19ea0406c38c71b0c6286d10d01a703346c298a1a6e34c6b20cd1b349346c798d1b08628,
0x7cabd35f28f447c9b139f20c497c7b109f18c417c530e1f1294d7c32509f089417c124d9f009357bf24b1efa64e7be1935ef26427bb98d9eec6297b89899ede6207b68d39ed834d7b40d09ecc3417a28d01e8033679f0cd5e2e33478a0c79e2031d7878c51e1004e,
0x70d2509c2e93d70b24d9c26935708a4b1c2064170698d9c1663570498a9c0e6297029881c083427018d05c003366ff0ca9bfa31d6fc8c69bee3143d50109bec0416f900d9be00356ea00d1b9e02a6e680a5b5c0284d08049b540113db8021b500346d380a1f2d250,
0x6de80a1b726346dc0c71b6c3286d980a1b6401c6d800c1b98c386e5a4d5b9492c3d598d9b906316e398a9b886296e19881b843356e00ca9b7c3296de0c51b760366dd00d5b6e02a6da8079b680116d88039b5e0086d68101b580346d580a1c3af4470e3105c36c38,
0x6f18c75bc23146f000d9bbe0356ee00a9bb601e6ed0045bae00e6ea8021b8a6306e88071ba23286e9a4d1b9063c6e918d1ba001c6e700d1b5601002d8c91b823286dc80a1b8c3286e2a4d1b9231c6dc0071b8c31c6e298c1b6c01c3e224d1b7e3286e098d1b7e334,
0x6faa501b8e6346fa18a1be60286f88101b9c0286d600400b20286f78c91bbc0286e30ca1b8a9346f50c71bba01c6f3a4d1bc40286ef18d1bba31c6e88ca1bb20286ec0071bac0306f730e1bda9356f624b1bd66366f498c5bd062a6e998a5bcc6206f28cd5bc831e,
0x6dc8071b700287012501c026286f980a1b6e01c6e880a1bfe6346ed80d1ba001c6ed00d1b680284b38041bb20286d98071bb00286d90071bb20286d90071bf83346fd8ca1bae0346d880a1bf40106eb00a1b6001c6fc0cf1baa0286d78071be20346d68041b7031c,
0x6ff8ca1ba60346e900a1bce0287093101bcc02870618d1bca0346e100a1b8201c707a501c1c6286e00071b7e01c7061901c106286df00a1c146346f200d1c106346f180d1bc401c6de8041c0c3346f080a1b7801c3cb00d1bc00286dd8071bbe0346dd00a1300010,
0x71080700b202870f8cd1bde03402d8041c3c6306f70101b9803470798d1c043346fa80d1b960286e500a0f560406f580a1c2a6346f500d1b9201c70a3101c3294070c18a1bd20406e400d1c1c6287008ca1b8e0346fa00a1b8c02870a98a1b8a03470a24f1c14628,
0x71a80d1c6001071b80d1c5203471a80a1c6603471280a1c6203471800a1c7234071c0cd1c6c04c71a0101c640347178071c5604071300a1c4601071400d1c4401071580d1c5203471400a1c4c03471280a1c4603471100a1c5a3407160cd1c5404c7138101c48034,
0x4b38041c960407250071c900407238071c9a34c7260ca1c9204072300d134201c7228041c8204071180d1c780287200101c7c03471100a1c8203472000a1c4603471f00a1c7803471100a1c863407210cd1c7e04c71e8101c760347108041c6e04071980a1c62010,
0x74da509d3293d74c24d9d2a935749a4b1d2464174818d9d1c6357461881d163427450d05d0e3367428ca9d0831d7400c69cfc31473e0109cf604173b80d9cea03572d80d1cac02a71c00a5b5c0287298049ca00117278021c9603472400a130001072500d1c8e028,
0x739b0e1ce4935738a4b1ce063673718c5cda62a72d18a5cd66207350cd5cd031473380d9ccc03573180a9cc401e7308045cbc00e72e0021b8a63072c0071cb032872d24d1b9063c72c98d1cae01c72a8101ca801c7290101ca203471800a1d3cf4474eb105d38c38,
0x72e80a1b6001c73f8cf1cb80286d78070f5664073e80d1cec0347290041b7031c73d2501b8e63473c98a1cf002873b0101c6a02872880400b202873a0c91cca0286e30ca1b8a9347378c71cc801c73624d1cd202873298d1cc831c72c0ca1cc002872f8071cba030,
0x73400a1b7801c73e80d1cce0286dd8071ccc0346dd00a1caa0106dc8071b70028744a501d1062873c00a1b6e01c72c00a1d0c63473100d1cae01c73080d1b6802872a0041cc00286d98071cbe0286d90071cc00286d90071d063347410ca1cbc0346d880a1d02010,
0x74b98d1cde0346e48071d2cc4074d18a1cdc0406e400d1d103286e380d1cf20286e300a1d2e6286e280d1d2c93c7430ca1cb403472c80a1cd802874a3101cd602874798d1cd40346e100a1b8201c748a501b8001c6df8071d1e6406df00a1cd201c6de8041d1a334,
0x75318d1c4a628756b101d329487562501d543287540101b9e03475280a1c4c03471e0041c4c03471400a1d463407160cd1d4404071d8071c4801002c80a1d4033473a00d00b601074f98c1ce60406e600d1d226347448cd1cf40346e580a1b940283d58101ce0028,
0x7720cd9dc632a7710c75dbc31a76e0c51db404276c8105daa03671c80d5ba803476980a9da402975b00a1d660127580045d5e00874b24f1d563286e980d1d4c02875380d1ba40286e880a1d5663475480d1ba001c6e88ca1ba693473718f1d4e6347548071d4e934,
0x76598c5d9462a76498a5d8e6207630cd5d8831476180d9d8403575f80a9d7a01e75e0045d7200e75b8021d6a04075a0071d6404071880d1d6202877b3d11deac4177a30e1de6942778a4f5de0936756a4d5ddc92c7769905dd862a77598a5dd26207740d09dce341,
0x76c2501d9463476b98a1dac0286e88ca1ba693476598f1d4c63476a0071c6603475880400b20287688c91d820286e30ca1b8a9347660c71d8001c6e298c1d7c01c76424d1d8a02876098d1d8031c75f0ca1d7602875d0071d7003076830e1d9e93576724b1d9a636,
0x76000a1dcc94077298a1dac02875f8071d566346ed80d1da801c6ed00d1d7802875a0041bb202875d8071bb002875d0071bb202875d0071dc23347700ca1bae03475c80a1dbe0106eb00a1d7001c76e8cf1baa02875b8071d9a64076d80d1c6e0347590041d8031c,
0x76700a1d9a0406f580a1d2e6346f500d1d9801c74b3101de46286f48101d960347728ca1d9403476b80a1bce028777b101bcc0286f280d1d8c0286f200d1bc60346f10071d8a0107750cd1bc20287620071db60346f000a1d8601c6ef80d1d8402875a8041d8201c,
0x6dc0c71e009406e398d1dfe62877f00a1e08c4c74c2501e069347810cd1be404078080d1dfa02877d0101c5002871f0041c5603477d00a1c5a34077d8cd1df204c75100d1c7a01c7138041d403346f780d1da201077b98c1bdc04076800d1dcc33476c00d1d9e028,
0x3cb00d1e180287850071ce064078600d0f5664078500d1d3694c7870d00f5404c7868101e1603478480a1c560347208041df40347200041e0e3407830cd1df204071f8071c540106fa80d1e0002877f80d1be802874418a1be602877f0071c5293477f98d1cf2628,
0x78c00a9c580296d700a1c8c0127210045b4e00875a80d1caa0284c00041d6803472a00a12ce01078b0d31e2a3287598101ca60344d08071c8a01075900d1ca402871880d1ca202875880d1c600287898d31e243407888cd1d6004072800d1c5e01075780d1c9e028,
0x78e0cf1d6e0286d78071d7c328764a4d1b9063c78d18d1e3201c79dbd11e74c4179cb0e1e7094279b24f5e6a93679924d5e6092c7979905e5a63679598d5e526207940d09e4e3417920cd9e4432a7908c75e3a31a78d8c51e120427830105dfa03677d80d5d6c034,
0x78500d1d860286dd8071d840346dd00a1c900106dc8071b700287932501e4a62877f00a1b6e01c75f00a1e4663475e80d1e3201c75e00d1b680287238041d760286d98071d740286d90071d760286d90071e4033478f8ca1d720346d880a1e3c01075c00a1b6001c,
0x6e48071e66c4079b98a1d960406e400d1e4a3286e380d1dfe0286e300a1e686286e280d1e6693c7918ca1d9203478d00a1d90028798b101d8e02879618d1d8c0346e100a1b8201c7972501b8001c6df8071e586406df00a1d8a01c6de8041e5433476200a1b7801c,
0x76a00d1ba001c7a23101e6c9487a1a501e823287698101b9e03475280a1c6603471a80a1e7e3407888c71da404071c00d1c6401002c80a1e7a33476880d00b601079e18c1da00406e600d1e5c6347930cd1e000346e580a1b940283d58101d9a02879a18d1d98034,
0x7a224d5eb892c7ad9905eb462a7ac98a5eae6207ab0d09eaa3417a90cd9ea232a7a80c75e9831a7a50c51e160427838105e8c03671680d5ba803475400a9d4602972d80a1c920127218045b50008799a4f1e843286e980d1d4e02875300d1ba40286e880a1e84634,
0x6ed80d1d5201c6ed00d1cc20287250041bb20287300071bb002872f8071bb202872f8071e9e3347a70ca1bae03472f00a1e9a0106eb00a1cba01c7a58cf1baa02872e0071cc831c7a4a501cda6347a418a1e8e0287b23d11ec6c417b130e1ec29427afa4f5ebc936,
0x799b101ec06286f48101cdc0347a98ca1cda0347a400a1bce0287aeb101bcc0286f280d1cd40286f200d1bc60346f10071cd20107ac0cd1bc20287340071e180346f000a1cce01c6ef80d1ccc0287258041cca01c73200a1ea89407a998a1e8e0287318071e84634,
0x6f980a1cf001c7b5b131e6a9407b524d1ed23346f90101e0203473b80a1c6e03473b00a1ece34c79f8cd1e2431c71c8101cea03471a0041e7a3346f780d1ce80107b298c1bdc04073980d1ea83347a480d1ce402873880a1ce00406f580a1e686346f500d1cde01c,
0x7b90071bf20107a58cd1e3832876e80d1cfe0286fc0041ee06487a50cd1e3632876e00d1cfc0286fb8040f2c03476d80a1cfa01c79c2531edc3403d50131e1a04076d00d1cf80287b38d01e2631c76c8101cf603471b0041bea03473d00a1cf20346fa00a1e4a628,
0x78a8c71dc404074200d1c9801c6fe8041e9e3347900ca1dc203474180a1bf80107a70cd1e3e32877000d1d040286fd8041e9e33478f8ca1dbe03474080a1bf40107708cd1d043287a680d1e3c0286fd0041eea6407ba18d1e9834078e8cd1ee631c76f0101d00034,
0x7020041eaa3407938cd1e2c31c7738101d140347268071c060107930ca1d120287010041e4a33474400d1c020107bdb131ef49347b48cd1e4832878100d1d0e0287000041e8433475580d1bfe0107bc2501ea23407a08ca1dc604075500a1bfc0107a80d01e42334,
0x7c2a531f029347958cd1d1c0347058041c140107c1a501eb43407760101c120107040041f029407ac8d01dd60407038041eb03287950c71dd40287468071c0c0107bf9901eae3347948ca1dd203474600a1c0a0107b70d01eac3347940ca1e1c04077400d1d16028,
0x7c1a4d1ef06347a20d01e863347568101d580347098041eba33477780d1c240107c5bd31eb833477700d1c220107c2a501eb63407978cd1dda04074900d1c200107970ca1d220287078041c1c0107c43131f0e9347968ca1d200287068041e5832874780a1c18010,
0x77980d1c3401070c8041f1c9407b00d01e6e3287790101d3402870c0041f1af4c7c93131f229347af8d31e6c3407788131d3204070b8041f0e9347bd18d1e6a3407b50cd1d3004078180d1c2c01079a0cd1d2e03470a8041f1c9347998d01d2c04070a0041f1ac48,
0x7d31901f4634c7d08d01f3431c79e8cd1d4003470f8041f306407b28d01e7831c77b8101d3e01c70f0041f2e93c7b20d31e7634077b0131d3c04070e8041f109407bd9901ed634079d0cd1e0804074e80d1c3801079c8cd1d3803470d8041e7034c7b08cd1d3604c,
0x7db8c71f5a0287d524d1f506407d28d01f4031c7cf8c71f54c4c7cf0c71f3a3347d43131f383407d10cd1f483407cd8cd1f3a3347d2b131f383407d20cd1f443407cd8cd1f3e6287ce8cd1f3e9407cea501f40c4c7cf18a1f383407cd8cd1f56f587d4a4d1f4e64c,
0x7d90041f7a3407dc0cd1f6201c7dd0cd1f743407d80041f5e0107dd9931f723407dc0cd1f5c01c7d800d1f640287da00d1f5e0287d800d1f680287d900d1f5e0287d800d1f5e0287db0d01f6a3347d98101f620347d70041f889587e11931f826407df0d31f78340,
0x80a0caa0263297fb8ca1fe831d7f78c65fdc3147f48139fce04d7ef0109fae0367e98075f9c0197e58049f900117e30021f866407e00d01f7631c7dd0cd1f8664c7dc8d01f7a3347db0071f7e3407dc0cd1f6a01c7dd0cd1f680107e01931f723407df8cd1f6601c,
0x7e80131f9e01c7e68131f9801c7e50131f9201c7e380720872508213d36082f44820313a07ec4281f310607ac3881d250a07294181ba4da06a93581a24b206464e817192a056642815190604e63681298d604462a80f98a603c62080e0d3a03634d80c0d0a02c336,
0x7f40ca1fa801c7e50041fc401c7f08071fc00347f00cd1fc49407f098a1fc03287f33131fca9347f218d1fc60347ef8071fb401c7ec80a1fb23287ed18d1fb231c7eea501fb86287ed80a1fb001c7ea8101faa01c7eb0ca1fa804c7e48041fa20407e88c71fa4628,
0x80398aa00c6208020d0a00233e7ff8cd9ffc3357fe0ca9ff43297fc8c79fe631a7fc0c51fd40427f40105fbe0367ec00a9fac0117e90035f8e0087fb0d31fea3287e60040e4431c7f998a1fe434c7f88ca1fe00107f58041fd60347f68d01fd80407f50071faa010,
0x7fa8c71fe631880598d1fc40348028cd20146288000ca1fc202880418a1ffa3287ed00a201694080518a1fc002880418d1fb201c80298d1fd60348018ca200401080018a1ff63287fe98d1ff63348093d12022c4180830e201e94280724da01a93580624b2012636,
0x81318d20426287ff0ca1ffa31c814a5020506287fe0c71ff631c81319020406287fd0ca204864081198d202a31c81099020406347fc0c7203a3407f60101fec31c7e6804201663480518a2034c4c80ca4d20126407f180d201062880ba50200e6347ed80a202a31c,
0x8060ca20163348050ca2078c4c81da4d20586348048d01fc803481b24d20486288040ca207094081418a200e3347ee00a206c94081198a200a31c819a50203a3408020c71fda0408018c7200401c81898d20023288180c7205e01c8000c7205a93481618d1ffe31c,
0x8250c620983288248cd208e3288248c7208e31c82518a20903408230cd209e6348270d3209a3408258ca208a3248090cd207894080d0d020223287f30102020328819990201e32881da4d205a63480c8cd201c3287f280d207093481498d202e3348068ca1fba034,
0x83080d20be0288310d020c201082f80420c864c8318c720c004082f00d20e895883998a20e034c8370d020d204c83281020ba01082c0c720ac31882c0ca20aa3348298ca20aa31c8298c720ac62882a0d020a433482d98d20b434c82c8d020ae3288288c9209831c,
0x8388d020de33483601020d003483180420c403483080d20ce02883919320e231c83001020cc03483580d20be0288378c720d404082f00d20c403483080d20d602883580420da64c8360c720c004083500d20ce03482f80a20ce0108340c720cc04082f00d20c4034,
0x8418d020f201083c004210864c8410d0210233483b80720f203483d80a20fa03483c00a20f203483e80a20f603483c00a20f203483c00a20fe34083f0cd20f804083d00d20ee010846a56211664c845190210e34c8428d0210031c83b00a20e434083681020c8010,
0x85b8c5216404e858013614e04285000da13801d84b8066128012848804611e00884619021123408420c7210633484619321043408430cd20fe01c8440d0210233483f007210633483e804211264c8410d0211033483e00720f60108430d0210233483d0072106334,
0x849007212001c8864942216f4d8853d12212c4e884310a20ec4188330e2206942881250620093687f24d61fa92c87d993a1ee64a87a190a1e664187818da1dc63587598aa1d062987398821ca34e8720d361c234286f8cda1ba32a86e0ca618032885e8c76170319,
0x85480d2152334855a5021546288548ca215ec4c85724d215a63485600d215001c85180721440288510ca21466348510c7214c94085298a2148028850807213c04084f007213e32884e813212401084d010213431c84d98a213204c84c007212c04c84a807212604c,
0x8638cd618a32a8618ca618431e85e0c6a182314859810a16204185400da14202a84f804613600d848002217e34c85f0ca212a0103910c7217862885d8d3217432885c804216801085a00d216c34085a810216601c84f004216232884e8072126010855807215401c,
0x86998a219232885500a21a26288630ca214602886a25021a662885480a21a2634851007219c63485a00d219832886580421926288620ca218c6348620cd21b6f4486d31061b2c3886c250a1ae93686b24d61aa92c86918da1a062a867988219a3428650cfa190336,
0x87898a218a31c8620c721de64087498a218632887699021d863486f0c721d464087498d218231c8730d0216a04085f8c7212c01086a18d21a6628871b1321c4934869190215803486898a21c094086818d214802886f0c7217c31c85e0c621a863485580d219c334,
0x87a98d21a434085680d21fe93487698a21a2328880a5021e26288680cd214a02887fa5021d86288670c721f89408730d0219a31c85b010219831c86580721f46348650ca21f231c87c007219231c87b24d21ea6348640c721de63487518a218e3288630c721e4940,
0x8880c722266288888d0221e33488c18d222e34c88b0d022283288870c921b6334882a5021c634086d0ca215e04086c8ca21f864086c0ca220893487b18d21c433486b8ca215c034880a4d21e46348700cd21ac32885300d21aa32886a0cd21a6328882b132208934,
0x896993225831c894810224e03489ea56227862889c8d3226e340899013225c040893004224231c88f8c6224232888f0cd223832888f0c7223831c88f98a223a34088d8cd22486348918d322443408900ca223432488a8c7222631888a8ca22243348880ca222431c,
0x89580d225403489800a227664c89d0c7225204089780d226803489400a227031c899810224e03489580d225403489a00a226801089b193226a31c894810226603489800d2250028898004226231c897810224e03489580d225403489400a22563408950042250010,
0x8a60c7228c0408a000d22920288a380722920108a3804229431c8a400d228c0288a180d228201c8a180422820108a20c722840408a000a22b32588a998a22a234c8a78d022963348a2813227e04089d8d0226c040896804227434089c0cd226a04089880d2258010,
0x8ac18a229c3348a68ca22ae3408ab0c722aa0108ac3d322a43408a80cd22983288aa0c622940408a200d22860288a90c722840348a480d22a031c8a4010229a31c8a6b10228e0348a080a229cf4c
]

def packedAt (words : Array Nat) (width i : Nat) : Nat :=
  unpack (words[i / 32]?.getD 0) width (i % 32)

def forest : Forest := fun i =>
  let value := packedAt forestData 26 i
  (value &&& 8191, value >>> 13)

def links : DagLinks := fun parent token =>
  let entry := packedAt linkIndex 20 parent
  let size := entry &&& 63
  let offset := entry >>> 6
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let value := packedAt linkData 26 mid
        let key := value &&& 8191
        if Nat.beq token key then some (value >>> 13, 0)
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) 7) offset (offset+size)

def moves : Array WordMove := dagMoves ([] : List (DagMoveRecord 25))
def states := dagTrace (fullMask 25) stock 8 forest

def checkNode :=
  dagCheckNode (fullMask 25) target.toNat none (dagKnownCloses target.toNat [])
    4442 states moves links (0, 0) (fun _ => [])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rootOK :
    dagCheckRoots (fullMask 25) target.toNat none (dagKnownCloses target.toNat []) []
      (dagRef 4442 states moves links 0) stock 8 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock0 : treeBlock 0 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock1 : treeBlock 32 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock2 : treeBlock 64 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock3 : treeBlock 96 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock4 : treeBlock 128 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock5 : treeBlock 160 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock6 : treeBlock 192 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock7 : treeBlock 224 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock8 : treeBlock 256 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock9 : treeBlock 288 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock10 : treeBlock 320 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock11 : treeBlock 352 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock12 : treeBlock 384 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock13 : treeBlock 416 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock14 : treeBlock 448 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock15 : treeBlock 480 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock16 : treeBlock 512 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock17 : treeBlock 544 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock18 : treeBlock 576 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock19 : treeBlock 608 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock20 : treeBlock 640 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock21 : treeBlock 672 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock22 : treeBlock 704 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock23 : treeBlock 736 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock24 : treeBlock 768 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock25 : treeBlock 800 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock26 : treeBlock 832 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock27 : treeBlock 864 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock28 : treeBlock 896 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock29 : treeBlock 928 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock30 : treeBlock 960 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock31 : treeBlock 992 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock32 : treeBlock 1024 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock33 : treeBlock 1056 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock34 : treeBlock 1088 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock35 : treeBlock 1120 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock36 : treeBlock 1152 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock37 : treeBlock 1184 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock38 : treeBlock 1216 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock39 : treeBlock 1248 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock40 : treeBlock 1280 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock41 : treeBlock 1312 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock42 : treeBlock 1344 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock43 : treeBlock 1376 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock44 : treeBlock 1408 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock45 : treeBlock 1440 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock46 : treeBlock 1472 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock47 : treeBlock 1504 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock48 : treeBlock 1536 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock49 : treeBlock 1568 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock50 : treeBlock 1600 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock51 : treeBlock 1632 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock52 : treeBlock 1664 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock53 : treeBlock 1696 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock54 : treeBlock 1728 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock55 : treeBlock 1760 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock56 : treeBlock 1792 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock57 : treeBlock 1824 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock58 : treeBlock 1856 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock59 : treeBlock 1888 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock60 : treeBlock 1920 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock61 : treeBlock 1952 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock62 : treeBlock 1984 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock63 : treeBlock 2016 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock64 : treeBlock 2048 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock65 : treeBlock 2080 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock66 : treeBlock 2112 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock67 : treeBlock 2144 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock68 : treeBlock 2176 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock69 : treeBlock 2208 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock70 : treeBlock 2240 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock71 : treeBlock 2272 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock72 : treeBlock 2304 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock73 : treeBlock 2336 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock74 : treeBlock 2368 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock75 : treeBlock 2400 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock76 : treeBlock 2432 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock77 : treeBlock 2464 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock78 : treeBlock 2496 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock79 : treeBlock 2528 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock80 : treeBlock 2560 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock81 : treeBlock 2592 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock82 : treeBlock 2624 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock83 : treeBlock 2656 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock84 : treeBlock 2688 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock85 : treeBlock 2720 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock86 : treeBlock 2752 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock87 : treeBlock 2784 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock88 : treeBlock 2816 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock89 : treeBlock 2848 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock90 : treeBlock 2880 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock91 : treeBlock 2912 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock92 : treeBlock 2944 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock93 : treeBlock 2976 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock94 : treeBlock 3008 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock95 : treeBlock 3040 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock96 : treeBlock 3072 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock97 : treeBlock 3104 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock98 : treeBlock 3136 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock99 : treeBlock 3168 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock100 : treeBlock 3200 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock101 : treeBlock 3232 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock102 : treeBlock 3264 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock103 : treeBlock 3296 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock104 : treeBlock 3328 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock105 : treeBlock 3360 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock106 : treeBlock 3392 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock107 : treeBlock 3424 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock108 : treeBlock 3456 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock109 : treeBlock 3488 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock110 : treeBlock 3520 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock111 : treeBlock 3552 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock112 : treeBlock 3584 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock113 : treeBlock 3616 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock114 : treeBlock 3648 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock115 : treeBlock 3680 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock116 : treeBlock 3712 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock117 : treeBlock 3744 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock118 : treeBlock 3776 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock119 : treeBlock 3808 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock120 : treeBlock 3840 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock121 : treeBlock 3872 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock122 : treeBlock 3904 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock123 : treeBlock 3936 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock124 : treeBlock 3968 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock125 : treeBlock 4000 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock126 : treeBlock 4032 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock127 : treeBlock 4064 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock128 : treeBlock 4096 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock129 : treeBlock 4128 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock130 : treeBlock 4160 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock131 : treeBlock 4192 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock132 : treeBlock 4224 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock133 : treeBlock 4256 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock134 : treeBlock 4288 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock135 : treeBlock 4320 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock136 : treeBlock 4352 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock137 : treeBlock 4384 32 checkNode = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeBlock138 : treeBlock 4416 26 checkNode = true := by
  decide +kernel

theorem nodeGroup0 : treeBlock 0 64 checkNode = true :=
  @treeBlock_merge 0 32 32 checkNode nodeBlock0 nodeBlock1

theorem nodeGroup1 : treeBlock 64 64 checkNode = true :=
  @treeBlock_merge 64 32 32 checkNode nodeBlock2 nodeBlock3

theorem nodeGroup2 : treeBlock 128 64 checkNode = true :=
  @treeBlock_merge 128 32 32 checkNode nodeBlock4 nodeBlock5

theorem nodeGroup3 : treeBlock 192 64 checkNode = true :=
  @treeBlock_merge 192 32 32 checkNode nodeBlock6 nodeBlock7

theorem nodeGroup4 : treeBlock 256 64 checkNode = true :=
  @treeBlock_merge 256 32 32 checkNode nodeBlock8 nodeBlock9

theorem nodeGroup5 : treeBlock 320 64 checkNode = true :=
  @treeBlock_merge 320 32 32 checkNode nodeBlock10 nodeBlock11

theorem nodeGroup6 : treeBlock 384 64 checkNode = true :=
  @treeBlock_merge 384 32 32 checkNode nodeBlock12 nodeBlock13

theorem nodeGroup7 : treeBlock 448 64 checkNode = true :=
  @treeBlock_merge 448 32 32 checkNode nodeBlock14 nodeBlock15

theorem nodeGroup8 : treeBlock 512 64 checkNode = true :=
  @treeBlock_merge 512 32 32 checkNode nodeBlock16 nodeBlock17

theorem nodeGroup9 : treeBlock 576 64 checkNode = true :=
  @treeBlock_merge 576 32 32 checkNode nodeBlock18 nodeBlock19

theorem nodeGroup10 : treeBlock 640 64 checkNode = true :=
  @treeBlock_merge 640 32 32 checkNode nodeBlock20 nodeBlock21

theorem nodeGroup11 : treeBlock 704 64 checkNode = true :=
  @treeBlock_merge 704 32 32 checkNode nodeBlock22 nodeBlock23

theorem nodeGroup12 : treeBlock 768 64 checkNode = true :=
  @treeBlock_merge 768 32 32 checkNode nodeBlock24 nodeBlock25

theorem nodeGroup13 : treeBlock 832 64 checkNode = true :=
  @treeBlock_merge 832 32 32 checkNode nodeBlock26 nodeBlock27

theorem nodeGroup14 : treeBlock 896 64 checkNode = true :=
  @treeBlock_merge 896 32 32 checkNode nodeBlock28 nodeBlock29

theorem nodeGroup15 : treeBlock 960 64 checkNode = true :=
  @treeBlock_merge 960 32 32 checkNode nodeBlock30 nodeBlock31

theorem nodeGroup16 : treeBlock 1024 64 checkNode = true :=
  @treeBlock_merge 1024 32 32 checkNode nodeBlock32 nodeBlock33

theorem nodeGroup17 : treeBlock 1088 64 checkNode = true :=
  @treeBlock_merge 1088 32 32 checkNode nodeBlock34 nodeBlock35

theorem nodeGroup18 : treeBlock 1152 64 checkNode = true :=
  @treeBlock_merge 1152 32 32 checkNode nodeBlock36 nodeBlock37

theorem nodeGroup19 : treeBlock 1216 64 checkNode = true :=
  @treeBlock_merge 1216 32 32 checkNode nodeBlock38 nodeBlock39

theorem nodeGroup20 : treeBlock 1280 64 checkNode = true :=
  @treeBlock_merge 1280 32 32 checkNode nodeBlock40 nodeBlock41

theorem nodeGroup21 : treeBlock 1344 64 checkNode = true :=
  @treeBlock_merge 1344 32 32 checkNode nodeBlock42 nodeBlock43

theorem nodeGroup22 : treeBlock 1408 64 checkNode = true :=
  @treeBlock_merge 1408 32 32 checkNode nodeBlock44 nodeBlock45

theorem nodeGroup23 : treeBlock 1472 64 checkNode = true :=
  @treeBlock_merge 1472 32 32 checkNode nodeBlock46 nodeBlock47

theorem nodeGroup24 : treeBlock 1536 64 checkNode = true :=
  @treeBlock_merge 1536 32 32 checkNode nodeBlock48 nodeBlock49

theorem nodeGroup25 : treeBlock 1600 64 checkNode = true :=
  @treeBlock_merge 1600 32 32 checkNode nodeBlock50 nodeBlock51

theorem nodeGroup26 : treeBlock 1664 64 checkNode = true :=
  @treeBlock_merge 1664 32 32 checkNode nodeBlock52 nodeBlock53

theorem nodeGroup27 : treeBlock 1728 64 checkNode = true :=
  @treeBlock_merge 1728 32 32 checkNode nodeBlock54 nodeBlock55

theorem nodeGroup28 : treeBlock 1792 64 checkNode = true :=
  @treeBlock_merge 1792 32 32 checkNode nodeBlock56 nodeBlock57

theorem nodeGroup29 : treeBlock 1856 64 checkNode = true :=
  @treeBlock_merge 1856 32 32 checkNode nodeBlock58 nodeBlock59

theorem nodeGroup30 : treeBlock 1920 64 checkNode = true :=
  @treeBlock_merge 1920 32 32 checkNode nodeBlock60 nodeBlock61

theorem nodeGroup31 : treeBlock 1984 64 checkNode = true :=
  @treeBlock_merge 1984 32 32 checkNode nodeBlock62 nodeBlock63

theorem nodeGroup32 : treeBlock 2048 64 checkNode = true :=
  @treeBlock_merge 2048 32 32 checkNode nodeBlock64 nodeBlock65

theorem nodeGroup33 : treeBlock 2112 64 checkNode = true :=
  @treeBlock_merge 2112 32 32 checkNode nodeBlock66 nodeBlock67

theorem nodeGroup34 : treeBlock 2176 64 checkNode = true :=
  @treeBlock_merge 2176 32 32 checkNode nodeBlock68 nodeBlock69

theorem nodeGroup35 : treeBlock 2240 64 checkNode = true :=
  @treeBlock_merge 2240 32 32 checkNode nodeBlock70 nodeBlock71

theorem nodeGroup36 : treeBlock 2304 64 checkNode = true :=
  @treeBlock_merge 2304 32 32 checkNode nodeBlock72 nodeBlock73

theorem nodeGroup37 : treeBlock 2368 64 checkNode = true :=
  @treeBlock_merge 2368 32 32 checkNode nodeBlock74 nodeBlock75

theorem nodeGroup38 : treeBlock 2432 64 checkNode = true :=
  @treeBlock_merge 2432 32 32 checkNode nodeBlock76 nodeBlock77

theorem nodeGroup39 : treeBlock 2496 64 checkNode = true :=
  @treeBlock_merge 2496 32 32 checkNode nodeBlock78 nodeBlock79

theorem nodeGroup40 : treeBlock 2560 64 checkNode = true :=
  @treeBlock_merge 2560 32 32 checkNode nodeBlock80 nodeBlock81

theorem nodeGroup41 : treeBlock 2624 64 checkNode = true :=
  @treeBlock_merge 2624 32 32 checkNode nodeBlock82 nodeBlock83

theorem nodeGroup42 : treeBlock 2688 64 checkNode = true :=
  @treeBlock_merge 2688 32 32 checkNode nodeBlock84 nodeBlock85

theorem nodeGroup43 : treeBlock 2752 64 checkNode = true :=
  @treeBlock_merge 2752 32 32 checkNode nodeBlock86 nodeBlock87

theorem nodeGroup44 : treeBlock 2816 64 checkNode = true :=
  @treeBlock_merge 2816 32 32 checkNode nodeBlock88 nodeBlock89

theorem nodeGroup45 : treeBlock 2880 64 checkNode = true :=
  @treeBlock_merge 2880 32 32 checkNode nodeBlock90 nodeBlock91

theorem nodeGroup46 : treeBlock 2944 64 checkNode = true :=
  @treeBlock_merge 2944 32 32 checkNode nodeBlock92 nodeBlock93

theorem nodeGroup47 : treeBlock 3008 64 checkNode = true :=
  @treeBlock_merge 3008 32 32 checkNode nodeBlock94 nodeBlock95

theorem nodeGroup48 : treeBlock 3072 64 checkNode = true :=
  @treeBlock_merge 3072 32 32 checkNode nodeBlock96 nodeBlock97

theorem nodeGroup49 : treeBlock 3136 64 checkNode = true :=
  @treeBlock_merge 3136 32 32 checkNode nodeBlock98 nodeBlock99

theorem nodeGroup50 : treeBlock 3200 64 checkNode = true :=
  @treeBlock_merge 3200 32 32 checkNode nodeBlock100 nodeBlock101

theorem nodeGroup51 : treeBlock 3264 64 checkNode = true :=
  @treeBlock_merge 3264 32 32 checkNode nodeBlock102 nodeBlock103

theorem nodeGroup52 : treeBlock 3328 64 checkNode = true :=
  @treeBlock_merge 3328 32 32 checkNode nodeBlock104 nodeBlock105

theorem nodeGroup53 : treeBlock 3392 64 checkNode = true :=
  @treeBlock_merge 3392 32 32 checkNode nodeBlock106 nodeBlock107

theorem nodeGroup54 : treeBlock 3456 64 checkNode = true :=
  @treeBlock_merge 3456 32 32 checkNode nodeBlock108 nodeBlock109

theorem nodeGroup55 : treeBlock 3520 64 checkNode = true :=
  @treeBlock_merge 3520 32 32 checkNode nodeBlock110 nodeBlock111

theorem nodeGroup56 : treeBlock 3584 64 checkNode = true :=
  @treeBlock_merge 3584 32 32 checkNode nodeBlock112 nodeBlock113

theorem nodeGroup57 : treeBlock 3648 64 checkNode = true :=
  @treeBlock_merge 3648 32 32 checkNode nodeBlock114 nodeBlock115

theorem nodeGroup58 : treeBlock 3712 64 checkNode = true :=
  @treeBlock_merge 3712 32 32 checkNode nodeBlock116 nodeBlock117

theorem nodeGroup59 : treeBlock 3776 64 checkNode = true :=
  @treeBlock_merge 3776 32 32 checkNode nodeBlock118 nodeBlock119

theorem nodeGroup60 : treeBlock 3840 64 checkNode = true :=
  @treeBlock_merge 3840 32 32 checkNode nodeBlock120 nodeBlock121

theorem nodeGroup61 : treeBlock 3904 64 checkNode = true :=
  @treeBlock_merge 3904 32 32 checkNode nodeBlock122 nodeBlock123

theorem nodeGroup62 : treeBlock 3968 64 checkNode = true :=
  @treeBlock_merge 3968 32 32 checkNode nodeBlock124 nodeBlock125

theorem nodeGroup63 : treeBlock 4032 64 checkNode = true :=
  @treeBlock_merge 4032 32 32 checkNode nodeBlock126 nodeBlock127

theorem nodeGroup64 : treeBlock 4096 64 checkNode = true :=
  @treeBlock_merge 4096 32 32 checkNode nodeBlock128 nodeBlock129

theorem nodeGroup65 : treeBlock 4160 64 checkNode = true :=
  @treeBlock_merge 4160 32 32 checkNode nodeBlock130 nodeBlock131

theorem nodeGroup66 : treeBlock 4224 64 checkNode = true :=
  @treeBlock_merge 4224 32 32 checkNode nodeBlock132 nodeBlock133

theorem nodeGroup67 : treeBlock 4288 64 checkNode = true :=
  @treeBlock_merge 4288 32 32 checkNode nodeBlock134 nodeBlock135

theorem nodeGroup68 : treeBlock 4352 64 checkNode = true :=
  @treeBlock_merge 4352 32 32 checkNode nodeBlock136 nodeBlock137

theorem nodeGroup69 : treeBlock 0 128 checkNode = true :=
  @treeBlock_merge 0 64 64 checkNode nodeGroup0 nodeGroup1

theorem nodeGroup70 : treeBlock 128 128 checkNode = true :=
  @treeBlock_merge 128 64 64 checkNode nodeGroup2 nodeGroup3

theorem nodeGroup71 : treeBlock 256 128 checkNode = true :=
  @treeBlock_merge 256 64 64 checkNode nodeGroup4 nodeGroup5

theorem nodeGroup72 : treeBlock 384 128 checkNode = true :=
  @treeBlock_merge 384 64 64 checkNode nodeGroup6 nodeGroup7

theorem nodeGroup73 : treeBlock 512 128 checkNode = true :=
  @treeBlock_merge 512 64 64 checkNode nodeGroup8 nodeGroup9

theorem nodeGroup74 : treeBlock 640 128 checkNode = true :=
  @treeBlock_merge 640 64 64 checkNode nodeGroup10 nodeGroup11

theorem nodeGroup75 : treeBlock 768 128 checkNode = true :=
  @treeBlock_merge 768 64 64 checkNode nodeGroup12 nodeGroup13

theorem nodeGroup76 : treeBlock 896 128 checkNode = true :=
  @treeBlock_merge 896 64 64 checkNode nodeGroup14 nodeGroup15

theorem nodeGroup77 : treeBlock 1024 128 checkNode = true :=
  @treeBlock_merge 1024 64 64 checkNode nodeGroup16 nodeGroup17

theorem nodeGroup78 : treeBlock 1152 128 checkNode = true :=
  @treeBlock_merge 1152 64 64 checkNode nodeGroup18 nodeGroup19

theorem nodeGroup79 : treeBlock 1280 128 checkNode = true :=
  @treeBlock_merge 1280 64 64 checkNode nodeGroup20 nodeGroup21

theorem nodeGroup80 : treeBlock 1408 128 checkNode = true :=
  @treeBlock_merge 1408 64 64 checkNode nodeGroup22 nodeGroup23

theorem nodeGroup81 : treeBlock 1536 128 checkNode = true :=
  @treeBlock_merge 1536 64 64 checkNode nodeGroup24 nodeGroup25

theorem nodeGroup82 : treeBlock 1664 128 checkNode = true :=
  @treeBlock_merge 1664 64 64 checkNode nodeGroup26 nodeGroup27

theorem nodeGroup83 : treeBlock 1792 128 checkNode = true :=
  @treeBlock_merge 1792 64 64 checkNode nodeGroup28 nodeGroup29

theorem nodeGroup84 : treeBlock 1920 128 checkNode = true :=
  @treeBlock_merge 1920 64 64 checkNode nodeGroup30 nodeGroup31

theorem nodeGroup85 : treeBlock 2048 128 checkNode = true :=
  @treeBlock_merge 2048 64 64 checkNode nodeGroup32 nodeGroup33

theorem nodeGroup86 : treeBlock 2176 128 checkNode = true :=
  @treeBlock_merge 2176 64 64 checkNode nodeGroup34 nodeGroup35

theorem nodeGroup87 : treeBlock 2304 128 checkNode = true :=
  @treeBlock_merge 2304 64 64 checkNode nodeGroup36 nodeGroup37

theorem nodeGroup88 : treeBlock 2432 128 checkNode = true :=
  @treeBlock_merge 2432 64 64 checkNode nodeGroup38 nodeGroup39

theorem nodeGroup89 : treeBlock 2560 128 checkNode = true :=
  @treeBlock_merge 2560 64 64 checkNode nodeGroup40 nodeGroup41

theorem nodeGroup90 : treeBlock 2688 128 checkNode = true :=
  @treeBlock_merge 2688 64 64 checkNode nodeGroup42 nodeGroup43

theorem nodeGroup91 : treeBlock 2816 128 checkNode = true :=
  @treeBlock_merge 2816 64 64 checkNode nodeGroup44 nodeGroup45

theorem nodeGroup92 : treeBlock 2944 128 checkNode = true :=
  @treeBlock_merge 2944 64 64 checkNode nodeGroup46 nodeGroup47

theorem nodeGroup93 : treeBlock 3072 128 checkNode = true :=
  @treeBlock_merge 3072 64 64 checkNode nodeGroup48 nodeGroup49

theorem nodeGroup94 : treeBlock 3200 128 checkNode = true :=
  @treeBlock_merge 3200 64 64 checkNode nodeGroup50 nodeGroup51

theorem nodeGroup95 : treeBlock 3328 128 checkNode = true :=
  @treeBlock_merge 3328 64 64 checkNode nodeGroup52 nodeGroup53

theorem nodeGroup96 : treeBlock 3456 128 checkNode = true :=
  @treeBlock_merge 3456 64 64 checkNode nodeGroup54 nodeGroup55

theorem nodeGroup97 : treeBlock 3584 128 checkNode = true :=
  @treeBlock_merge 3584 64 64 checkNode nodeGroup56 nodeGroup57

theorem nodeGroup98 : treeBlock 3712 128 checkNode = true :=
  @treeBlock_merge 3712 64 64 checkNode nodeGroup58 nodeGroup59

theorem nodeGroup99 : treeBlock 3840 128 checkNode = true :=
  @treeBlock_merge 3840 64 64 checkNode nodeGroup60 nodeGroup61

theorem nodeGroup100 : treeBlock 3968 128 checkNode = true :=
  @treeBlock_merge 3968 64 64 checkNode nodeGroup62 nodeGroup63

theorem nodeGroup101 : treeBlock 4096 128 checkNode = true :=
  @treeBlock_merge 4096 64 64 checkNode nodeGroup64 nodeGroup65

theorem nodeGroup102 : treeBlock 4224 128 checkNode = true :=
  @treeBlock_merge 4224 64 64 checkNode nodeGroup66 nodeGroup67

theorem nodeGroup103 : treeBlock 4352 90 checkNode = true :=
  @treeBlock_merge 4352 64 26 checkNode nodeGroup68 nodeBlock138

theorem nodeGroup104 : treeBlock 0 256 checkNode = true :=
  @treeBlock_merge 0 128 128 checkNode nodeGroup69 nodeGroup70

theorem nodeGroup105 : treeBlock 256 256 checkNode = true :=
  @treeBlock_merge 256 128 128 checkNode nodeGroup71 nodeGroup72

theorem nodeGroup106 : treeBlock 512 256 checkNode = true :=
  @treeBlock_merge 512 128 128 checkNode nodeGroup73 nodeGroup74

theorem nodeGroup107 : treeBlock 768 256 checkNode = true :=
  @treeBlock_merge 768 128 128 checkNode nodeGroup75 nodeGroup76

theorem nodeGroup108 : treeBlock 1024 256 checkNode = true :=
  @treeBlock_merge 1024 128 128 checkNode nodeGroup77 nodeGroup78

theorem nodeGroup109 : treeBlock 1280 256 checkNode = true :=
  @treeBlock_merge 1280 128 128 checkNode nodeGroup79 nodeGroup80

theorem nodeGroup110 : treeBlock 1536 256 checkNode = true :=
  @treeBlock_merge 1536 128 128 checkNode nodeGroup81 nodeGroup82

theorem nodeGroup111 : treeBlock 1792 256 checkNode = true :=
  @treeBlock_merge 1792 128 128 checkNode nodeGroup83 nodeGroup84

theorem nodeGroup112 : treeBlock 2048 256 checkNode = true :=
  @treeBlock_merge 2048 128 128 checkNode nodeGroup85 nodeGroup86

theorem nodeGroup113 : treeBlock 2304 256 checkNode = true :=
  @treeBlock_merge 2304 128 128 checkNode nodeGroup87 nodeGroup88

theorem nodeGroup114 : treeBlock 2560 256 checkNode = true :=
  @treeBlock_merge 2560 128 128 checkNode nodeGroup89 nodeGroup90

theorem nodeGroup115 : treeBlock 2816 256 checkNode = true :=
  @treeBlock_merge 2816 128 128 checkNode nodeGroup91 nodeGroup92

theorem nodeGroup116 : treeBlock 3072 256 checkNode = true :=
  @treeBlock_merge 3072 128 128 checkNode nodeGroup93 nodeGroup94

theorem nodeGroup117 : treeBlock 3328 256 checkNode = true :=
  @treeBlock_merge 3328 128 128 checkNode nodeGroup95 nodeGroup96

theorem nodeGroup118 : treeBlock 3584 256 checkNode = true :=
  @treeBlock_merge 3584 128 128 checkNode nodeGroup97 nodeGroup98

theorem nodeGroup119 : treeBlock 3840 256 checkNode = true :=
  @treeBlock_merge 3840 128 128 checkNode nodeGroup99 nodeGroup100

theorem nodeGroup120 : treeBlock 4096 256 checkNode = true :=
  @treeBlock_merge 4096 128 128 checkNode nodeGroup101 nodeGroup102

theorem nodeGroup121 : treeBlock 0 512 checkNode = true :=
  @treeBlock_merge 0 256 256 checkNode nodeGroup104 nodeGroup105

theorem nodeGroup122 : treeBlock 512 512 checkNode = true :=
  @treeBlock_merge 512 256 256 checkNode nodeGroup106 nodeGroup107

theorem nodeGroup123 : treeBlock 1024 512 checkNode = true :=
  @treeBlock_merge 1024 256 256 checkNode nodeGroup108 nodeGroup109

theorem nodeGroup124 : treeBlock 1536 512 checkNode = true :=
  @treeBlock_merge 1536 256 256 checkNode nodeGroup110 nodeGroup111

theorem nodeGroup125 : treeBlock 2048 512 checkNode = true :=
  @treeBlock_merge 2048 256 256 checkNode nodeGroup112 nodeGroup113

theorem nodeGroup126 : treeBlock 2560 512 checkNode = true :=
  @treeBlock_merge 2560 256 256 checkNode nodeGroup114 nodeGroup115

theorem nodeGroup127 : treeBlock 3072 512 checkNode = true :=
  @treeBlock_merge 3072 256 256 checkNode nodeGroup116 nodeGroup117

theorem nodeGroup128 : treeBlock 3584 512 checkNode = true :=
  @treeBlock_merge 3584 256 256 checkNode nodeGroup118 nodeGroup119

theorem nodeGroup129 : treeBlock 4096 346 checkNode = true :=
  @treeBlock_merge 4096 256 90 checkNode nodeGroup120 nodeGroup103

theorem nodeGroup130 : treeBlock 0 1024 checkNode = true :=
  @treeBlock_merge 0 512 512 checkNode nodeGroup121 nodeGroup122

theorem nodeGroup131 : treeBlock 1024 1024 checkNode = true :=
  @treeBlock_merge 1024 512 512 checkNode nodeGroup123 nodeGroup124

theorem nodeGroup132 : treeBlock 2048 1024 checkNode = true :=
  @treeBlock_merge 2048 512 512 checkNode nodeGroup125 nodeGroup126

theorem nodeGroup133 : treeBlock 3072 1024 checkNode = true :=
  @treeBlock_merge 3072 512 512 checkNode nodeGroup127 nodeGroup128

theorem nodeGroup134 : treeBlock 0 2048 checkNode = true :=
  @treeBlock_merge 0 1024 1024 checkNode nodeGroup130 nodeGroup131

theorem nodeGroup135 : treeBlock 2048 2048 checkNode = true :=
  @treeBlock_merge 2048 1024 1024 checkNode nodeGroup132 nodeGroup133

theorem nodeGroup136 : treeBlock 0 4096 checkNode = true :=
  @treeBlock_merge 0 2048 2048 checkNode nodeGroup134 nodeGroup135

theorem nodeGroup137 : treeBlock 0 4442 checkNode = true :=
  @treeBlock_merge 0 4096 346 checkNode nodeGroup136 nodeGroup129

theorem lowerStock : Lower (fullMask 25) stock target.toNat 9 := by
  have autos : DagMovesOK (fullMask 25) target.toNat 25 moves :=
    dagMovesOfCheck (by decide +kernel)
  have known : Known [] := fun _ h => False.elim (List.not_mem_nil h)
  apply lowerDag (fuel := 8) _ _ _ _ autos _ _ _ known _ rootOK nodeGroup137
  · unfold Masked
    decide +kernel
  · unfold Masked
    decide +kernel
  · unfold properWord
    decide +kernel
  · intro c h
    cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp

def pairAt (r : Fin 25) : Fin 5 × Fin 5 :=
  (⟨r.val / 5, by omega⟩, ⟨r.val % 5, by omega⟩)

theorem tableRow : ∀ r : Fin 25,
    (raw.map fun v => v.getLsbD r.val) = oneEach (pairAt r).1 (pairAt r).2 := by
  decide +kernel

theorem goalRow : ∀ r : Fin 25,
    target.getLsbD r.val =
      Nat.testBit 11767939 (5 * (pairAt r).1.val + (pairAt r).2.val) := by
  decide +kernel

theorem stockContains : (raw.map BitVec.toNat).all (fun v => stock.contains v) = true := by
  decide +kernel

theorem lower (C : Circuit) (hfan : FanInTwo C)
    (hr : Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 11767939 (5 * i.val + j.val)) C) : 9 ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = target := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let row : Fin 25 := ⟨j, hj⟩
    have hbits := hcsFoldBits raw row C.gates hfan
    have hv := hr (pairAt row).1 (pairAt row).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (oneEach (pairAt row).1 (pairAt row).2)).getD C.output false = _ at hv
    rw [← tableRow row, ← hbits] at hv
    change (eb.getD C.output 0).getLsbD row.val = target.getLsbD row.val
    rw [goalRow row, hcsGetDBit]
    exact hv
  have supplies : raw.map BitVec.toNat ⊆ stock := by
    intro w hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp stockContains w hw)
  have av : AvailableWord (fullMask 25) (vs ++ stock) target.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v =>
      apply Or.inr
      apply Or.inr
      have hv := sub v (List.mem_of_getElem? h)
      rcases List.mem_append.mp hv with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (supplies hx)
  have built' : WordBuilds (fullMask 25) stock vs :=
    buildsWeaken (fun _ h => Or.inr (Or.inr (supplies h))) built
  simpa [Circuit.size, len] using lowerStock vs built' av


def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 6]⟩,
    ⟨.and, [12, 11]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [10]⟩,
    ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [13, 17]⟩], 18⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧
    C.size ≤ 9 ∧ Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_123711__k9

theorem PEqualNP.Outside.V_meta_123711__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123711__k9.upper,
    fun C hfan _ hr => PEqualNP.Outside.V_meta_123711__k9.lower C hfan hr⟩
