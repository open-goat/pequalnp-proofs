import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111036__k12_aux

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
    rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    rectW (chartWord chart w))
  have partition : Part (ws.map part) := by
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
      have bit := rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := avOK1_sound partition
  simpa only [rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : rectOK1 (ws.map (chartWord chart)) = true := by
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
           chart.any (fun c => !rectOK1 (ws.map (chartWord c)))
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
    have noChart : chart.any (fun c => !rectOK1 (ws.map (chartWord c))) = false := by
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

def d0Mask : Word := 0x11111111111111111111111111111111
def d0Goal : Word := 0x11111100111110001111110010000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [14360, 276500, 538636, 806920, 1087500]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[28, 76, 44, 48, 52, 40, 80, 84, 88, 104, 56, 108, 12, 20, 24, 72, 32, 36, 68, 16, 96, 100, 8, 64], rfl⟩
def d0Sample : DagSample := (0x241a090280c160283420140884c0a1502030120d0482c08140182c100c0402824130184c040a0181c0a070301c, 20)
def d0Links : DagLinks := dagLookupLinks 0xe0d1c1c0b1b0b0b09290901801 0x16030b6285014298d120488c383c9a9a4b0ac4043141815080382010001f 8 4 12 4 1 6
def d0Data : Forest := fun i => decodeNode 4 16 0x628a63440244c381935192c16201314102a100e1008101f0 i
def d0Tags := dagTraceTags d0Mask 20 (dagTagBases d0Stock 0xae230d1dc83ba87e457f16d37 0xcc02000cc033203e013d16d16 20) 6 d0Data
def d0States := dagTrace d0Mask d0Stock 6 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNode d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 12 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 6 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 12 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 12 d0Check = true := by decide +kernel
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 12 d0States d0Moves d0Links 0) d0Stock 6 = true := d0RootAll
theorem d0Known : Known d0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d0Autos _ _ _ d0Known _ d0Roots d0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d0Fact : Bound := (d0Mask, d0Stock, 7, d0Goal)

def d1Mask : Word := 0x44444444444444444444444444444444
def d1Goal : Word := 0x44444444444444444444440040000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [15386, 277526, 539662, 807946, 1082370]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[30, 42, 46, 50, 54, 58, 66, 70, 74, 78, 82, 86, 14, 22, 26, 34, 38, 10, 18, 6, 2, 14, 22, 26], rfl⟩
def d1Sample : DagSample := (0x4442091081c4e0b0d8144a090c84c36130b80c46070b84432110a80442050a81c1e0b078341e, 17)
def d1Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d1Data : Forest := fun i => decodeNode 1 6 0x3e i
def d1Tags := dagTraceTags d1Mask 17 (dagTagBases d1Stock 0x1d11017740b11ca55e6787 0x83302a00ca11a6786 17) 5 d1Data
def d1States := dagTrace d1Mask d1Stock 5 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNode d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 1 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 5 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 1 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_0 : treeBlock 0 1 d1Check = true := by decide +kernel
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 1 d1States d1Moves d1Links 0) d1Stock 5 = true := d1RootAll
theorem d1Known : Known d1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Lower : Lower d1Mask d1Stock d1Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d1Autos _ _ _ d1Known _ d1Roots d1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d1Fact : Bound := (d1Mask, d1Stock, 6, d1Goal)

def d2Mask : Word := 0x50505050505050505050505050505050
def d2Goal : Word := 0x50505040505050405050500050000000
def d2Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [35908, 276500, 538636, 808972, 1084422]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[28, 30, 44, 46, 52, 54, 70, 76, 84, 102, 86, 78, 12, 14, 20, 22, 38, 68, 100, 36, 6, 4, 12, 14], rfl⟩
def d2Sample : DagSample := (0x131984c4622150884c0a1502c36130d84c2e071382834120d0482c061301c2e070782c1e321980c46060b0181c0a0708846, 22)
def d2Links : DagLinks := dagLookupLinks 0x1309844a02f178385c0e07038166b0582c03401 0xf01c38040f628398a0d024364d0c01c2c040ac38264d8892c1d880631f14c5040320c078201204020001f 9 4 12 5 1 6
def d2Data : Forest := fun i => decodeNode 4 16 0x628d628c934501c50105c381936192c1620131f13141032101e10121008101f0 i
def d2Tags := dagTraceTags d2Mask 22 (dagTagBases d2Stock 0x3e22318774a0b98c6119f3b1e1f1 0xc0021c3308031042008e331e1d0 22) 6 d2Data
def d2States := dagTrace d2Mask d2Stock 6 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNode d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 16 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 6 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 16 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 16 d2Check = true := by decide +kernel
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 16 d2States d2Moves d2Links 0) d2Stock 6 = true := d2RootAll
theorem d2Known : Known d2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d2Autos _ _ _ d2Known _ d2Roots d2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d2Fact : Bound := (d2Mask, d2Stock, 7, d2Goal)

def d3Mask : Word := 0x55005500550055005500550055005500
def d3Goal : Word := 0x55005500550054005500550050000000
def d3Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [37960, 276504, 538636, 806920, 1086474]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[28, 30, 74, 76, 88, 46, 56, 58, 40, 42, 78, 44, 72, 14, 24, 26, 12, 10, 8, 72, 14, 24, 26, 12], rfl⟩
def d3Sample : DagSample := (0x90280c0e03058070b81c4e060b0905824130184c050a81c1e0d078144a040a0181c0c070904a, 17)
def d3Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d3Data : Forest := fun i => decodeNode 1 6 0x3e i
def d3Tags := dagTraceTags d3Mask 17 (dagTagBases d3Stock 0x5711d4443119876cc30f1 0x10601000030088728830f0 17) 5 d3Data
def d3States := dagTrace d3Mask d3Stock 5 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNode d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 1 d3States d3Moves d3Links d3Sample d3Tags
def d3RootAt (token : Nat) : Bool :=
  let s := rootState d3Stock 5 token
  !dagAllowedRoot d3Witnesses s.2.1 || dagLocal d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) s ||
  dagRef 1 d3States d3Moves d3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3RootAll : treeBlock 0 32 d3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_0 : treeBlock 0 1 d3Check = true := by decide +kernel
theorem d3Roots : dagCheckRoots d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) d3Witnesses (dagRef 1 d3States d3Moves d3Links 0) d3Stock 5 = true := d3RootAll
theorem d3Known : Known d3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Lower : Lower d3Mask d3Stock d3Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d3Autos _ _ _ d3Known _ d3Roots d3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d3Fact : Bound := (d3Mask, d3Stock, 6, d3Goal)

def d4Mask : Word := 0x555555550000000055555555
def d4Goal : Word := 0x555554440000000050000000
def d4Stock : List Word := [0x444444440000000044444444, 0x505050500000000050505050, 0x550055000000000055005500, 0x555500000000000055550000, 0x555555550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [33856, 276504, 538644, 800780, 1082370]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[28, 30, 76, 70, 74, 66, 80, 84, 88, 78, 86, 82, 68, 72, 20, 22, 24, 26, 64, 12, 14, 6, 16, 18], rfl⟩
def d4Sample : DagSample := (0xb118184c22150144a20140884c24130904a031181c1e0b078341e22118044206070281c0c0708042, 18)
def d4Links : DagLinks := dagLookupLinks 0x119 0xe3001f 3 1 10 2 1 3
def d4Data : Forest := fun i => decodeNode 1 11 0x31883e i
def d4Tags := dagTraceTags d4Mask 18 (dagTagBases d4Stock 0x3fe31287395dcee6fba47f1 0xbc21803194d4ae4eb243d0 18) 5 d4Data
def d4States := dagTrace d4Mask d4Stock 5 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNode d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 2 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 5 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 2 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 2 d4Check = true := by decide +kernel
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 2 d4States d4Moves d4Links 0) d4Stock 5 = true := d4RootAll
theorem d4Known : Known d4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Lower : Lower d4Mask d4Stock d4Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d4Autos _ _ _ d4Known _ d4Roots d4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d4Fact : Bound := (d4Mask, d4Stock, 6, d4Goal)

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555544555554445555550050000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [33856, 276504, 538644, 800780, 1069064, 1344514]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact]
def c0Chart : Option RowChart := some ⟨[28, 30, 76, 42, 44, 46, 48, 50, 52, 54, 66, 70, 72, 14, 20, 22, 24, 26, 34, 38, 68, 12, 96, 100], rfl⟩
def c0Sample : DagSample := (0x28302416030580c0e09068111884442201402050300c0884c080c0184c070b84432110a8c06205128182c100c0402824130904a03118142a070782c1e0d078884601108102806070281c0c0708042, 35)
def c0Links : DagLinks := dagLookupLinks 0x2c0580b01602c0580ae3586a8d41a6348688d109e53c270ce09c1346594b09612c250ca0941282504829011c6384618a314211c208050020040080100200400800e99b9b255aab05602b14e89c130a242d83dc0f001 0x78660eccd1c99a3a33472678e0041b808380406e068d0c91998c3633666634d4d21a3243233466690bc04194a13134c60680b8071781b2e02657e889b0e11c96206262a66cb404554a0ac6493e634afd112e1c2292c3cc4c50cd95620a96495069074c68901427940226689bd112e1c2192c38c4c919391fa222c384325840ca907a21fc433d8707650ce4961b3373466c64cacc193973141e05458048afa214c382727c499088b10103141e01c3bd146fa20cc43178702a50c4c9f889370f25a1a4b02b1f8462706c4008c6808150003f 11 4 12 6 1 6
def c0Data : Forest := fun i => decodeNode 6 18 0xcc37334d8cd3433ccc102f034bccda93489592203487a509b34c64d0190365c099701139924df4433104b6492cd20b9402bd107c381d9385f44130e0492c13d103c430f0e039430e4b033370ccd8332b0cc9c33140c0483f440b0e0293e09908262008c50200e0bd141f440710c1c380650c193f064dc192d064b0163f0589c162004c68102a040fc0 i
def c0Tags := dagTraceTags c0Mask 35 (dagTagBases c0Stock 0x1bea31c30ce2bdc410f1d21071cf05adde7800b095e70303e1fe1 0x1258218208321cc000b0900030cf018cda6a00b085a60303a0fa0 35) 8 c0Data
def c0States := dagTrace c0Mask c0Stock 8 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNode c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 61 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 8 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 61 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_0 : treeBlock 0 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_32 : treeBlock 32 29 c0Check = true := by decide +kernel
theorem c0Mrg_0_0 : treeBlock 0 61 c0Check = true := @treeBlock_merge 0 32 29 c0Check c0Blk_0 c0Blk_32
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 61 c0States c0Moves c0Links 0) c0Stock 8 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 9, c0Goal)

def d5Mask : Word := 0x22222222222222222222222222222222
def d5Goal : Word := 0x22222220222220202222220020002000
def d5Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [6665, 268805, 549409, 807433, 1083909]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[13, 29, 41, 49, 53, 69, 81, 89, 101, 105, 85, 45, 21, 25, 37, 73, 97, 33, 17, 65, 5, 9, 1, 21], rfl⟩
def d5Sample : DagSample := (0x9269129949229309a4c2650c9643239249644a2d249342a550a8d48251108a48245089442231128d42a1d0c8740a45048a4423102834120d, 25)
def d5Links : DagLinks := dagLookupLinks 0x30c30c30341 0x5c38492c362023141008001f 6 3 12 3 1 5
def d5Data : Forest := fun i => decodeNode 1 13 0x30e325962098a402203e i
def d5Tags := dagTraceTags d5Mask 25 (dagTagBases d5Stock 0x1bad610fa94c6039cf92df10d691e4f3 0x17294005884420318d829d00528160d2 25) 6 d5Data
def d5States := dagTrace d5Mask d5Stock 6 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNode d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 6 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 6 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 6 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 6 d5Check = true := by decide +kernel
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 6 d5States d5Moves d5Links 0) d5Stock 6 = true := d5RootAll
theorem d5Known : Known d5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Lower : Lower d5Mask d5Stock d5Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d5Autos _ _ _ d5Known _ d5Roots d5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d5Fact : Bound := (d5Mask, d5Stock, 7, d5Goal)

def d6Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d6Goal : Word := 0xaa00a800aa00a800aa008000800080
def d6Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [3589, 265731, 549409, 811537, 1082883]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[7, 23, 39, 49, 51, 53, 67, 69, 81, 99, 101, 83, 19, 21, 35, 37, 65, 97, 3, 5, 17, 33, 1, 19], rfl⟩
def d6Sample : DagSample := (0x1291446631190c26532094482452090c22510a8d44a351189c4a27029142633118cc26170a85c0643088c442310181c0a07, 22)
def d6Links : DagLinks := dagLookupLinks 0x14285093220c08100781 0x12c6086343e1c1a4d8b25846251b1008c502010001f 7 3 12 4 1 5
def d6Data : Forest := fun i => decodeNode 3 15 0x18c3b1a5c38326c64b0b1296202628402080f8 i
def d6Tags := dagTraceTags d6Mask 22 (dagTagBases d6Stock 0x3fc21040f630671ec84f98dc8df3 0x38000e072104616880d885c09d2 22) 6 d6Data
def d6States := dagTrace d6Mask d6Stock 6 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNode d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 10 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 6 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 10 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Blk_0 : treeBlock 0 10 d6Check = true := by decide +kernel
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 10 d6States d6Moves d6Links 0) d6Stock 6 = true := d6RootAll
theorem d6Known : Known d6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Lower : Lower d6Mask d6Stock d6Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d6Autos _ _ _ d6Known _ d6Roots d6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d6Fact : Bound := (d6Mask, d6Stock, 7, d6Goal)

def d7Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
def d7Goal : Word := 0xaaa80000a8a80000aa800000a080
def d7Stock : List Word := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [3589, 265731, 530949, 807433, 1082883]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[7, 13, 39, 41, 43, 67, 69, 75, 99, 101, 105, 45, 5, 11, 35, 37, 73, 97, 65, 9, 3, 33, 1, 5], rfl⟩
def d7Sample : DagSample := (0x30914c269209144663128b446272492c164b249a4462b0583c824302914162b108a4120d1289c0643048a40a0d0181c0a07, 22)
def d7Links : DagLinks := dagLookupLinks 0x142850a1264418100781 0x1263886243e1c1a4b0ac4a4620199488c502010001f 7 3 12 4 1 5
def d7Data : Forest := fun i => decodeNode 3 15 0xc733124c3832585894b1013292628402080f8 i
def d7Tags := dagTraceTags d7Mask 22 (dagTagBases d7Stock 0x3ce6105cc6a12f9ccac299c5dd33 0x38a400dc42800e94808089455912 22) 6 d7Data
def d7States := dagTrace d7Mask d7Stock 6 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNode d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 10 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 6 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 10 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 10 d7Check = true := by decide +kernel
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 10 d7States d7Moves d7Links 0) d7Stock 6 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d7Autos _ _ _ d7Known _ d7Roots d7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d7Fact : Bound := (d7Mask, d7Stock, 7, d7Goal)

def d8Mask : Word := 0xaaaaaaaa00000000aaaaaaaa
def d8Goal : Word := 0xaaaaa8a800000000a080a080
def d8Stock : List Word := [0x888888880000000088888888, 0xa0a0a0a000000000a0a0a0a0, 0xaa00aa0000000000aa00aa00, 0xaaaa000000000000aaaa0000, 0xaaaaaaaa0000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [3589, 265731, 530949, 827969, 1082883]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[7, 13, 23, 29, 67, 69, 75, 81, 89, 77, 31, 83, 5, 21, 65, 73, 3, 25, 27, 11, 19, 9, 17, 1], rfl⟩
def d8Sample : DagSample := (0x894426172492c164b0583c82430291492590a874120d0a85c0643209440a0d0181c0a07, 16)
def d8Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d8Data : Forest := fun i => decodeNode 1 6 0x3e i
def d8Tags := dagTraceTags d8Mask 16 (dagTagBases d8Stock 0xb718c1a839c44ae77c33 0x2508c0a0394002a55812 16) 5 d8Data
def d8States := dagTrace d8Mask d8Stock 5 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNode d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 1 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 5 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 1 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 1 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 1 d8States d8Moves d8Links 0) d8Stock 5 = true := d8RootAll
theorem d8Known : Known d8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Lower : Lower d8Mask d8Stock d8Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d8Autos _ _ _ d8Known _ d8Roots d8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d8Fact : Bound := (d8Mask, d8Stock, 6, d8Goal)

def d9Mask : Word := 0xaaaaaaaa00000000aaaaaaaa00000000
def d9Goal : Word := 0xaaaaaaa800000000aaaaaa8000000000
def d9Stock : List Word := [0x88888888000000008888888800000000, 0xa0a0a0a000000000a0a0a0a000000000, 0xaa00aa0000000000aa00aa0000000000, 0xaaaa000000000000aaaa000000000000, 0xaaaaaaaa000000000000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [20005, 282147, 545313, 811553, 1099299]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[39, 99, 101, 45, 49, 51, 53, 41, 43, 105, 113, 61, 35, 37, 97, 33, 35, 37, 97, 33, 35, 37, 97, 33], rfl⟩
def d9Sample : DagSample := (0x309c4c269128d44a2d129944633118acc2653098c4663108c442291189c4a27, 14)
def d9Links : DagLinks := dagLookupLinks 0x119 0x38a001f 3 1 11 2 1 3
def d9Data : Forest := fun i => decodeNode 1 12 0xc5103e i
def d9Tags := dagTraceTags d9Mask 14 (dagTagBases d9Stock 0x3270a421484390c1b3 0x306000000003804192 14) 5 d9Data
def d9States := dagTrace d9Mask d9Stock 5 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNode d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 2 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 5 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 2 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_0 : treeBlock 0 2 d9Check = true := by decide +kernel
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 2 d9States d9Moves d9Links 0) d9Stock 5 = true := d9RootAll
theorem d9Known : Known d9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Lower : Lower d9Mask d9Stock d9Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d9Autos _ _ _ d9Known _ d9Roots d9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d9Fact : Bound := (d9Mask, d9Stock, 6, d9Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaaa8aaaaa8a8aaaaaa80a080a080
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [3589, 265731, 530949, 811553, 1069577, 1345027]
def c1Cuts : List Bound := [d5Fact, d6Fact, d7Fact, d8Fact, d9Fact]
def c1Chart : Option RowChart := some ⟨[7, 13, 23, 29, 39, 41, 43, 49, 51, 53, 67, 69, 21, 35, 37, 73, 97, 27, 11, 19, 65, 5, 25, 17], rfl⟩
def c1Sample : DagSample := (0x2490c920d249a49229309a482450a8d4460708944263320944462b0985c82430592c2231128d442290583c4a2702914162b118cc2a1d048342a170190c1229108c40a0d0181c0a07, 32)
def c1Links : DagLinks := dagLookupLinks 0x888888888888887a6a685350420f01 0xdf444b1037d110c40c3345994280413e888c383fa29bd10b8704343199f88c542628003f 8 3 12 4 1 5
def c1Data : Forest := fun i => decodeNode 3 15 0x3d1319a432880213d1161c2f453e8870e09a1933f262a4c5081f8 i
def c1Tags := dagTraceTags c1Mask 32 (dagTagBases c1Stock 0xaca608203a51d61802e98348781265944708b9c7815e3663 0xfc2400000910d20802c90140f002249002009945015a2622 32) 8 c1Data
def c1States := dagTrace c1Mask c1Stock 8 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNode c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 14 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 8 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 14 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_0 : treeBlock 0 14 c1Check = true := by decide +kernel
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 14 c1States c1Moves c1Links 0) c1Stock 8 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d9Lower) d8Lower) d7Lower) d6Lower) d5Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 9, c1Goal)

def d10Mask : Word := 0x30303030303030303030303030303030
def d10Goal : Word := 0x30303020303030203030300030002000
def d10Stock : List Word := [0x20202020202020202020202020202020, 0x30003000300030003000300030003000, 0x30300000303000003030000030300000, 0x30303030000000003030303000000000, 0x30303030303030300000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [6668, 268805, 538636, 808972, 1083909]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[13, 28, 44, 52, 53, 69, 76, 84, 101, 29, 85, 45, 12, 20, 21, 37, 68, 100, 36, 5, 4, 12, 20, 21], rfl⟩
def d10Sample : DagSample := (0x4a6512914884c0a9548854120b028540a8d44a350a874c865061302834120d0281c221140a45060b0181c02834180d, 21)
def d10Links : DagLinks := dagLookupLinks 0x4081020408100781 0x3e1c1a4d8b2584620198a080782010001f 7 3 12 4 1 5
def d10Data : Forest := fun i => decodeNode 1 13 0xc38c9b64b2c4131480f402203e i
def d10Tags := dagTraceTags d10Mask 21 (dagTagBases d10Stock 0x1f463085ac40de7109149fa3c33 0x50420c4a4009a5000041ba3812 21) 6 d10Data
def d10States := dagTrace d10Mask d10Stock 6 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNode d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 8 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 6 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 8 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 8 d10Check = true := by decide +kernel
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 8 d10States d10Moves d10Links 0) d10Stock 6 = true := d10RootAll
theorem d10Known : Known d10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Lower : Lower d10Mask d10Stock d10Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d10Autos _ _ _ d10Known _ d10Roots d10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d10Fact : Bound := (d10Mask, d10Stock, 7, d10Goal)

def d11Mask : Word := 0x33003300330033003300330033003300
def d11Goal : Word := 0x33003300330030003300330030002000
def d11Stock : List Word := [0x22002200220022002200220022002200, 0x30003000300030003000300030003000, 0x33000000330000003300000033000000, 0x33003300000000003300330000000000, 0x33003300330033000000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [6668, 268809, 538636, 806920, 1087500]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[13, 28, 76, 88, 89, 44, 56, 57, 29, 77, 40, 41, 12, 24, 25, 72, 73, 9, 8, 12, 24, 25, 72, 73], rfl⟩
def d11Sample : DagSample := (0x240a03038241303259060b092590c8743058048a490580c070184c040a0181c04834180d, 16)
def d11Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d11Data : Forest := fun i => decodeNode 1 6 0x3e i
def d11Tags := dagTraceTags d11Mask 16 (dagTagBases d11Stock 0x3550c88857642a371683 0xa4400000532008151682 16) 5 d11Data
def d11States := dagTrace d11Mask d11Stock 5 d11Data
def d11MoveCert : List (DagMoveRecord 128) := []
def d11Moves := dagMoves d11MoveCert
theorem d11Autos : DagMovesOK d11Mask d11Goal 128 d11Moves := dagMovesOfCheck (by decide +kernel)
def d11Check := dagCheckNode d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) 1 d11States d11Moves d11Links d11Sample d11Tags
def d11RootAt (token : Nat) : Bool :=
  let s := rootState d11Stock 5 token
  !dagAllowedRoot d11Witnesses s.2.1 || dagLocal d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) s ||
  dagRef 1 d11States d11Moves d11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11RootAll : treeBlock 0 32 d11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Blk_0 : treeBlock 0 1 d11Check = true := by decide +kernel
theorem d11Roots : dagCheckRoots d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) d11Witnesses (dagRef 1 d11States d11Moves d11Links 0) d11Stock 5 = true := d11RootAll
theorem d11Known : Known d11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Lower : Lower d11Mask d11Stock d11Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d11Autos _ _ _ d11Known _ d11Roots d11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d11Fact : Bound := (d11Mask, d11Stock, 6, d11Goal)

def d12Mask : Word := 0x3333000033330000333300003333
def d12Goal : Word := 0x3320000030200000330000002000
def d12Stock : List Word := [0x2222000022220000222200002222, 0x3030000030300000303000003030, 0x3300000033000000330000003300, 0x3333000000000000333300000000, 0x3333000033330000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [6668, 268809, 530949, 806920, 1083909]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[13, 69, 76, 101, 40, 41, 44, 104, 105, 77, 45, 108, 12, 9, 5, 37, 68, 72, 73, 97, 100, 32, 33, 36], rfl⟩
def d12Sample : DagSample := (0x22130c265241a0482c249344a65060b0422924130c865061301229100a08245221140a45040a00a0d04834180d, 20)
def d12Links : DagLinks := dagLookupLinks 0xb0b0b0b0b0a1a091901801 0x2406126608c383c9619894ac404331198a080382010001f 8 4 12 4 1 6
def d12Data : Forest := fun i => decodeNode 2 14 0x330f0e192c58956204cc53144039008407c i
def d12Tags := dagTraceTags d12Mask 20 (dagTagBases d12Stock 0xece7077588bbb8fdee774d577 0xe8c60554802ab0b966354d156 20) 6 d12Data
def d12States := dagTrace d12Mask d12Stock 6 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNode d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 10 d12States d12Moves d12Links d12Sample d12Tags
def d12RootAt (token : Nat) : Bool :=
  let s := rootState d12Stock 6 token
  !dagAllowedRoot d12Witnesses s.2.1 || dagLocal d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) s ||
  dagRef 10 d12States d12Moves d12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12RootAll : treeBlock 0 32 d12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Blk_0 : treeBlock 0 10 d12Check = true := by decide +kernel
theorem d12Roots : dagCheckRoots d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) d12Witnesses (dagRef 10 d12States d12Moves d12Links 0) d12Stock 6 = true := d12RootAll
theorem d12Known : Known d12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Lower : Lower d12Mask d12Stock d12Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d12Autos _ _ _ d12Known _ d12Roots d12Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d12Fact : Bound := (d12Mask, d12Stock, 7, d12Goal)

def d13Mask : Word := 0x333333330000000033333333
def d13Goal : Word := 0x333330200000000030002000
def d13Stock : List Word := [0x222222220000000022222222, 0x303030300000000030303030, 0x330033000000000033003300, 0x333300000000000033330000, 0x333333330000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [6668, 268809, 530949, 800780, 1083909]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[13, 28, 69, 76, 29, 80, 81, 84, 88, 89, 77, 85, 12, 68, 20, 21, 24, 25, 65, 5, 72, 73, 16, 17], rfl⟩
def d13Sample : DagSample := (0x904c0894488542213082450814082510a874321d0613080500a070301c221140a45060700a0d04834180d, 19)
def d13Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0c0b1b0b092901801 0x16038b00c500c28c6120508c383c9619880a63243141815080382010001f 8 4 12 4 1 6
def d13Data : Forest := fun i => decodeNode 4 16 0xca31830283c38192c162013191314102a100e1008101f0 i
def d13Tags := dagTraceTags d13Mask 19 (dagTagBases d13Stock 0x7f33067b9123b3ee77fa5c37 0x5d120459810192cc55ea5c16 19) 6 d13Data
def d13States := dagTrace d13Mask d13Stock 6 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNode d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 12 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 6 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 12 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Blk_0 : treeBlock 0 12 d13Check = true := by decide +kernel
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 12 d13States d13Moves d13Links 0) d13Stock 6 = true := d13RootAll
theorem d13Known : Known d13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Lower : Lower d13Mask d13Stock d13Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d13Autos _ _ _ d13Known _ d13Roots d13Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d13Fact : Bound := (d13Mask, d13Stock, 7, d13Goal)

def d14Mask : Word := 0x3333333333333333
def d14Goal : Word := 0x3333330030002000
def d14Stock : List Word := [0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def d14Witnesses := unpackWitnesses d14Stock [6668, 268809, 530949, 800780, 1069064]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[13, 28, 29, 40, 41, 44, 48, 49, 52, 53, 45, 56, 12, 9, 20, 21, 24, 25, 32, 33, 36, 37, 5, 8], rfl⟩
def d14Sample : DagSample := (0x80c04834100a0182c108c42a1d0c8741229100c0281c0c0701028060700a0d04834180d, 16)
def d14Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d14Data : Forest := fun i => decodeNode 1 6 0x3e i
def d14Tags := dagTraceTags d14Mask 16 (dagTagBases d14Stock 0xf990cee8377f566f0f07 0x68808660133b544d0f06 16) 5 d14Data
def d14States := dagTrace d14Mask d14Stock 5 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNode d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 1 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 5 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 1 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 1 d14Check = true := by decide +kernel
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 1 d14States d14Moves d14Links 0) d14Stock 5 = true := d14RootAll
theorem d14Known : Known d14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Lower : Lower d14Mask d14Stock d14Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d14Autos _ _ _ d14Known _ d14Roots d14Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d14Fact : Bound := (d14Mask, d14Stock, 6, d14Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333320333330203333330030002000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [6668, 268809, 530949, 800780, 1069064, 1346053]
def c2Cuts : List Bound := [d0Fact, d5Fact, d10Fact, d11Fact, d12Fact, d13Fact, d14Fact]
def c2Chart : Option RowChart := some ⟨[13, 28, 69, 76, 101, 44, 48, 49, 52, 53, 29, 40, 12, 20, 21, 24, 25, 37, 68, 72, 73, 97, 100, 36], rfl⟩
def c2Sample : DagSample := (0x8850128c030500a834920d0a0d0c070320b0323924160305822150c06824960904c128d09068129944a4520140884c309942251080c04834100a0824508140182c108c42a1d0c874c865061301229100c0281c0c0708845029141028060700a0d04834180d, 45)
def c2Links : DagLinks := dagLookupLinks 0x2030404180430005ff0bfa27ec4fd81f913f207e40fc81f903f207e40fc81f903f207e40fc81f903f207e40fb89f703ee07d44fa81f123e207c40f881f103e207c40f881f00be007c00f801f003e007c00f801f003e007c00f801f003e007c00f785ed13d817b00f601eb0bd607ac0f581e913d207a02f401e803ce17982f301e603cc07980f301e603cc07980f285e503ca07940f281e503ca07940f281e503ca07940f205e403c807900f201e403c807900f109e10bc207802f001e003c007800f001e003c007800f001e003c007800f001e003c007800f001e003bc27780ef01d833b007600ec01d803b007584eb01d50baa07540ea81d503aa0740ae801cb2b94171c6e305c50b8436e52dc81b9037206e40dc81b9037016e00db85b60b6c06d42da81b5036a06d40da81b5036a06d40d799af035266a40d481a42b4806900d201a30b4606882cf8d9e0b3c0660cca8d940b2426442c7898e0b18262c2c39187030c16142c2058402fe55fc0bd157a02f405d88bb017602ec05d80bb01712ae205b48b6056822c845900b2016402c045708aa9d521a9e353c0a51548128655006a0013c227234e029b85341a6614bc892a91d423a046488c8115222a045408891100a20044008801100218442c285810721f6c3b5c6e44cd7982c2d9654389e512a9238e42287860d2f179627bc407866d091e0a400198001 0x8600710c01421863442c018858cd10a0142169404240388524d50901521033541c01c8431310600620ec4141866c8280a904014206c3c40004a808cc1000182040253fc048808d21000241fe3343f80507f0060fc0151f601c3f52907e0120fb0061f631c3e8c6c6d80d8f87a21dac383852586d1908c6313152620394c4c628060f93249f0f443b18707024b0c43131506203e1e8875b0e0df49618662629cc407b1920f719e9ea33c30801c7a1920f33241eef4d36006c608060f67a21eac413d187079a4b0f219b9e231435c054780038a600417e0183bd8a87700f0be00c1daf443b18706f24b0d631b17a626294c4076bd10eb61c1ba92c354c6c5e1898a43101d8f443ad8706e24b0bb313146620390c4c749900e33121d034c398668739900ea61c1d292c3a0c56739880d4015144008398c52710c68d3014174324390c905c8060b81921ca6542dc0305b0c90e332516a0182d0648723d34e349b1c463633006c598030ca014164318385e887030e0de496192636284c4070bd10df61c1ba92c320c6c501880e07a21bec383712584f9880de7a21bac383712586398a89e3101b4f44358c40690cc4c918a1b6349369e886a9880d11989903143652906c0124d70241a0025359e886ab0e0cf19298e314338660660c68d40201a6028349e8868b0e0d032199e62033867c658c68cd00419834a32c6606500a0c97a2190c3831c628633d10c461c17a92c2e8c4c588cd8c232097231a319e8861b0e0bc4961706262c066c628d20b718d15c028311e8861b0e0bb49616c626309882608d20ad01518001c2fc6785f0cc0b518c1580282d0c485ebd10bc61c17692c2ac6545d3d10b9621970c382dd2865b24b0b53151686202cc66c590c50aa015162f442c187057a4b0ae32115a3432b063a558c50aa007152f442a187052a4b0a1310152f4429d8705224b0a0310150f4429d87051a4b09f31014c348295e885230e0a349613c62028868050bd10a061c13e92c278c404c3d34957a2124c4d21d87041a5346a4960986200fc66c190c682318a13a0262700344a3d108d62190cc381e52863b24dc714968d292c160c4e2598803e19b06231a0886284d809c9a00d933250261e88462534914a09149352152584b9924823208ea62b1a0c404b0d246019e8ae31b1286281e80a830007042008255e8a4a3d1090621908c382052863ea4fc7449b8e092d19d2582f98fc563138926200f066c178c682018a127250249e8846313491620920c3823cc923318808e1a48aa31b1206281700381f00411b250231e9c45bd108a62711263d1ccc523298808819e88e3140b401c0f0020877a290cf442158864230e0804a18f893f1e126e37a4b4644960bc63f150c4e2318802c18d03a31420de884131048161c10092c1fc6923f0d204518a07602a0ac01c0e00207d7a20f8c381b92583d99087a31b0883140e806c1500381b0040f32501e12583b8cf44318a07202a0a401c0d0020769280eaf4f1d1e8839a5085d1a58e433114c632210c50280070320081c64a0383d106f61c0dc94a148c4a2098803819b04e31a0606283681386c0210d60361a9e8a34bd10686218cec3819928632a4dc644960b863f100c401b8ca82618d02e31418c0863100dc610158c0f4d17de882f30e05d49b8b892c144c4c2d8d085a1a00b23360d806c0b0020589280aef4f159e882ab13c5461c0a6936149258289928501a709e34213866c268c503401b04a018054010263d144b7a2094c4312587024250c4749b88c92c114c862218fc4331b88462b104c42201880331950283140fde8a1f3d103d621878c380ec6861d0cfc3919b8703150dc6281b00fc3501286800f0cc010193d14317a2060c430bd87017250c2d49b85892c0acc861518fc2931b85062b09cc421318802518d04802a08de8a113d1021621840c3807d2860f24dc1d49603864306cc7e0d18dc1931583062105cc400b0cfc1518d82831404de8a093d1011621820c3803d2860724dc0d49601864302cc7e0518dc0931581062101cc40030cfc0518d80831400c0540100380100400003f 15 5 13 9 1 7
def c2Data : Forest := fun i => decodeNode 9 22 0xc690a4a041d26b05015415898f3620bc466cf10153c4050f161e3a404ad81a4344090d119a33c030cb4a42b8090ae18e2acc6c98324a35e88857a6a01e887f6209fd8707f4961fc66e7f18a1fc01c7f62a1d8078757a21a1e886561c1958705b49616cc565b31016cc525a32a159e9a5249b148c6c527a2129e884761c11de884161c105258411a48f9e883d4a40f00923c0240f1e883861c0e0080370140dde883661c0d8c86363100d867c360040d8694351980d4050357a20d18703418a0d1e88301a40bde882d61c0b58822c1a40b00382b19e0a8660297a209d8702749609de8826621899870264a189925826315098c402619b098628267a209587025496094c84251a189463a2518a09401c257a2085e881e61c0786901d7a206187018496060680177a205587015496054c40150130500341401384c03613928049e8812324848692127a2845e8811928041e8810620841870103248406921092803de9c0f7a203d89c0f31e83c67a0f7a2839e880e6218398700e7a20358820d61c0352580d1a48346900d7a20318700c321030c6c0c92802d2580b19e82e4a00a7a7829e880a4a10286620a928025e880961c025294090270240840901b025e8a087a20218860861c0212860849b8212580802182006e08015821e9a077a201d8700749b81d258071a101c6800719b01e4a0067a7819e88066278198700649b0192580632501869c061a101866c0618a019e8a057a20158860561c0152860549b81525805321814c7e0531b814c5605310814c40057a2811e8804621811870041a181067e0419b81062a0418a01007e0401281001e04004011e8a037a200d8860361c00d2860349b80d2580332180cc7e0331b80cc560331080cc400318d00c054037a2809e8802621809870024a180926e02496008c860231f808c6e02315808c420231000867e0218d808628027a2805e8801621805870014a180526e01496004c860131f804c6e01315804c420131000467e0118d8046280101500401c0100400407e00 i
def c2Tags := dagTraceTags c2Mask 45 (dagTagBases c2Stock 0x289fbf8c30c08f138b99610e6f513971c40cf74425b67c744db2af3de3100cc4f467 0x22d7a70820808612c98920034a003130c014734004b26f5445a22b2dab10acc4e426 45) 9 c2Data
def c2States := dagTrace c2Mask c2Stock 9 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNode c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 269 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 9 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 269 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_0 : treeBlock 0 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_32 : treeBlock 32 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_64 : treeBlock 64 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_96 : treeBlock 96 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_128 : treeBlock 128 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_160 : treeBlock 160 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_192 : treeBlock 192 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_224 : treeBlock 224 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_256 : treeBlock 256 13 c2Check = true := by decide +kernel
theorem c2Mrg_0_0 : treeBlock 0 64 c2Check = true := @treeBlock_merge 0 32 32 c2Check c2Blk_0 c2Blk_32
theorem c2Mrg_0_64 : treeBlock 64 64 c2Check = true := @treeBlock_merge 64 32 32 c2Check c2Blk_64 c2Blk_96
theorem c2Mrg_0_128 : treeBlock 128 64 c2Check = true := @treeBlock_merge 128 32 32 c2Check c2Blk_128 c2Blk_160
theorem c2Mrg_0_192 : treeBlock 192 64 c2Check = true := @treeBlock_merge 192 32 32 c2Check c2Blk_192 c2Blk_224
theorem c2Mrg_1_0 : treeBlock 0 128 c2Check = true := @treeBlock_merge 0 64 64 c2Check c2Mrg_0_0 c2Mrg_0_64
theorem c2Mrg_1_128 : treeBlock 128 128 c2Check = true := @treeBlock_merge 128 64 64 c2Check c2Mrg_0_128 c2Mrg_0_192
theorem c2Mrg_2_0 : treeBlock 0 256 c2Check = true := @treeBlock_merge 0 128 128 c2Check c2Mrg_1_0 c2Mrg_1_128
theorem c2Mrg_3_0 : treeBlock 0 269 c2Check = true := @treeBlock_merge 0 256 13 c2Check c2Mrg_2_0 c2Blk_256
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 269 c2States c2Moves c2Links 0) c2Stock 9 = true := c2RootAll
theorem c2Known : Known c2Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d14Lower) d13Lower) d12Lower) d11Lower) d10Lower) d5Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c2Autos _ _ _ c2Known _ c2Roots c2Mrg_3_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c2Fact : Bound := (c2Mask, c2Stock, 10, c2Goal)

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xcccccccccccccccccccccc80c0808080
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [3590, 265731, 539670, 801806, 1070090, 1344514]
def c3Cuts : List Bound := []
def c3Chart : Option RowChart := some ⟨[30, 15, 23, 7, 39, 42, 43, 46, 50, 51, 54, 31, 14, 22, 35, 38, 26, 27, 34, 19, 11, 18, 10, 3], rfl⟩
def c3Sample : DagSample := (0x111082442051282432130d84c2e0d0784c27031181c2e118cc462b0985c2c170190c162b110c8442a0583c1c0f01108142a070782c1e0181c0c07, 26)
def c3Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def c3Data : Forest := fun i => decodeNode 1 7 0x7e i
def c3Tags := dagTraceTags c3Mask 26 (dagTagBases c3Stock 0xe08208075c7101a2c8309945dc0fcc33c04fcc3 0x234c300520c0108904d80dc413400ec82 26) 6 c3Data
def c3States := dagTrace c3Mask c3Stock 6 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNode c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 1 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 6 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 1 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_0 : treeBlock 0 1 c3Check = true := by decide +kernel
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 1 c3States c3Moves c3Links 0) c3Stock 6 = true := c3RootAll
theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c3Autos _ _ _ c3Known _ c3Roots c3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c3Fact : Bound := (c3Mask, c3Stock, 7, c3Goal)

def d15Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def d15Goal : Word := 0xc0c0c0c0c0c0c0c0c0c0c080c0808080
def d15Stock : List Word := [0x80808080808080808080808080808080, 0xc000c000c000c000c000c000c000c000, 0xc0c00000c0c00000c0c00000c0c00000, 0xc0c0c0c000000000c0c0c0c000000000, 0xc0c0c0c0c0c0c0c00000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [3590, 277526, 539662, 809998, 1084422]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[30, 46, 54, 7, 39, 15, 23, 70, 78, 86, 102, 63, 14, 22, 38, 6, 14, 22, 38, 6, 14, 22, 38, 6], rfl⟩
def d15Sample : DagSample := (0x131984c270b1582c17071382c36130d84c2e0703c0c46070b81c1e0b0780c07, 14)
def d15Links : DagLinks := dagLookupLinks 0x119 0xe81f 3 1 6 2 1 3
def d15Data : Forest := fun i => decodeNode 1 7 0x34be i
def d15Tags := dagTraceTags d15Mask 14 (dagTagBases d15Stock 0x2a10c720d8609b9421 0xc300d0208b0000 14) 5 d15Data
def d15States := dagTrace d15Mask d15Stock 5 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNode d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 2 d15States d15Moves d15Links d15Sample d15Tags
def d15RootAt (token : Nat) : Bool :=
  let s := rootState d15Stock 5 token
  !dagAllowedRoot d15Witnesses s.2.1 || dagLocal d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) s ||
  dagRef 2 d15States d15Moves d15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15RootAll : treeBlock 0 32 d15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_0 : treeBlock 0 2 d15Check = true := by decide +kernel
theorem d15Roots : dagCheckRoots d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) d15Witnesses (dagRef 2 d15States d15Moves d15Links 0) d15Stock 5 = true := d15RootAll
theorem d15Known : Known d15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Lower : Lower d15Mask d15Stock d15Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d15Autos _ _ _ d15Known _ d15Roots d15Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d15Fact : Bound := (d15Mask, d15Stock, 6, d15Goal)

def d16Mask : Word := 0xf000f000f000f000f000f000f000f0
def d16Goal : Word := 0xf000e000f000e000f0008000800080
def d16Stock : List Word := [0xa000a000a000a000a000a000a000a0, 0xc000c000c000c000c000c000c000c0, 0xf0000000f0000000f0000000f00000, 0xf000f00000000000f000f000000000, 0xf000f000f000f00000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [3590, 265733, 550948, 813076, 1083909]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[7, 23, 39, 52, 53, 54, 69, 70, 84, 101, 102, 85, 21, 22, 37, 38, 68, 100, 5, 6, 20, 36, 4, 21], rfl⟩
def d16Sample : DagSample := (0x131184a65129142a552215088462211428540b0d84c361289c4c27031182a35128d42a170b05c0a450a0d048340281c0c07, 22)
def d16Links : DagLinks := dagLookupLinks 0x14285093220c08100781 0x12c6086343e1c1a4d8b25846251b1008c502010001f 7 3 12 4 1 5
def d16Data : Forest := fun i => decodeNode 3 15 0x18c3b1a5c38326c64b0b1296202628402080f8 i
def d16Tags := dagTraceTags d16Mask 22 (dagTagBases d16Stock 0x3fc21040f630671ec84f98dc8df3 0x38000e072104616880d885c09d2 22) 6 d16Data
def d16States := dagTrace d16Mask d16Stock 6 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNode d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 10 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 6 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 10 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_0 : treeBlock 0 10 d16Check = true := by decide +kernel
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 10 d16States d16Moves d16Links 0) d16Stock 6 = true := d16RootAll
theorem d16Known : Known d16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Lower : Lower d16Mask d16Stock d16Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d16Autos _ _ _ d16Known _ d16Roots d16Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d16Fact : Bound := (d16Mask, d16Stock, 7, d16Goal)

def d17Mask : Word := 0xf0f00000f0f00000f0f00000f0f0
def d17Goal : Word := 0xf0e00000f0e00000f0800000a080
def d17Stock : List Word := [0xa0a00000a0a00000a0a00000a0a0, 0xc0c00000c0c00000c0c00000c0c0, 0xf0000000f0000000f0000000f000, 0xf0f0000000000000f0f000000000, 0xf0f00000f0f00000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [3590, 265733, 530949, 808972, 1083909]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[7, 13, 39, 44, 46, 69, 70, 76, 101, 102, 78, 15, 5, 12, 14, 37, 38, 68, 100, 6, 36, 4, 5, 12], rfl⟩
def d17Sample : DagSample := (0x129944a45221308845071384c2e321984c27061304a2d221181c0f031181c2e120b04a27060340a45060b00a0d0281c0c07, 22)
def d17Links : DagLinks := dagLookupLinks 0x1309848622f2783c1e0c3602c560b0582c03401 0xf31c38040f32838040d6342cca0c01c2cc90ac38264d8892c1d894662014c7843140c0dc202904020001f 9 4 12 5 1 6
def d17Data : Forest := fun i => decodeNode 4 16 0x328c010c634801c83246c381936192c16251620131e1314103710291008101f0 i
def d17Tags := dagTraceTags d17Mask 22 (dagTagBases d17Stock 0x3eaa10874720b35ac0f3d0f45477 0xc8800c74300225280d1c0701056 22) 6 d17Data
def d17States := dagTrace d17Mask d17Stock 6 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNode d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 16 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 6 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 16 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Blk_0 : treeBlock 0 16 d17Check = true := by decide +kernel
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 16 d17States d17Moves d17Links 0) d17Stock 6 = true := d17RootAll
theorem d17Known : Known d17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Lower : Lower d17Mask d17Stock d17Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d17Autos _ _ _ d17Known _ d17Roots d17Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d17Fact : Bound := (d17Mask, d17Stock, 7, d17Goal)

def d18Mask : Word := 0xf0f0f0f000000000f0f0f0f0
def d18Goal : Word := 0xf0f0f0e000000000f080a080
def d18Stock : List Word := [0xa0a0a0a000000000a0a0a0a0, 0xc0c0c0c000000000c0c0c0c0, 0xf000f00000000000f000f000, 0xf0f0000000000000f0f00000, 0xf0f0f0f00000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [3590, 265733, 530949, 800780, 1083909]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 69, 70, 76, 84, 29, 78, 15, 68, 12, 14, 21, 22, 5, 20, 6, 4, 68, 12, 14], rfl⟩
def d18Sample : DagSample := (0x2854221308845071382c1e0b05c184c221502a1d221181c0f031181c1e0a0702a17060340a45060700a0d0281c0c07, 21)
def d18Links : DagLinks := dagLookupLinks 0x4081020408100781 0x3e1c1a4b0ac40431e198a080a42010001f 7 3 12 4 1 5
def d18Data : Forest := fun i => decodeNode 1 13 0xc38c96588263d314814c02203e i
def d18Tags := dagTraceTags d18Mask 21 (dagTagBases d18Stock 0x1e6a108d8e42d56b071e8649477 0xc28008c8600914a070e0201056 21) 6 d18Data
def d18States := dagTrace d18Mask d18Stock 6 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNode d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 8 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 6 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 8 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 8 d18Check = true := by decide +kernel
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 8 d18States d18Moves d18Links 0) d18Stock 6 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d18Autos _ _ _ d18Known _ d18Roots d18Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d18Fact : Bound := (d18Mask, d18Stock, 7, d18Goal)

def d19Mask : Word := 0xf0f0f0f000000000f0f0f0f000000000
def d19Goal : Word := 0xf0f0f0e000000000f0f0f08000000000
def d19Stock : List Word := [0xa0a0a0a000000000a0a0a0a000000000, 0xc0c0c0c000000000c0c0c0c000000000, 0xf000f00000000000f000f00000000000, 0xf0f0000000000000f0f0000000000000, 0xf0f0f0f0000000000000000000000000]
def d19Witnesses := unpackWitnesses d19Stock [20006, 282149, 546852, 813092, 1100325]
def d19Cuts : List Bound := []
def d19Chart : Option RowChart := some ⟨[39, 101, 102, 46, 52, 53, 54, 44, 45, 108, 116, 62, 37, 38, 100, 36, 37, 38, 100, 36, 37, 38, 100, 36], rfl⟩
def d19Sample : DagSample := (0x321d0c86c130d84c2e131984a35128b4c866321944a65120d0482c1289c4c27, 14)
def d19Links : DagLinks := dagLookupLinks 0x119 0x38a001f 3 1 11 2 1 3
def d19Data : Forest := fun i => decodeNode 1 12 0xc5103e i
def d19Tags := dagTraceTags d19Mask 14 (dagTagBases d19Stock 0x3270a421484390c1b3 0x306000000003804192 14) 5 d19Data
def d19States := dagTrace d19Mask d19Stock 5 d19Data
def d19MoveCert : List (DagMoveRecord 128) := []
def d19Moves := dagMoves d19MoveCert
theorem d19Autos : DagMovesOK d19Mask d19Goal 128 d19Moves := dagMovesOfCheck (by decide +kernel)
def d19Check := dagCheckNode d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) 2 d19States d19Moves d19Links d19Sample d19Tags
def d19RootAt (token : Nat) : Bool :=
  let s := rootState d19Stock 5 token
  !dagAllowedRoot d19Witnesses s.2.1 || dagLocal d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) s ||
  dagRef 2 d19States d19Moves d19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19RootAll : treeBlock 0 32 d19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19Blk_0 : treeBlock 0 2 d19Check = true := by decide +kernel
theorem d19Roots : dagCheckRoots d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) d19Witnesses (dagRef 2 d19States d19Moves d19Links 0) d19Stock 5 = true := d19RootAll
theorem d19Known : Known d19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19Lower : Lower d19Mask d19Stock d19Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d19Autos _ _ _ d19Known _ d19Roots d19Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d19Fact : Bound := (d19Mask, d19Stock, 6, d19Goal)

def d20Mask : Word := 0xf0f0f0f0f0f0f0f0
def d20Goal : Word := 0xf0f0f080f080a080
def d20Stock : List Word := [0xa0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000]
def d20Witnesses := unpackWitnesses d20Stock [3590, 265733, 530949, 800780, 1071116]
def d20Cuts : List Bound := []
def d20Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 39, 44, 46, 52, 53, 54, 15, 12, 14, 21, 22, 37, 38, 36, 5, 20, 6, 4, 12], rfl⟩
def d20Sample : DagSample := (0x130b0482c1309c2a35128d42c1e0b05c2834120d02a1d1289c1c0f070b81c1e0a0702a1706034182c060700a0d0281c0c07, 22)
def d20Links : DagLinks := dagLookupLinks 0x142850a1424c88300781 0x12030801c3e1c1a4b0ac40431e198a080342010001f 7 3 12 4 1 5
def d20Data : Forest := fun i => decodeNode 3 15 0x6280e3c383258588098f1314201a402080f8 i
def d20Tags := dagTraceTags d20Mask 22 (dagTagBases d20Stock 0x3e6a101fc723117bc263d0ce9c67 0x3a280017430000738a61c0461846 22) 6 d20Data
def d20States := dagTrace d20Mask d20Stock 6 d20Data
def d20MoveCert : List (DagMoveRecord 128) := []
def d20Moves := dagMoves d20MoveCert
theorem d20Autos : DagMovesOK d20Mask d20Goal 128 d20Moves := dagMovesOfCheck (by decide +kernel)
def d20Check := dagCheckNode d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) 10 d20States d20Moves d20Links d20Sample d20Tags
def d20RootAt (token : Nat) : Bool :=
  let s := rootState d20Stock 6 token
  !dagAllowedRoot d20Witnesses s.2.1 || dagLocal d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) s ||
  dagRef 10 d20States d20Moves d20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20RootAll : treeBlock 0 32 d20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Blk_0 : treeBlock 0 10 d20Check = true := by decide +kernel
theorem d20Roots : dagCheckRoots d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) d20Witnesses (dagRef 10 d20States d20Moves d20Links 0) d20Stock 6 = true := d20RootAll
theorem d20Known : Known d20Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Lower : Lower d20Mask d20Stock d20Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d20Autos _ _ _ d20Known _ d20Roots d20Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d20Fact : Bound := (d20Mask, d20Stock, 7, d20Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c4Goal : Word := 0xf0f0f0e0f0f0f0e0f0f0f080f080a080
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [3590, 265733, 530949, 800780, 1071116, 1346053]
def c4Cuts : List Bound := [d2Fact, d10Fact, d15Fact, d16Fact, d17Fact, d18Fact, d19Fact, d20Fact]
def c4Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 39, 44, 46, 52, 53, 54, 69, 12, 14, 21, 22, 37, 38, 68, 100, 5, 20, 6, 36], rfl⟩
def c4Sample : DagSample := (0x2a4c0a9141c46320b02a1c321d0c86c131984c460b1584c36130b84c2c0a954c865128b44a651291488540a150c83422130482c221144c27071382a35128d42c1e221182c17061302834120d02a1d1289c1c0f031181c2e07078281c0a85c180d02914182c060700a0d0281c0c07, 49)
def c4Links : DagLinks := dagLookupLinks 0x50e0a1c1438287050e0a1c1438287050e0a1c1438287050e0a1c1438287050e0a1834286840d061a0c141068205021a04140828105020a04140828105020a04140068005000a00140028004fe19fc13f827e0cfc09f813e867d04f059e013c02770cec19d813b027604ec09d813b027604ec09d813b027604ea19d413a827504ea09d413a82740ce429c813902710cde29b8337026b1cd419a0533866704ce099c133066604cc099813302650cca0994132826504ca0994132826504ca0994132826504ca0994132066404c80990132026404c6198c131826304c41988131026204c4098812d9e562caa194c524aa4904920910b22023e347258dc51b82360c56b8a83131226044828901120224043e587c10f061c1438086470c821524281840908020b2c0e481830302012c02080410082010402080410082000c0007fc2ff81ff03fc17f80ff01fe03fa17e0afb09ef3bd267986f209dd3bac77314e411c8038466f88de85bd037056dc2db81b7036456c80d901b2036406b4ad681aa1b5406a42d481a5234a06940d205a4034806884d101a0134006800cf859c1b3806684cd019a032c4640cc709873b0e061c0c28985030626006bf857d12f815e84bc85780af005dc2ba897502d4b5a80b409670acc15980b3016602cc05980b301612ac20568eaa95540aa80538ca6094c0298051caa38147028e051c0a0993c2a59049108b390681eef3b546e44c9998472ca051409d29324248e45207c70d9016e228a83e985ef0a4c0c4401b8001 0x9398a12631424a62848c0529100a52100ea4e640494c689218d12662024ec384992589298812418a2360084952689224d11d00e242628480c508f01311f314246c48484c80913131216202406484740808f98f11e4a423a31c4746808e0c711c19e23631c46c6688da4d11a620a30c3845928286a4b1053151e462030c6288bbd110c61c2089363c5258611881197a620631e3880528d3d111961c224635440c5285988107194a0431e3c06287080a4c100422ef444298708024d8ef496180620461e888a24d5094961fe62a3b8c405f8c51177a2210c383f926c76a4b0be31022af4c3e4c507c0c71167a222ac3844926a8a24b10f31520c31d3dc638760c50e00159a001d2f40107b18a10e3141ea31c37809a6e80a5146201e862844d890893101104a021e64036c052893101116261b4029441880871900d9026a1ec40438c80738104d800e9ae01d431e888530e0eb496178620435e8885a4d5094961d46202ec628863d110861c1d292c2e8c4085b1010a7a2212c424218707424b0b931020e94041d88083190106620208f444018707ea4b0cf18e97031440d2827c0d01057a22049353fd2587e1880f719a19c0112dc010823d10fe61c1f692c3d8c84668c74b618a206c414098807a8d010131e998011401e887fb108fe61c1f492c3d0c84658c74b518a1faf443f18847db0e0fa4961e664232863a5a0c50f97a21f09353dd2687b24b0f531a9e86203cc628648104e401a9660083c5e8877b0e0eb4961646203c9e887824d4ee4961d86353a8c40588c50f17a21dac383a5258581880f06201def443b988476b0e0e849615e6203b188075bd10ea6211d2c383a1258571880de4a09ce62a3906386b00a8c700e1b295839cc986a80a0e618e1ca648324698720d00c60081a802838d8906980a0d201518a01038929870a500e03209b6629378c826c98a4e26209c2c40374c826a00d8e07a61bec543798986ea530d83141ac04c3718906b98a0db7a71b4c3d36529c6c1938d73211aa04e34c084690108c40081ac34135463a6a1938d318e9a401233cc50681900ce18e19a628345290660c70cb31419231c320c50683100c702019ef4433988466b0e0cc49b99692c328c40648d08c818a18c04231406c6200a8c71a018c010314020620040c27a2180c382f12585c18a8b2310186f4430526a5fa4b0bd31a9766202dc63c588c50c27a217cc382e92585b18a8b0310182c40301e885fb108be61c17292c2d4c54579880bd62016631c2f1e885db108ba61c17292c2b8c405c3d10b762116cc382d52585a1880b31a1164f442c58845830e0af49615c6202b1e8853b10ca661c13494326126e4724b0843219026371f0c563b18a86d3100ac34313866e1e8cac2e18f8503142a928252a4b0a032091a6201d463c360c504d01584e0082b5e8854a4d4a449613e63525cc56461880801958f631f1d063c358c504c01587801f0b4026130020ac7a2150c4328d8704f250c9649b91692c21cc863f98dc7a3158e662a1a8c40308d0c4b19b87632b0b063e128c50ab928154c412a58805430e09532693a641248c524518807e1948e431e1a46282501345501b88e02909001053c9409c327922629224c403c8c7c7118f0d031418009e1d007c2300414cf44295886523108a361c13694326526e4424b0863219066371e0c563818a8673100be34315066e1c8cac2b18f84431428a4a050b13ca062093ec402798704aa5349d4a093893726d2584818a87718e8dc31c1986281c01345e0208a60371180561a8074210041352502652584798a86518a0ba04f1140561000209892812ef4e259e884ab1389461e926c3824929c48a5089032711e6421906282e013c5202186e0351100520f80208e7a211ac4323188445b0e08a4a191293722125842990c8231b8fa62b18cc402d8d0c5119b88632b0a863e0f0c508761c10c92c214c402c81041d00410925020d2584118801c004103250201e9c3fbd107e4a70fa6201080520d80207c9280f6f4e1e9e883cb10c7861c0ee64e0d003a0d0020767a20eac431d188439b0e0724a18e29371c12583798806e1a10b004314006e2080ac330088320081b5e8836310c6b6210d4c381a52863424dc674960cc643194c6e3218ac633100ae34313c66e200cac3218f83031418a4a030b0e04a4a68c093717d2581c19345e3208ba637170c562d98805a1a50b234116063c2b8c503f01506201e0a40242b4940554a78a892c14cc9e2918ac513100a031e13c6281f00a83000f09d250135e9e263d384b7a2094c4e1258862430e0474a708c64f114c861b98d444314886620108652208c784018a07e04e0f80841780783d928078f4e0ede881d310c3961c07094e0dd26c1b24b03532706831d0cc638190c50310270600420bc06c1749402d7a7058f440ad8701524b029027050f4409d8861331082561c04894308d26e1124b02132184063707cc560f18801d1a183833706c6560d0c7c1918f03031405de880b310c15621028c3804d2860924dc1149602064303cc6e0718ac0d31001834302c66e050cac0918f81031e01c62803010c0501b80802b00c03e01004c0100400003f 15 5 13 9 1 7
def c4Data : Forest := fun i => decodeNode 8 21 0x61c7c24b3e1269ea934f46246e31336d881b2648d931e6c25235c681ac33ccd49a5a3d12a987154f44a57a2523d128187140c409c6244c3102598992ac409362048990245e891af448c62045bd122588512c38896203fb101e1e88eaf4474620b9b101ccc7ae4f447162138b0e1c5e88e0c427061c3824b1c1e88de9356f49a37a4b1bcc6ade6206f18a37bd11b1e88d6c406a7a2343109a1870d0c40677a232310991870c892c643262e8c716cc90b23405962429b1052188090f4c4762a23b1311d2988ec48467a722b0f51529c8a64e45321228d050063a8064e3f18e9f8048fd29076c40367a21a3108d187068937344961a1880d068468314341a0190040c802062010307a213bd10998804af442362111b0e08d88044f441f6210fb0e07d2583ef441a6210d30e069258346201a1a10d3d106588432c38194960c988065e882cf44159280a31045188028c381492809bd104988624c421261c0949404589e22c411162008b0e045282229371149608c94041258212500f7a707bd103d89c1ec3d0f61c07a5383d2841e64e0f32107bd10398861cc420e61c07250c3926e1c92c0e61c06a4b034c401b2500c496061880324a016f4e0b7a205a5382cc40172500a7a7053d102988614c380a327053d102588612c420961c04a50c2526e1292c09310048d0825e8810c43086210430e021286109370849604190c20c6e1062b083100449401d8700e937074960399041cc6e0e62b07310038d281c6820e31e0718a03c9401929e0c92c063278318ac18c400c31e0618a03494015e9e0af4e057a202b138158860ac38054a702993c14c860a62905310028ca41463c0a31405027028108164a008f4e047a202310c118700894e0449b0224b010c9c0831d0418e020c501009c080420401b0249400de9c06f440361c01a4b00c09c06f440262181310809870049430249b8124b008c860463702315811880086860433702195810c7c0863c04314027a200b10c0588402c38014a180a4dc05258026430131b8098ac04c40023430119b808cac0463e0231e0118a00810c0406e0202b0100f80804c040100203f00 i
def c4Tags := dagTraceTags c4Mask 49 (dagTagBases c4Stock 0x39f1bd51410402e771561a4100c64383ae1c44d0c832495d7087c003387d06800f836470e7 0x5808b41000002f779520a000c844102aa0c0100000208596087e003283c03900b806060a6 49) 9 c4Data
def c4States := dagTrace c4Mask c4Stock 9 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNode c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 296 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 9 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 296 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_0 : treeBlock 0 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_32 : treeBlock 32 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_64 : treeBlock 64 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_96 : treeBlock 96 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_128 : treeBlock 128 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_160 : treeBlock 160 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_192 : treeBlock 192 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_224 : treeBlock 224 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_256 : treeBlock 256 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_288 : treeBlock 288 8 c4Check = true := by decide +kernel
theorem c4Mrg_0_0 : treeBlock 0 64 c4Check = true := @treeBlock_merge 0 32 32 c4Check c4Blk_0 c4Blk_32
theorem c4Mrg_0_64 : treeBlock 64 64 c4Check = true := @treeBlock_merge 64 32 32 c4Check c4Blk_64 c4Blk_96
theorem c4Mrg_0_128 : treeBlock 128 64 c4Check = true := @treeBlock_merge 128 32 32 c4Check c4Blk_128 c4Blk_160
theorem c4Mrg_0_192 : treeBlock 192 64 c4Check = true := @treeBlock_merge 192 32 32 c4Check c4Blk_192 c4Blk_224
theorem c4Mrg_0_256 : treeBlock 256 40 c4Check = true := @treeBlock_merge 256 32 8 c4Check c4Blk_256 c4Blk_288
theorem c4Mrg_1_0 : treeBlock 0 128 c4Check = true := @treeBlock_merge 0 64 64 c4Check c4Mrg_0_0 c4Mrg_0_64
theorem c4Mrg_1_128 : treeBlock 128 128 c4Check = true := @treeBlock_merge 128 64 64 c4Check c4Mrg_0_128 c4Mrg_0_192
theorem c4Mrg_2_0 : treeBlock 0 256 c4Check = true := @treeBlock_merge 0 128 128 c4Check c4Mrg_1_0 c4Mrg_1_128
theorem c4Mrg_3_0 : treeBlock 0 296 c4Check = true := @treeBlock_merge 0 256 40 c4Check c4Mrg_2_0 c4Mrg_0_256
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 296 c4States c4Moves c4Links 0) c4Stock 9 = true := c4RootAll
theorem c4Known : Known c4Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d20Lower) d19Lower) d18Lower) d17Lower) d16Lower) d15Lower) d10Lower) d2Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Mrg_3_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c4Fact : Bound := (c4Mask, c4Stock, 10, c4Goal)

def c5Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c5Goal : Word := 0xff00ec00ff00ec00ff008000800080
def c5Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [3590, 265733, 527875, 811040, 1073168, 1344514]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[7, 23, 39, 69, 101, 50, 51, 52, 53, 54, 66, 67, 19, 21, 22, 35, 37, 38, 65, 68, 97, 100, 34, 16], rfl⟩
def c5Sample : DagSample := (0x46420a94026500a8d44a35129944a450814080500a0d04834031182633118cc8245201088845029142432110c846271289c4c270190c2231108c426170a85c2c17011082030100c006070281c0c07, 35)
def c5Links : DagLinks := dagLookupLinks 0x360d8360d8360d8360d4741cc721c4701c02f1bc2e1b82d1b06c0ac6a1a46729c26190a3184a01801d3705b16c1b03b4e007401 0x1381a270104c03094061200c240184cc60958d1201e23010446788407100062031c3e08068c90f49e190183064876500b80c1632438c906c120a80c14024266306b0e0cc9b1892c2ec4a59880a99b9433326628480dc8819900131e01e380206fa20cc42178702a4c44c96086200e68618cfc298a0401a060320806008040003f 10 4 12 6 1 6
def c5Data : Forest := fun i => decodeNode 6 18 0x10818c1a634600f1601054cf1301c48c710040424f0d9402d9208048230e039360e4b036250d88033370cccc33140c0dc30330c04c300f0c0203f44071081c38064c4192c05880134304cfc1314040681019040601008040fc0 i
def c5Tags := dagTraceTags c5Mask 35 (dagTagBases c5Stock 0x39e4f04100e361f61879ec30fb03ce59c71e0074fcf38f0767fc7 0x20e000047120f208714820ba0bce18c30e8070ecb2ff0726f86 35) 7 c5Data
def c5States := dagTrace c5Mask c5Stock 7 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNode c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 40 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 7 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 40 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 32 c5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_32 : treeBlock 32 8 c5Check = true := by decide +kernel
theorem c5Mrg_0_0 : treeBlock 0 40 c5Check = true := @treeBlock_merge 0 32 8 c5Check c5Blk_0 c5Blk_32
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 40 c5States c5Moves c5Links 0) c5Stock 7 = true := c5RootAll
theorem c5Known : Known c5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c5Autos _ _ _ c5Known _ c5Roots c5Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c5Fact : Bound := (c5Mask, c5Stock, 8, c5Goal)

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def c6Goal : Word := 0xff00ff00ff00fc00ff00ff00f000a000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [6668, 300104, 530953, 800780, 1069064, 1348618]
def c6Cuts : List Bound := []
def c6Chart : Option RowChart := some ⟨[13, 15, 28, 30, 74, 75, 76, 88, 89, 43, 44, 46, 12, 14, 72, 73, 25, 26, 27, 11, 24, 10, 9, 8], rfl⟩
def c6Sample : DagSample := (0x90280d8ac182c07138162b24964321d06130142a24160301c0592c122907078160f2492c1c0f05128102806070120d24128180d, 23)
def c6Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def c6Data : Forest := fun i => decodeNode 1 7 0x7e i
def c6Tags := dagTraceTags c6Mask 23 (dagTagBases c6Stock 0x55451744410066410664d35625f1270dc5 0x211041000000422000620925625b0270d84 23) 6 c6Data
def c6States := dagTrace c6Mask c6Stock 6 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNode c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 1 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 6 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 1 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_0 : treeBlock 0 1 c6Check = true := by decide +kernel
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 1 c6States c6Moves c6Links 0) c6Stock 6 = true := c6RootAll
theorem c6Known : Known c6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c6Autos _ _ _ c6Known _ c6Roots c6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c6Fact : Bound := (c6Mask, c6Stock, 7, c6Goal)

def d21Mask : Word := 0xffff000000000000ffff
def d21Goal : Word := 0xfcec000000000000a080
def d21Stock : List Word := [0xaaaa000000000000aaaa, 0xcccc000000000000cccc, 0xf0f0000000000000f0f0, 0xff00000000000000ff00, 0xffff0000000000000000]
def d21Witnesses := unpackWitnesses d21Stock [3590, 265733, 527875, 793093, 1082370]
def d21Cuts : List Bound := []
def d21Chart : Option RowChart := some ⟨[7, 13, 69, 76, 67, 15, 70, 74, 75, 66, 77, 78, 5, 68, 6, 11, 12, 14, 65, 3, 72, 73, 2, 9], rfl⟩
def d21Sample : DagSample := (0x6130904a2490c904c03118824522118884502914160f2090c1c0f0190c884c0483480420603404420283406070281c0c07, 22)
def d21Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0a2a0a0a091901801 0x16018b31c518e240912c488c383c9619894ac404329198a080682010001f 8 4 12 4 1 6
def d21Data : Forest := fun i => decodeNode 4 16 0x31ca31c76243c38192c1625162013291314101a1008101f0 i
def d21Tags := dagTraceTags d21Mask 22 (dagTagBases d21Stock 0x3feb50d056a27f5af6a795c97eaf 0x1dc940f052822e52b08585493a8e 22) 6 d21Data
def d21States := dagTrace d21Mask d21Stock 6 d21Data
def d21MoveCert : List (DagMoveRecord 128) := []
def d21Moves := dagMoves d21MoveCert
theorem d21Autos : DagMovesOK d21Mask d21Goal 128 d21Moves := dagMovesOfCheck (by decide +kernel)
def d21Check := dagCheckNode d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) 12 d21States d21Moves d21Links d21Sample d21Tags
def d21RootAt (token : Nat) : Bool :=
  let s := rootState d21Stock 6 token
  !dagAllowedRoot d21Witnesses s.2.1 || dagLocal d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) s ||
  dagRef 12 d21States d21Moves d21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21RootAll : treeBlock 0 32 d21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Blk_0 : treeBlock 0 12 d21Check = true := by decide +kernel
theorem d21Roots : dagCheckRoots d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) d21Witnesses (dagRef 12 d21States d21Moves d21Links 0) d21Stock 6 = true := d21RootAll
theorem d21Known : Known d21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Lower : Lower d21Mask d21Stock d21Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d21Autos _ _ _ d21Known _ d21Roots d21Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d21Fact : Bound := (d21Mask, d21Stock, 7, d21Goal)

def d22Mask : Word := 0xffff000000000000ffff00000000
def d22Goal : Word := 0xffec000000000000ff8000000000
def d22Stock : List Word := [0xaaaa000000000000aaaa00000000, 0xcccc000000000000cccc00000000, 0xf0f0000000000000f0f000000000, 0xff00000000000000ff0000000000, 0xffff000000000000000000000000]
def d22Witnesses := unpackWitnesses d22Stock [20006, 282149, 544291, 806944, 1098786]
def d22Cuts : List Bound := []
def d22Chart : Option RowChart := some ⟨[39, 101, 99, 98, 102, 44, 45, 46, 40, 41, 42, 43, 35, 37, 38, 97, 100, 34, 96, 36, 32, 33, 35, 37], rfl⟩
def d22Sample : DagSample := (0x4a2c320b0482c13198462b321984a65110a8c2631198c422930994c062321944462100a046271289c4c27, 19)
def d22Links : DagLinks := dagLookupLinks 0x119 0x381f 3 1 5 2 1 3
def d22Data : Forest := fun i => decodeNode 1 6 0xc7e i
def d22Tags := dagTraceTags d22Mask 19 (dagTagBases d22Stock 0xb6f0e9211ec29c772b857a7 0x224e000001ec08c650ac5786 19) 5 d22Data
def d22States := dagTrace d22Mask d22Stock 5 d22Data
def d22MoveCert : List (DagMoveRecord 128) := []
def d22Moves := dagMoves d22MoveCert
theorem d22Autos : DagMovesOK d22Mask d22Goal 128 d22Moves := dagMovesOfCheck (by decide +kernel)
def d22Check := dagCheckNode d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) 2 d22States d22Moves d22Links d22Sample d22Tags
def d22RootAt (token : Nat) : Bool :=
  let s := rootState d22Stock 5 token
  !dagAllowedRoot d22Witnesses s.2.1 || dagLocal d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) s ||
  dagRef 2 d22States d22Moves d22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22RootAll : treeBlock 0 32 d22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Blk_0 : treeBlock 0 2 d22Check = true := by decide +kernel
theorem d22Roots : dagCheckRoots d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) d22Witnesses (dagRef 2 d22States d22Moves d22Links 0) d22Stock 5 = true := d22RootAll
theorem d22Known : Known d22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Lower : Lower d22Mask d22Stock d22Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d22Autos _ _ _ d22Known _ d22Roots d22Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d22Fact : Bound := (d22Mask, d22Stock, 6, d22Goal)

def c7Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c7Goal : Word := 0xffec0000fcec0000ff800000a080
def c7Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [3590, 265733, 527875, 793093, 1069064, 1344514]
def c7Cuts : List Bound := [d7Fact, d12Fact, d17Fact, d21Fact, d22Fact]
def c7Chart : Option RowChart := some ⟨[7, 13, 39, 69, 76, 101, 42, 43, 44, 46, 66, 67, 5, 11, 12, 14, 35, 37, 38, 68, 72, 73, 97, 100], rfl⟩
def c7Sample : DagSample := (0x22114c82c241a04a4522130184c24128904c03118162b110a846272090c4c2702914142a108a4160f201081c0f0190c1229100a0120d1289c180d0110810280283406070281c0c07, 32)
def c7Links : DagLinks := dagLookupLinks 0x2850a12644890e8701 0x118708f44381a9bd14be8849431c9f8a4b43258003f 7 3 12 4 1 5
def c7Data : Forest := fun i => decodeNode 2 14 0x3d12035bd15f44650d93f64b592c40fc i
def c7Tags := dagTraceTags c7Mask 32 (dagTagBases c7Stock 0xbf8a2820607586906f61d758dd9651cf02fd78a7905eddcf 0xeb0820005034828027415550dc8610cb00f55825105acd8e 32) 8 c7Data
def c7States := dagTrace c7Mask c7Stock 8 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNode c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 9 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 8 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 9 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_0 : treeBlock 0 9 c7Check = true := by decide +kernel
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 9 c7States c7Moves c7Links 0) c7Stock 8 = true := c7RootAll
theorem c7Known : Known c7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d22Lower) d21Lower) d17Lower) d12Lower) d7Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c7Autos _ _ _ c7Known _ c7Roots c7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c7Fact : Bound := (c7Mask, c7Stock, 9, c7Goal)

def d23Mask : Word := 0xff00ff0000000000ff00ff
def d23Goal : Word := 0xff00ec0000000000800080
def d23Stock : List Word := [0xaa00aa0000000000aa00aa, 0xcc00cc0000000000cc00cc, 0xf000f00000000000f000f0, 0xff00000000000000ff0000, 0xff00ff0000000000000000]
def d23Witnesses := unpackWitnesses d23Stock [3590, 265733, 527875, 827456, 1082370]
def d23Cuts : List Bound := []
def d23Chart : Option RowChart := some ⟨[7, 23, 69, 67, 66, 70, 80, 81, 84, 83, 82, 85, 65, 68, 6, 19, 21, 22, 64, 3, 5, 16, 17, 18], rfl⟩
def d23Sample : DagSample := (0xc462090c0a452215082452010888450190c82510985c2a170b05c04422014006070281c0c07, 17)
def d23Links : DagLinks := dagLookupLinks 0x119 0x381f 3 1 5 2 1 3
def d23Data : Forest := fun i => decodeNode 1 6 0xc7e i
def d23Tags := dagTraceTags d23Mask 17 (dagTagBases d23Stock 0x1ff1810f45d39f15eed7e7 0xbd0800705918e056ad3c6 17) 5 d23Data
def d23States := dagTrace d23Mask d23Stock 5 d23Data
def d23MoveCert : List (DagMoveRecord 128) := []
def d23Moves := dagMoves d23MoveCert
theorem d23Autos : DagMovesOK d23Mask d23Goal 128 d23Moves := dagMovesOfCheck (by decide +kernel)
def d23Check := dagCheckNode d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) 2 d23States d23Moves d23Links d23Sample d23Tags
def d23RootAt (token : Nat) : Bool :=
  let s := rootState d23Stock 5 token
  !dagAllowedRoot d23Witnesses s.2.1 || dagLocal d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) s ||
  dagRef 2 d23States d23Moves d23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23RootAll : treeBlock 0 32 d23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Blk_0 : treeBlock 0 2 d23Check = true := by decide +kernel
theorem d23Roots : dagCheckRoots d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) d23Witnesses (dagRef 2 d23States d23Moves d23Links 0) d23Stock 5 = true := d23RootAll
theorem d23Known : Known d23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Lower : Lower d23Mask d23Stock d23Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d23Autos _ _ _ d23Known _ d23Roots d23Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d23Fact : Bound := (d23Mask, d23Stock, 6, d23Goal)

def d24Mask : Word := 0xff00ff0000000000ff00ff00
def d24Goal : Word := 0xff00fc0000000000f000a000
def d24Stock : List Word := [0xaa00aa0000000000aa00aa00, 0xcc00cc0000000000cc00cc00, 0xf000f00000000000f000f000, 0xff00000000000000ff000000, 0xff00ff000000000000000000]
def d24Witnesses := unpackWitnesses d24Stock [6668, 300104, 530953, 800780, 1086474]
def d24Cuts : List Bound := []
def d24Chart : Option RowChart := some ⟨[13, 15, 28, 30, 74, 75, 76, 88, 89, 77, 78, 31, 12, 14, 72, 73, 25, 26, 27, 11, 24, 10, 9, 8], rfl⟩
def d24Sample : DagSample := (0x713892590c874184c24160301c0592c1c1e0583c924b0703c144a06070120d24128180d, 16)
def d24Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d24Data : Forest := fun i => decodeNode 1 6 0x3e i
def d24Tags := dagTraceTags d24Mask 16 (dagTagBases d24Stock 0xda526d08b5ad83f262e5 0x48422400912983b062c4 16) 5 d24Data
def d24States := dagTrace d24Mask d24Stock 5 d24Data
def d24MoveCert : List (DagMoveRecord 128) := []
def d24Moves := dagMoves d24MoveCert
theorem d24Autos : DagMovesOK d24Mask d24Goal 128 d24Moves := dagMovesOfCheck (by decide +kernel)
def d24Check := dagCheckNode d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) 1 d24States d24Moves d24Links d24Sample d24Tags
def d24RootAt (token : Nat) : Bool :=
  let s := rootState d24Stock 5 token
  !dagAllowedRoot d24Witnesses s.2.1 || dagLocal d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) s ||
  dagRef 1 d24States d24Moves d24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24RootAll : treeBlock 0 32 d24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Blk_0 : treeBlock 0 1 d24Check = true := by decide +kernel
theorem d24Roots : dagCheckRoots d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) d24Witnesses (dagRef 1 d24States d24Moves d24Links 0) d24Stock 5 = true := d24RootAll
theorem d24Known : Known d24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Lower : Lower d24Mask d24Stock d24Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d24Autos _ _ _ d24Known _ d24Roots d24Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d24Fact : Bound := (d24Mask, d24Stock, 6, d24Goal)

def c8Mask : Word := 0xffffffff00000000ffffffff
def c8Goal : Word := 0xfffffcec00000000f080a080
def c8Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa, 0xcccccccc00000000cccccccc, 0xf0f0f0f000000000f0f0f0f0, 0xff00ff0000000000ff00ff00, 0xffff000000000000ffff0000, 0xffffffff0000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [3590, 265733, 527875, 793093, 1062924, 1344514]
def c8Cuts : List Bound := [d4Fact, d8Fact, d13Fact, d18Fact, d23Fact, d24Fact, d21Fact]
def c8Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 69, 76, 66, 67, 29, 70, 74, 68, 12, 14, 21, 22, 65, 5, 72, 73, 3, 24, 25], rfl⟩
def c8Sample : DagSample := (0x20914884c22114301c0311882510b07826172090c2c170291480500a874160f201081c0f0190c1c1e0a070120d0a85c180d01108181c0283406070281c0c07, 28)
def c8Links : DagLinks := dagLookupLinks 0x58b162c4a74a8601 0x1f0e0c6287f44298a1bd10b2584f451fa20a4b02010003f 7 3 12 4 1 5
def c8Data : Forest := fun i => decodeNode 2 14 0xf44fd1292cbd15f4464b100840fc i
def c8Tags := dagTraceTags c8Mask 28 (dagTagBases c8Stock 0xecb28201758690520d758fb6d7df0bc7ca7a5ed9cf 0xe492000134828010055506a696db0b45c2585ac98e 28) 8 c8Data
def c8States := dagTrace c8Mask c8Stock 8 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNode c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 8 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 8 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 8 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 8 c8Check = true := by decide +kernel
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 8 c8States c8Moves c8Links 0) c8Stock 8 = true := c8RootAll
theorem c8Known : Known c8Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d21Lower) d24Lower) d23Lower) d18Lower) d13Lower) d8Lower) d4Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c8Fact : Bound := (c8Mask, c8Stock, 9, c8Goal)

def c9Mask : Word := 0xffffffff00000000ffffffff00000000
def c9Goal : Word := 0xffffffec00000000ffffff8000000000
def c9Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def c9Witnesses := unpackWitnesses c9Stock [20006, 282149, 544291, 806944, 1073184, 1360930]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[39, 101, 99, 98, 102, 44, 45, 46, 48, 49, 50, 51, 35, 37, 38, 97, 100, 34, 96, 36, 32, 33, 35, 37], rfl⟩
def c9Sample : DagSample := (0x128c04a2c300c0c82c120c0482c131984633118acc866129944432110a8c2631198c4231108a4c26530188c865111884030100a046271289c4c27, 26)
def c9Links : DagLinks := dagLookupLinks 0x148b4c1 0x3018362829341018003f 5 2 12 3 1 4
def c9Data : Forest := fun i => decodeNode 2 14 0x628a4d101840fc i
def c9Tags := dagTraceTags c9Mask 26 (dagTagBases c9Stock 0x266782a44410548882159814703de29c069f47 0x30447000000000000003798043039a097069f06 26) 6 c9Data
def c9States := dagTrace c9Mask c9Stock 6 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNode c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 4 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 6 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 4 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 4 c9Check = true := by decide +kernel
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 4 c9States c9Moves c9Links 0) c9Stock 6 = true := c9RootAll
theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c9Autos _ _ _ c9Known _ c9Roots c9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c9Fact : Bound := (c9Mask, c9Stock, 7, c9Goal)

def c10Mask : Word := 0xffffffffffffffff
def c10Goal : Word := 0xffffff80f080a080
def c10Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def c10Witnesses := unpackWitnesses c10Stock [3590, 265733, 527875, 793093, 1062924, 1331208]
def c10Cuts : List Bound := []
def c10Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 39, 15, 29, 40, 41, 42, 43, 12, 14, 21, 22, 35, 37, 38, 11, 5, 24, 25, 26], rfl⟩
def c10Sample : DagSample := (0x2a30128c04629080c04627060b04607100a04c270c070162b108c42c1e0985c2c17050a840300a874160f1289c1c0f048a41c1e0a070120d0a85c180d040a0181c0283406070281c0c07, 33)
def c10Links : DagLinks := dagLookupLinks 0x260982609826098251906318c22188211806007c5e1781e0781c27018454d504c90334cd007001 0x6c031d00e6c039c0246c091a02864c91802850c9120245cc95632454091100e51899332a34034f31834061262644ca9000d3cc68e02a34068cf442f0e0a92c2589c86201cca8631a14c50401b0c068200d04020003f 10 4 12 5 1 6
def c10Data : Forest := fun i => decodeNode 5 17 0x3ae0494024901444c91e050e3254192200910c4c732a3b1310ca8801a431a18150c0687e881c380c960589c2c40132a098d04c502036101a080684020207e0 i
def c10Tags := dagTraceTags c10Mask 33 (dagTagBases c10Stock 0x3f6c65041a0bd869025696fbc07673df7c2abce90e556cf9cf 0x1ae424001209c828004612eb862452db6caabca80bd468e98e 33) 7 c10Data
def c10States := dagTrace c10Mask c10Stock 7 c10Data
def c10MoveCert : List (DagMoveRecord 128) := []
def c10Moves := dagMoves c10MoveCert
theorem c10Autos : DagMovesOK c10Mask c10Goal 128 c10Moves := dagMovesOfCheck (by decide +kernel)
def c10Check := dagCheckNode c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) 30 c10States c10Moves c10Links c10Sample c10Tags
def c10RootAt (token : Nat) : Bool :=
  let s := rootState c10Stock 7 token
  !dagAllowedRoot c10Witnesses s.2.1 || dagLocal c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) s ||
  dagRef 30 c10States c10Moves c10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootAll : treeBlock 0 64 c10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Blk_0 : treeBlock 0 30 c10Check = true := by decide +kernel
theorem c10Roots : dagCheckRoots c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) c10Witnesses (dagRef 30 c10States c10Moves c10Links 0) c10Stock 7 = true := c10RootAll
theorem c10Known : Known c10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower c10Mask c10Stock c10Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c10Autos _ _ _ c10Known _ c10Roots c10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c10Fact : Bound := (c10Mask, c10Stock, 8, c10Goal)

def c11Mask : Word := 0xffffffffffffffff0000000000000000
def c11Goal : Word := 0xffffffecfffffcec0000000000000000
def c11Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c11Witnesses := unpackWitnesses c11Stock [35396, 296000, 559681, 825412, 1089600, 1364040]
def c11Cuts : List Bound := []
def c11Chart : Option RowChart := some ⟨[69, 76, 101, 104, 105, 75, 67, 77, 80, 81, 84, 88, 68, 72, 73, 97, 100, 65, 96, 64, 68, 72, 73, 97], rfl⟩
def c11Sample : DagSample := (0x24160c86c30994904a22150c269249348846249a48251301a0904c2090cc865241a08050221308245201088845, 20)
def c11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c11Data : Forest := fun i => decodeNode 1 2 0x0 i
def c11Tags := dagTraceTags c11Mask 20 (dagTagBases c11Stock 0x64a6088410d6b286b14d1108226cc5 0x642400000092920490490000026c84 20) 5 c11Data
def c11States := dagTrace c11Mask c11Stock 5 c11Data
def c11MoveCert : List (DagMoveRecord 128) := []
def c11Moves := dagMoves c11MoveCert
theorem c11Autos : DagMovesOK c11Mask c11Goal 128 c11Moves := dagMovesOfCheck (by decide +kernel)
def c11Check := dagCheckNode c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) 0 c11States c11Moves c11Links c11Sample c11Tags
def c11RootAt (token : Nat) : Bool :=
  let s := rootState c11Stock 5 token
  !dagAllowedRoot c11Witnesses s.2.1 || dagLocal c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) s ||
  dagRef 0 c11States c11Moves c11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11RootAll : treeBlock 0 64 c11RootAt = true := by decide +kernel
theorem c11Blk_0 : treeBlock 0 0 c11Check = true := rfl
theorem c11Roots : dagCheckRoots c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) c11Witnesses (dagRef 0 c11States c11Moves c11Links 0) c11Stock 5 = true := c11RootAll
theorem c11Known : Known c11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11Lower : Lower c11Mask c11Stock c11Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c11Autos _ _ _ c11Known _ c11Roots c11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c11Fact : Bound := (c11Mask, c11Stock, 6, c11Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffecfffffcecffffff80f080a080
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [3590, 265733, 527875, 793093, 1062924, 1331208, 1606658]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact, c10Fact, c11Fact]
def f7Chart : Option RowChart := some ⟨[7, 13, 23, 28, 30, 39, 69, 76, 101, 41, 42, 43, 12, 14, 21, 22, 35, 37, 38, 68, 72, 73, 97, 100], rfl⟩
def f7Sample : DagSample := (0x51082a0d301888245301c03058308a43239301a09058241a04a65129148050081402a4522130184c108a420302412888451309c301c03118162b108c42c1e0985c80420b05c0a45050a840300a874160f1289c1c0f0190c122907078281c048342a17060340442040a0181c0283406070281c0c07, 52)
def f7Links : DagLinks := dagLookupLinks 0x13f027e04fc09f813f027e04fc09f813f027e04fc09f813f027e04fc09f813f027e04fc09f813f027e04f449e813c867904f209e413c827904f209e413c827904f209e413c82780cf009e013c027614ec09d813b027604ec09d813b02750cea09d413a827504ea09d413a827504ea09d413a827504ea09d413a827504ea09d413a067404e809d013a02730ce419c81378e6f04de09bc137826f04de09b8337026e04d829b0136026a14d409a813502690cd209a0334026804d009a0134026804d009a0134026804d009a0133866704ce099c133826704ca2994132826504ca0994132826504ca09941318a6304c2298413082600cc0097472e825c0cb8097012e025a14b4096812d025a04b4096812d025a04b4096052c025614ac095812b025604ac095812b025604ac095812b025604ac095812a865504aa095412a065404a8095012a025404a8095012a025404a80948529025014a009401270a4d0c8c7900d1d1a390c6858b8d17022a244a589411282202c36586830c86161c2068347068207340458004fd95f533de67a0ef119da43b407452e51dca038e3700ede8dbb137036d84d911b0135276986d301a12b40166cacc0d8e531446090bf117d0af625e06b9196a42ca558c4b1055c32b61558aab01550aa0552caa40d44227e54e8a99212c324c6484a8d99143a1c641907ea4f449da7398e6ea4d449a04324e5fa8b93162829964ea48e7908a1d2033385c509ed124c1f2c30704ab071207b40170001 0x12092823ef44484c408a8c512001a23e0344624a08a24b11a49a23c05446d8988e8d511d928232c3844c6288e0d611c92822400846d8a88d25311a4a0234c4c4640908c4941114962312504412588c49410f49622c34c45de888b30e10e18a22a0284524a088bd1114928220f444524a087bd111302422404c4464a0883d111192821ef444424a087bd110e02621355c3f24a06cbd389c31021a05a43009c8580a1087ac9f6f443d98b25930e09b18a214042405eb27f3d34fa7a21c6c592c58704d0c50f462c20b2593e64a0793d64b07a21326203e24a06bbd3cbf7a295ef44260c408480fd0792ca0d2502b98704b8c510192ca0b2503518b256b0e09618a21155c41e4a069a534ac49612a00841aab882c940d262c956c38250628822551046322035643fa4c881815100aae1a2c593298825530e09318a2040554064a054a4b09200420155c3ad8ae64b104a861c1223143fc0b47f4940f04a699093529d258480020c66201fa3283ea4b27cc940ee7ac94cf4423cc407c4940de7a797cf45295e88471880fc01f9f755c3ea4a06eb164ed626948c382346287cc944f89281d8f4f3a9e965ebd14a37a2118620302ab87ac964f39281def4422c6287b8108c0aae1c72593ca4a06a3d64ee7a218ac422f1870450c50f6aae1eb25034d89a783104ed61c1e895631126c5da4b0890041e755c3ca4a0693d64ec7a2186c422e9870440c50f19301e0f5830926877d570ee9281baf593b5e9a763d10b961c10e3143aa4a07431388618a1d755c399280754940e962710a3143a5870420020e89281cef4439989c418020e3ab21ca05438aab868bd64de7a2182c422e1870410c50e402a9c7250375870408020e2aae1b8f44200628708168e00211bf26037aab86ec968dc92816ec381fc6286a4990c56321b604835eab868c968d092a99d250329eb460b168b661c0fc3143680926c80c4d87b01a6f58321898622560d7aae1a525a3364a061b168b561c0fa3143580946a8120d49281a6f4d349e883e0020cf92a1a355c1ec010685570cf92b0f400833aab866c940c77a70f23143300b4658130caaae193250321eb463b0e0c24ad18c94a2d12583c0020c5928188f4d30de886125087700418355c1d80105e3d90bfaae17d2502e1eb45b3d387531018000d2ed8b05fd570bd928174f5a2d5e9c3a1880b462017d55c2f64a05cbd68b77a70e66202f24a05dbd34ba7a2172c381c86285c5570b761c0e23142daab85ac940b46270e03142c64b2584940ad7ac94cf441bcc4057c940aa7a794af441b8c4059803cb2aae1632502a58b2563134a7620948c381b4628510124b092895f2502ade9e51bd106c31014234b2baab856c940a97ac958f4d2ade88358c50aaaae15325a2a24a053bd686a18a14d2512964a0523d3ca37a20d2620280696514964a1928140f441a0c404f81389e02613a04226a4b24cc940967ac91ef442298b237b0e098928126f4f239e8841313c7e6218eac391b98704e00cc9baae1352502498b24ab1349062091ac382052b244a5346d4961332512624a04a3d3c8c7a2110c4f2198963eb10c7461c8d8c3825eab84b4940927ac92af4d251e883e25646b49612755c24a4b448c940907ad0f694d1e126a3524b08f92891d250235e9e463d108762790ac4b1fd88639b0e46961c11755c22a4a040bd64897a6910f441f18b243b0e07749b0e492c21a4a042bd10844a710694220aab840c968809280f6c4d1fd8703b24d8714960fd55c1f64a03e3d687b7a70f4f491e5e883c3138774ad0ec94e1c12583ad570749280e6f441c98b438b138706210df2511ba4a036bd3c6c7a20d6c4f1a988634b0e0680258cb25918e4a02fbd64587a78a2f441318b220313c3962185ac3908d8700d8c50629280aef4f141e881fb13c38621858c390898700d0c50670198cd55c1964a02b31645d6278b8c4d14d88227b0e03e4ac8c895712d29e2525343749b85692d0852580c8020639288c525016de9e273d104962788ac4b0d98861530e42061c030314186aba3055705f9280bcf5b159eb22ebd3c5c7a68b6f441692b61aa564594ab89094f0ed28614a4b41f49602e008162aba2bd5705692d0ab2571524a029bd68474ad8889570cd29a29252c3049a85092d0792580b0020519288a125013de9e273d1046627886c4b0e988613b0e41d61c02a314136ab82649403e7ac896f4f129e9a24bd103562c890c4f11d8862330e02f49b04c92c05001022c940447a7886f4410929c20a5081300408155d0feab81f49683d92b8792500ed8b619b1343a61c05c93609525809002039aae87155c0de4b61b4940357ad068f570cde9c193d24317a2060c4e0bd2b4172538244960220080b6aba1655702b92d8552500a5eb6143d3c277a204cc5a09589c1231081018a04725108a4a010bd3c207a203ec4f0798860eb0e00f18a03804b06e4a20d4940197a7830f4405d89e0b310c1561c02894f04d29609250c1149b82092d03d2580749440d928018f4f02de8805313c09621810c3801d29e03252c054a180893700d25a0124b00100400007f 15 5 13 9 1 7
def f7Data : Forest := fun i => decodeNode 9 22 0x3104300690a01a3f40a8de92835a4a0cc62a325898c30242da4a0a47a227d8709f0142764a08d0241f80987a9281b64a06a7a21a80986902d1a009c680141a00846701f98eab85d928176ab85c9281718c85a02a1640aa5892815eab85502d1564a05419414c07e51aae1424a05092893e4a04f02113aab84b92812d2ac4baae12a4a04a930121eb048aae11e4a0477a691de8847aae1164a04461c10e4a0427a210989c4202a1040aa409280feab83d02d0f40843d9300f2ab83b92d0ee4a03b0240e8092390188e5ec038aae0dc094370240de4a0367a68d9e8836aae0d2ab83392b0ceab8329280c80b4320260caab8319280c5eb43161c0c5294319280c1e9a307a20c128430aae0bc01a2daae0aeab8289280a24a0277a689de882761c09eab82661c09aab82592809589c2500788eab82292808a4a221928086ab820928081e9a207a2082ab81f92d07e4a01f7ad07e4a21e928079e9e1e7a207a4b21d928075e881d0270740981d0210740661baae06a4a01a9288664a019aae0624a0187a6861e8818aae05e4b41792805deb41792885a4a0167a7859e8816aae0564a0157a6855e881561c0564a0147a205129c144a1052ab81392d04e4a01361c04eab812928049eb4127a7049e92127a204989c124ad04929c12aae0464a0117a20458b411627045884119288424a0107a7841e88106278418861061c0400961001983aab80d9280352ae0d9288324a00caae82eab80b92802deb60b7a782de9a0b7a202d2b60b4ab82eaba0aaae02a4b40a92b82a4a00a7ad0292960a9288264a0097a7825e8809aae0224a0087a7821e9a087a202189e086218218700892801de9e077a201d29c074a101eaba06aae01a4b40692b81a4a00662d81987006aae816ab80592d8164a0057ad015eae057a7015e92057a201589c054ad01529c05aae812ab80492d8124a0047ad811e9e047a20118b4046270118840492880e4a0037a780de880362780d8860361c00c0960392880a4a0027a7809e88026278098860261c00929e024a58092860249b80925a0249600a4a201928005e9e017a200589e01621805870014a7805296014a180526e01496805258010040040fe00 i
def f7Tags := dagTraceTags f7Mask 52 (dagTagBases f7Stock 0xbcffcc85020402bb03260c90200d46113a60d1047e0e950b5eb85019c79b3cf9fa0000ade9e9475319266b3f38f 0x3ae48c04000002a982220480004503111a205008560494095ab04019c6932cd9b800002da96845531920693b30e 52) 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 290 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 290 f7States f7Moves f7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_0 : treeBlock 0 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_32 : treeBlock 32 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_64 : treeBlock 64 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_96 : treeBlock 96 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_128 : treeBlock 128 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_160 : treeBlock 160 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_192 : treeBlock 192 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_224 : treeBlock 224 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_256 : treeBlock 256 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_288 : treeBlock 288 2 f7Check = true := by decide +kernel
theorem f7Mrg_0_0 : treeBlock 0 64 f7Check = true := @treeBlock_merge 0 32 32 f7Check f7Blk_0 f7Blk_32
theorem f7Mrg_0_64 : treeBlock 64 64 f7Check = true := @treeBlock_merge 64 32 32 f7Check f7Blk_64 f7Blk_96
theorem f7Mrg_0_128 : treeBlock 128 64 f7Check = true := @treeBlock_merge 128 32 32 f7Check f7Blk_128 f7Blk_160
theorem f7Mrg_0_192 : treeBlock 192 64 f7Check = true := @treeBlock_merge 192 32 32 f7Check f7Blk_192 f7Blk_224
theorem f7Mrg_0_256 : treeBlock 256 34 f7Check = true := @treeBlock_merge 256 32 2 f7Check f7Blk_256 f7Blk_288
theorem f7Mrg_1_0 : treeBlock 0 128 f7Check = true := @treeBlock_merge 0 64 64 f7Check f7Mrg_0_0 f7Mrg_0_64
theorem f7Mrg_1_128 : treeBlock 128 128 f7Check = true := @treeBlock_merge 128 64 64 f7Check f7Mrg_0_128 f7Mrg_0_192
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_3_0 : treeBlock 0 290 f7Check = true := @treeBlock_merge 0 256 34 f7Check f7Mrg_2_0 f7Mrg_0_256
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 290 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c11Lower) c10Lower) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 12 := by
  apply lowerDag (width := 128) _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Mrg_3_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [f7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def f7Fn (x : Fin 7 → Bool) : Bool :=
  (340282365415603361174764606599295180928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def f7Raw : List (BitVec 128) :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000]

def f7Target : BitVec 128 := 0xffffffecfffffcecffffff80f080a080

theorem hcsCheckPow_of_forall {p : Nat → Bool} {k s : Nat}
    (h : ∀ i, s ≤ i → i < s + 2 ^ k → p i = true) : hcsCheckPow p k s = true := by
  induction k generalizing s with
  | zero => exact h s (Nat.le_refl _) (by omega)
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true]
    exact ⟨ih (fun i h1 h2 => h i h1 (by rw [Nat.pow_succ]; omega)),
           ih (fun i h1 h2 => h i (by omega) (by rw [Nat.pow_succ]; omega))⟩

theorem tableIndex_7 (x : Fin 7 → Bool) :
    PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
      (if x 6 then 64 else 0) := by
  simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ]
  omega

theorem tableIndex_7_lt (x : Fin 7 → Bool) : PEqualNP.MetaComplexity.tableIndex x < 128 := by
  rw [tableIndex_7]
  split_ifs <;> omega

theorem tableIndex_7_testBit (r : Nat) (hr : r < 128) :
    PEqualNP.MetaComplexity.tableIndex (fun j : Fin 7 => r.testBit j.val) = r := by
  rw [tableIndex_7]
  have h : ∀ k < 128,
      (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 2 else 0) +
      (if k.testBit 2 then 4 else 0) + (if k.testBit 3 then 8 else 0) +
      (if k.testBit 4 then 16 else 0) + (if k.testBit 5 then 32 else 0) +
      (if k.testBit 6 then 64 else 0) = k := by
    decide +kernel
  exact h r hr

theorem f7Raw_ok :
    hcsCheckPow (fun r => (f7Raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem f7Goal_ok :
    hcsCheckPow (fun r => f7Target.getLsbD r == f7Fn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  apply hcsCheckPow_of_forall
  intro r _ hr
  have hr' : r < 128 := by simpa using hr
  simp only [f7Fn, tableIndex_7_testBit r hr', beq_iff_eq, f7Target]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7ExactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 f7Fn t) : 12 ≤ t := by
  have lower : Lower (fullMask 128) (f7Raw.map BitVec.toNat) f7Target.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) f7Raw f7Target 12 f7Fn f7Raw_ok f7Goal_ok lower t h

open PEqualNP.CircuitLowerBounds

def c12 : Circuit :=
  { gates := [
      { op := .and, inputs := [0, 2] },
      { op := .or,  inputs := [7, 4] },
      { op := .or,  inputs := [7, 6] },
      { op := .and, inputs := [2, 3] },
      { op := .or,  inputs := [1, 10] },
      { op := .or,  inputs := [10, 6] },
      { op := .and, inputs := [11, 9] },
      { op := .or,  inputs := [3, 4] },
      { op := .and, inputs := [8, 12] },
      { op := .or,  inputs := [13, 15] },
      { op := .and, inputs := [14, 5] },
      { op := .or,  inputs := [16, 17] }
    ],
    output := 18 }

theorem c12_fan : PEqualNP.MetaComplexity.FanInTwo c12 := by
  simp [c12, PEqualNP.MetaComplexity.FanInTwo]

theorem c12_eval_vec : (c12.gates.foldl hcsStep f7Raw).getD c12.output 0 = f7Target := by
  decide +kernel

theorem tableIndex_7_bit (x : Fin 7 → Bool) (j : Fin 7) :
    (PEqualNP.MetaComplexity.tableIndex x).testBit j.val = x j := by
  rw [tableIndex_7]
  have hb : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0)).testBit j.val =
        match j.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
    fin_cases j <;> decide +kernel
  have hj := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  rw [hj]
  fin_cases j <;> rfl

theorem eval_c12 (x : Fin 7 → Bool) : c12.eval (List.ofFn x) = f7Fn x := by
  let idx := PEqualNP.MetaComplexity.tableIndex x
  have hlt : idx < 128 := tableIndex_7_lt x
  have hbank : f7Raw.map (fun v => v.getLsbD idx) = List.ofFn x := by
    have h1 : (f7Raw.map (fun v => v.getLsbD idx) == List.ofFn fun j : Fin 7 => idx.testBit j.val) = true :=
      hcsCheckPow_spec f7Raw_ok (Nat.zero_le idx) (show idx < 0 + 2 ^ 7 by omega)
    rw [beq_iff_eq.mp h1]
    congr 1
    funext j
    exact tableIndex_7_bit x j
  have hbits := hcsFoldBits f7Raw ⟨idx, hlt⟩ c12.gates c12_fan
  change (c12.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn x)).getD c12.output false = f7Fn x
  rw [← hbank, ← hbits, ← hcsGetDBit, c12_eval_vec]
  rfl

end PEqualNP.Outside.V_meta_111036__k12_aux

open PEqualNP.Outside.V_meta_111036__k12_aux in
theorem PEqualNP.Outside.V_meta_111036__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603361174764606599295180928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603361174764606599295180928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨⟨c12, by simp [c12, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel, eval_c12⟩, f7ExactLower⟩
