import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113758__k12_aux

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
def d0Goal : Word := 0x11111000101010001100000000000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [38984, 290864, 553000, 815128, 1087500]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[56, 60, 76, 84, 108, 112, 92, 116, 120, 124, 56, 60, 28, 44, 48, 52, 68, 80, 88, 100, 104, 72, 20, 24], rfl⟩
def d0Sample : DagSample := (0x6070161b0b078301c0c86c341b0385c281c0885422130b05c0a150383c160f0683c28150184c0c0e05038180e0904c, 21)
def d0Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d0Data : Forest := fun i => decodeNode 1 6 0x3e i
def d0Tags := dagTraceTags d0Mask 21 (dagTagBases d0Stock 0x1ffe31fd0e759dfb9b9bbe9dff1 0x7bc21dc063519da998b3a95bd0 21) 5 d0Data
def d0States := dagTrace d0Mask d0Stock 5 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNode d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 1 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 5 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 1 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 1 d0Check = true := by decide +kernel
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 1 d0States d0Moves d0Links 0) d0Stock 5 = true := d0RootAll
theorem d0Known : Known d0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d0Autos _ _ _ d0Known _ d0Roots d0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d0Fact : Bound := (d0Mask, d0Stock, 6, d0Goal)

def d1Mask : Word := 0x44444444444444444444444444444444
def d1Goal : Word := 0x44444444404040004400400000000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [23594, 285734, 554026, 809998, 1088526]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[46, 58, 78, 86, 62, 94, 98, 102, 106, 114, 118, 122, 42, 70, 38, 14, 50, 54, 30, 74, 82, 90, 22, 34], rfl⟩
def d1Sample : DagSample := (0x2d0e83c4e291c83c2e191c83c56251a89462151a86c2e131888c660f0e84c662d1386c3a11188846223138b45e0f1783c3e1b0f8a4560b158343a23158643a251381c4e070b8543a130b8542e, 34)
def d1Links : DagLinks := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58838238207857807617607417406a56436216206206016006005655605605034e14c14c04a14814803e503e001 0x6f870d24b16b10233143e010f58f1e19e3b03c74c50e4ca1c01437c3867258b1881118a1f0086c638d4071a61c3392c56c4084c50f8043293c62c78c00f179942e0245b870b24b15b10203143e010ab0f14b18283304e05098c912b1224028478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 7
def d1Data : Forest := fun i => decodeNode 5 17 0x18f3a679d03ceb1470ca38051cc38d18e60072d871492ca49e4d8f26079332890123f0e19258c620661e258c12660902841921d890a0504c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def d1Tags := dagTraceTags d1Mask 34 (dagTagBases d1Stock 0x1bedbe6b0bbfdc653eb0247fc4d2cb3e5fd5158febb 0x28c49c4a008e58211ff12c7f40d78a1c4f551f4ba9a 34) 7 d1Data
def d1States := dagTrace d1Mask d1Stock 7 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNode d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 62 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 7 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 62 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_0 : treeBlock 0 32 d1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_32 : treeBlock 32 30 d1Check = true := by decide +kernel
theorem d1Mrg_0_0 : treeBlock 0 62 d1Check = true := @treeBlock_merge 0 32 30 d1Check d1Blk_0 d1Blk_32
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 62 d1States d1Moves d1Links 0) d1Stock 7 = true := d1RootAll
theorem d1Known : Known d1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Lower : Lower d1Mask d1Stock d1Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d1Autos _ _ _ d1Known _ d1Roots d1Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d1Fact : Bound := (d1Mask, d1Stock, 8, d1Goal)

def d2Mask : Word := 0x50505050505050505050505050505050
def d2Goal : Word := 0x50505040505050005000400000000000
def d2Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [23596, 285734, 555052, 809998, 1087500]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[46, 60, 102, 76, 78, 84, 86, 62, 108, 116, 94, 92, 44, 70, 100, 38, 14, 52, 54, 68, 28, 30, 12, 20], rfl⟩
def d2Sample : DagSample := (0x4c660b1588c66321d0884c0a1503c3e231586c3e07138383c22150683c32198184c070b8583c130b8582e, 19)
def d2Links : DagLinks := dagLookupLinks 0x142850a1428498300781 0x1203886243e1c1a4b0ac4043141813080782010001f 7 3 12 4 1 5
def d2Data : Forest := fun i => decodeNode 3 15 0x723123c383258588098a1026203c402080f8 i
def d2Tags := dagTraceTags d2Mask 19 (dagTagBases d2Stock 0x7eab0b2adeaf7102baff1e2b 0x1c8a0908ce8d500098ef1e0a 19) 6 d2Data
def d2States := dagTrace d2Mask d2Stock 6 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNode d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 10 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 6 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 10 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 10 d2Check = true := by decide +kernel
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 10 d2States d2Moves d2Links 0) d2Stock 6 = true := d2RootAll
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
def d3Goal : Word := 0x55005400500050005500400000000000
def d3Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [23596, 285738, 553000, 809998, 1087500]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[46, 106, 58, 60, 76, 78, 92, 94, 56, 108, 120, 62, 42, 44, 104, 14, 28, 74, 88, 90, 30, 72, 24, 40], rfl⟩
def d3Sample : DagSample := (0x546a0f178383c341e0b05c0e170343a160f0944e071383038150e8904c341a8184c070b85038150b8582e, 19)
def d3Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d3Data : Forest := fun i => decodeNode 1 6 0x3e i
def d3Tags := dagTraceTags d3Mask 19 (dagTagBases d3Stock 0x6e670b335efe611b72de16ab 0xc4609114edc401950ce168a 19) 5 d3Data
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

def d4Mask : Word := 0x5555000055550000555500005555
def d4Goal : Word := 0x5444000050000000400000000000
def d4Stock : List Word := [0x4444000044440000444400004444, 0x5050000050500000505000005050, 0x5500000055000000550000005500, 0x5555000000000000555500000000, 0x5555000055550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [23596, 285738, 547878, 809998, 1087500]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[46, 76, 78, 98, 102, 106, 108, 110, 46, 76, 78, 98, 14, 38, 42, 44, 70, 74, 100, 104, 34, 72, 12, 96], rfl⟩
def d4Sample : DagSample := (0x13198946a321b0d06c341a84462231988c4e25138c86607138846222130904c30188184c070b84c2e150b8582e, 20)
def d4Links : DagLinks := dagLookupLinks 0x148b4c1 0xc183c60b18109001f 5 2 10 3 1 4
def d4Data : Forest := fun i => decodeNode 2 12 0xc62c6109107c i
def d4Tags := dagTraceTags d4Mask 20 (dagTagBases d4Stock 0xffff0fe52f79adfb3edfcff2f 0x7bde0bc42758a5ba369dc7b0e 20) 5 d4Data
def d4States := dagTrace d4Mask d4Stock 5 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNode d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 4 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 5 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 4 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 4 d4Check = true := by decide +kernel
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 4 d4States d4Moves d4Links 0) d4Stock 5 = true := d4RootAll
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

def d5Mask : Word := 0x55555555000000005555555500000000
def d5Goal : Word := 0x55555444000000005500400000000000
def d5Stock : List Word := [0x44444444000000004444444400000000, 0x50505050000000005050505000000000, 0x55005500000000005500550000000000, 0x55550000000000005555000000000000, 0x55555555000000000000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [23596, 285738, 547878, 815144, 1098786]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[46, 108, 58, 60, 98, 102, 106, 56, 112, 116, 114, 62, 42, 44, 100, 104, 50, 52, 54, 96, 38, 48, 40, 34], rfl⟩
def d5Sample : DagSample := (0x181c0c86c161b0c0701a0f0d06a151a8583c190e8c86613198543a180e0d06c301884462140e04c2e150b8582e, 20)
def d5Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0c0a2a0a091901801 0x16038b01851922407120388c383c9619880a654431a198a080a82010001f 8 4 12 4 1 6
def d5Data : Forest := fun i => decodeNode 4 16 0x18a324601c3c38192c1620132a131a1314102a1008101f0 i
def d5Tags := dagTraceTags d5Mask 20 (dagTagBases d5Stock 0xf6670999886f9cf6964706f37 0x54460888802714b6960502b16 20) 6 d5Data
def d5States := dagTrace d5Mask d5Stock 6 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNode d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 12 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 6 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 12 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 12 d5Check = true := by decide +kernel
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 12 d5States d5Moves d5Links 0) d5Stock 6 = true := d5RootAll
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

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555444505050005500400000000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [23596, 285738, 547878, 815144, 1072142, 1349644]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact]
def c0Chart : Option RowChart := some ⟨[46, 56, 58, 60, 76, 78, 84, 86, 98, 102, 106, 108, 42, 44, 70, 100, 104, 28, 48, 50, 52, 54, 68, 30], rfl⟩
def c0Sample : DagSample := (0x28188384c02150084c2c0e0546213188c874161b058382d178382e321b0d06c340e03854251a8d0781b0b83c5e181c0546a231984c66301c0a0702213084623213044620b158383c22150683c28150d06a0a150343a160f0643a25138c866071383038150e8603824130c062061301c2e140e04c2e150b8582e, 54)
def c0Links : DagLinks := dagLookupLinks 0x4140828105020a0412182410406070c0e081c1038207040e081c1038207040e081c1038207040e081c1038207040e081c1038207040e08183030206040c08181028605040a08141028205040a08141028205040a08141028205040a08141028205040a08141028205040a08141028205040a08141028205040a08141028205040a08141028205040a081410282050408180c30182030406080c10182030406080c1018203040418004ff09fd0bf627ec0fd81fb03f607ec0fd81fb03f607ec0fd81fb03f607ec0fd81fb03f607ec0fd81fb03f607ec0fd81fb03f607ec0fd81fb03f037e00fc01f70bee07dc0fb81f60bea17d40f891f00be007bc2f705ee03dc07b80f701ee03d447a80f295e503c247840f005e003c0076caeb91d60b9e77306e395c3238606f8adc95b9037206e40dc05b8037006e00dc01b8037006dc2db81b7036e06d82da85b40b6616c44d805af0b5a26950d281a5034a06940d281a5034a06940d281a5034a06940d091a1033c36780ce859c0b361658acb0196032c06580cb0196032c06504ca0194032806500ca0194032806500ca0194032806500ca0194032806500ca0194032426480c90192031e363c0c7058d0b1a062c4c5818b030e461c0c20d84030616044c0057b2af035e00bc017802f005e00ba117402dc65b04b509633ac41574aad0d5a02ae35544aa814f329c15342a605463286350069c213802665491e88510651ed03ad6721cde31a4c2fe65934a66130e2318429c7a58d50171c29a44d307cf0b620bd801b0001 0x12b19425403c4a927894a4c1280182503304a1260938d2127498a4802a4992789281312661f24a93c4900908fbd110461c1ec92c3a407891a4d12249a246f444898707a8c50e80191cc348484630900c61217a2240c38408c40798c511f7a2202c383c92587298f91e18ca3ef4440187078a4b11d18c9c8018479e888eb0e0ff4961e06203900648e3d211962422a6484446907180f11c7a2236c3845d2588698f8fc18c9de3144680648c312114324220348465e888c30e0fb18c9dc3143880648bb1211332421e3484580908abd111461c22692c4486287080c9117a2220c3843d258768c510e01521ac484306908598f10a31e1fa331380078848cc0df01e21063041c6607f1928fd1a5216f4442987084a4c90849620e63241867e828c50de019208f444058707624b0dc31f208f4440187075a4b1030141b633c40803080bd110061c1d492c368c647f8064fe31e1fa33c3f18907da520fa1a61ee33636007c7d0cf0f919a1f0c4a3dc6947b3d10f261c1d892c35cc7c7b3d10f161c1d692c3d4c506b0cf0f40141e60183c9e8878b0e0ea4961aa6323c003277b120ee4a41da3483b1e8875b0e0ea4961a863239987a72b0e0dc4961ae62033866c630c50e96241960283a0c507380a0e67a21be63536cc406b0c50d30219a0035314010650cd0e57a21b492c354c40620c50e40069c6c48389290708d20e061e1be93c3786606480d0dd00e1b8f4436d2626d24b0d431019032a30c6286c1898d90081b064a35de886b24c4d54961a862031c654610c50d34989a434833c05468b128d049e19e04e339e8866a4fccc496196642328c40648c64c818a18e008319e8862a4c4c44961866203086285bbd24b47a2162c4d2b18924f30e0954a69189491a92582f99243c31005833e30407c6000d8bf01317c01a2cde885430fca661c93ac3821927e3f24dc754998e492d1a52582b18fc4e3198946270ecc40158cf8bd01f9780372ec0665d00acb901397001b2de4a05b30e0b549a93892c214c7a4098c4683100bc3491446621d0c50b47a2966f442bd88655b0fca561c936c3824928645a4fc7d49b8e89331c525a33a4b05d31f89a633124c4e1c9880b2928162f442c189257b0e0aa49f14892c2b8c92331880ad1a48703140a8064564940ab7a2154c4e2a4c503298803718a05203e2a24a053a5387a31a8c86200d86281400f0a692814af4429189c3ca4d46349606a62009c67c518128a201f1420262800344f80309e7a293af4427187e4db0e0904a191493f2112663824b4624960b863f154c6624189c3431004c33226807e4c80cc9801392e01b25801a4abd1094624926c4824987048a5209049611263e23c692470d204718c8663142340901280c88c928116f4422987044a5388349f0de92c204c7c4418d8873100803190c86281200f88692810af4a21187041a5287849b0dc92c208c9c4099288031b0fe62016c696230c943f18c8623141fa4a03ebd107c6250f6c3e1e927c3ca4b07831f0b434b1dc6623b0cc03018a04603e1d64a03a3d106d4960e664e11464a178c502201f0e52501c5e883830e06f4a50dc93e1b52642218942e31004233e1b009c3580d86a7a28d2f441a187e33b0e0664a18ca93f19126631a4b4624960b263f150c6626189c2d3100403321840863000ac5f9280bcf49175e882e30e05b49f8b49371652582998f8433130a233e16066c200c985718a03e03e15a4a02ab0e0544960a664a14869c288d285019b07e32613c6282749404d7a209892c108c4c258d381e01f095250125e882430e0474a708c93e1152642224b04332508463210469c200d283f19f07c3360f46280e80f83c7a2876f440e987e1cb0e0384a186e93f0d92661aa4b4344960666430c8c7e1898cc3031585e6270b8c421698801c199058f450ade8815250c2949f85093109d25a1324b02532184863f08cc5611189c2131084062007c67e0f0c9c1d18d83831406c0860d00ac1901503001f05c0100b3d14157a2028c3f04d87009250c1149f82093303d25a0724b00d32181863f02cc660518ac0931381062101cc40030cfc0519980832700c636010c500101900003f 15 5 13 9 1 7
def c0Data : Forest := fun i => decodeNode 9 22 0x1944a12792549843d260df498b4d87cd149e340090d07a22a9870aa7a2281870a07a2271e889761c25de889461c250064947a224987092624244090917a223d8708f49623c6288f7a22398708e4962380548e624228690837a21dd870774991dd258773191dc67e7718a1dde8868014198030647a218d8706300c98cc785b19e16d890484a41206784219a1058943f1a50fde883a3140e00503700c0d9e883561c0d4032356240d1290341a40d1e882e61c0b92582e6240acc502a0140a9e88297a209c01a27624099290261a40998782449e0906602400e08de88214988852582100807cc941e7a20752621d496074c401d4988706901c62506d2781b02706de881a49f8692581a321068c401a18c8686281a004069e8818498861258183100606281801f05c06c1701305c0341701f85806e1601985805616013858036169280558701549a855e8a147a20524a0137a204d8921361c04cc92131a484e4a0127a204989c1231404a4a0114a70464a0107a204189c1002504007c1001304003410006041e8a0f7a203d87e0f61c03c07e0f01983c04e0f00d83c01a0f7a20398920e6240398700e4a40392580e1a48386900e02403a4a00d7a20358700d4a7034c6c0d3100364a00c7a50318700c4a5030c9c0c325030c6c0c3100324a00b7a202d8940b61f02d27c0b49602cc7c0b19882c6600b928029e880a32702a4a0097a2025870094a502527c0949902409c0901b025e8a087a202187e0861c0212860849f82126608496821258080218200560892801de92077a201d8700749f81d26e0749601c66c0718a01e4a00661c0192580632501869c061a501866c0618a01a4a0057a2015258051a70164a0047a2011870044a701127c0449901125804325010c64041a70106940419f01066c0418a011e8a037a200d87e0361c00d2860349f80d2660349680d2580332180cc7e0331980cc560331380cc420331000de8a027a20092860249f8092620249680925802321808c7e02315808c4e02310808c400219f80864e0218d808628020218080560201500803e02004009e8a017a200587e0161c0052860149f8052660149680525801321804c7e01319804c5601313804c420131000467e0119980464e0118d8046280101900407e00 i
def c0Tags := dagTraceTags c0Mask 54 (dagTagBases c0Stock 0xf7addffeb8e3823f7bbf555d75f296358c3ef1c2163fbd0a55efbf71bd332beae2de18c2dc5857a57 0x892ec2f8b0c3001f39b6314d34fc83138436d140133df50045aebb73d9332bca60d41882dc5816a16 54) 9 c0Data
def c0States := dagTrace c0Mask c0Stock 9 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNode c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 300 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 9 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 300 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_0 : treeBlock 0 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_32 : treeBlock 32 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_64 : treeBlock 64 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_96 : treeBlock 96 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_128 : treeBlock 128 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_160 : treeBlock 160 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_192 : treeBlock 192 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_224 : treeBlock 224 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_256 : treeBlock 256 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_288 : treeBlock 288 12 c0Check = true := by decide +kernel
theorem c0Mrg_0_0 : treeBlock 0 64 c0Check = true := @treeBlock_merge 0 32 32 c0Check c0Blk_0 c0Blk_32
theorem c0Mrg_0_64 : treeBlock 64 64 c0Check = true := @treeBlock_merge 64 32 32 c0Check c0Blk_64 c0Blk_96
theorem c0Mrg_0_128 : treeBlock 128 64 c0Check = true := @treeBlock_merge 128 32 32 c0Check c0Blk_128 c0Blk_160
theorem c0Mrg_0_192 : treeBlock 192 64 c0Check = true := @treeBlock_merge 192 32 32 c0Check c0Blk_192 c0Blk_224
theorem c0Mrg_0_256 : treeBlock 256 44 c0Check = true := @treeBlock_merge 256 32 12 c0Check c0Blk_256 c0Blk_288
theorem c0Mrg_1_0 : treeBlock 0 128 c0Check = true := @treeBlock_merge 0 64 64 c0Check c0Mrg_0_0 c0Mrg_0_64
theorem c0Mrg_1_128 : treeBlock 128 128 c0Check = true := @treeBlock_merge 128 64 64 c0Check c0Mrg_0_128 c0Mrg_0_192
theorem c0Mrg_2_0 : treeBlock 0 256 c0Check = true := @treeBlock_merge 0 128 128 c0Check c0Mrg_1_0 c0Mrg_1_128
theorem c0Mrg_3_0 : treeBlock 0 300 c0Check = true := @treeBlock_merge 0 256 44 c0Check c0Mrg_2_0 c0Mrg_0_256
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 300 c0States c0Moves c0Links 0) c0Stock 9 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Mrg_3_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 10, c0Goal)

def d6Mask : Word := 0x22222222222222222222222222222222
def d6Goal : Word := 0x22222000202020002200000000000000
def d6Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [39497, 291377, 553513, 815641, 1088013]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[57, 61, 77, 85, 109, 113, 93, 117, 121, 125, 57, 61, 29, 45, 49, 53, 69, 81, 89, 101, 105, 73, 21, 25], rfl⟩
def d6Sample : DagSample := (0x6271169b4b279309c4ca6d349b43a5d289c48a5522934b25d0a9543a3d168f46a3d289541a4d0c8e45239188e4924d, 21)
def d6Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d6Data : Forest := fun i => decodeNode 1 6 0x3e i
def d6Tags := dagTraceTags d6Mask 21 (dagTagBases d6Stock 0x1ffe31fd0e759dfb9b9bbe9dff1 0x7bc21dc063519da998b3a95bd0 21) 5 d6Data
def d6States := dagTrace d6Mask d6Stock 5 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNode d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 1 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 5 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 1 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Blk_0 : treeBlock 0 1 d6Check = true := by decide +kernel
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 1 d6States d6Moves d6Links 0) d6Stock 5 = true := d6RootAll
theorem d6Known : Known d6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Lower : Lower d6Mask d6Stock d6Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d6Autos _ _ _ d6Known _ d6Roots d6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d6Fact : Bound := (d6Mask, d6Stock, 6, d6Goal)

def d7Mask : Word := 0x88888888888888888888888888888888
def d7Goal : Word := 0x88888888888880008800800000000000
def d7Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [24107, 286247, 554539, 810511, 1089039]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[47, 59, 79, 63, 83, 87, 91, 99, 103, 107, 95, 115, 43, 71, 75, 39, 15, 51, 55, 67, 27, 31, 23, 35], rfl⟩
def d7Sample : DagSample := (0x46630d96c86632596c8e4f0b95c3e3f2395c6e3f0994c363b2194c663b2593c1e4f078bc563b138bc562f, 19)
def d7Links : DagLinks := dagLookupLinks 0x142850a1428498300781 0x12030801c3e1c1a4b0ac404314180f080382010001f 7 3 12 4 1 5
def d7Data : Forest := fun i => decodeNode 3 15 0x6200e3c383258588098a101e201c402080f8 i
def d7Tags := dagTraceTags d7Mask 19 (dagTagBases d7Stock 0x7eab0a2a9eaff116abf87c3b 0x1c8a08088e8dd01489e87c1a 19) 6 d7Data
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

def d8Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def d8Goal : Word := 0xa0a0808080800000a00000000000000
def d8Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [42577, 291377, 553513, 815641, 1091091]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[57, 59, 83, 91, 99, 107, 113, 121, 115, 123, 57, 59, 27, 43, 49, 51, 67, 75, 81, 89, 97, 105, 19, 35], rfl⟩
def d8Sample : DagSample := (0x6271159ac966b2596cd26b1198c86632194cc2630d96c363b158ec663b2c96c26530c8e45239188e4a253, 19)
def d8Links : DagLinks := dagLookupLinks 0x1309848622f2783c1e0f061b0180c058ac03401 0xf02438090f62438c90d63030cc0b0242ccd0ac38264b086271d880633614c98431a0cc50203204020001f 9 4 12 5 1 6
def d8Data : Forest := fun i => decodeNode 4 16 0x624c324c630733073343c38192c1627162013361326131a131410321008101f0 i
def d8Tags := dagTraceTags d8Mask 19 (dagTagBases d8Stock 0x7fe31eeb9d22ffde1f73fff1 0x1dc21cc98d00dede1d63bbd0 19) 6 d8Data
def d8States := dagTrace d8Mask d8Stock 6 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNode d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 16 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 6 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 16 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 16 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 16 d8States d8Moves d8Links 0) d8Stock 6 = true := d8RootAll
theorem d8Known : Known d8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Lower : Lower d8Mask d8Stock d8Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d8Autos _ _ _ d8Known _ d8Roots d8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d8Fact : Bound := (d8Mask, d8Stock, 7, d8Goal)

def d9Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d9Goal : Word := 0xa0a0a080a0a0a000a000800000000000
def d9Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [24109, 286247, 555565, 810511, 1088013]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[47, 61, 103, 77, 79, 85, 87, 63, 109, 117, 95, 93, 45, 71, 101, 39, 15, 53, 55, 69, 29, 31, 13, 21], rfl⟩
def d9Sample : DagSample := (0x4e670b95c8e67329d48a4d0a9543e3f2395c6e3f0793c3a3d229546a3d3299c1a4d078bc5a3d138bc5a2f, 19)
def d9Links : DagLinks := dagLookupLinks 0x142850a1428498300781 0x1203886243e1c1a4b0ac4043141813080782010001f 7 3 12 4 1 5
def d9Data : Forest := fun i => decodeNode 3 15 0x723123c383258588098a1026203c402080f8 i
def d9Tags := dagTraceTags d9Mask 19 (dagTagBases d9Stock 0x7eab0b2adeaf7102baff1e2b 0x1c8a0908ce8d500098ef1e0a 19) 6 d9Data
def d9States := dagTrace d9Mask d9Stock 6 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNode d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 10 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 6 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 10 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_0 : treeBlock 0 10 d9Check = true := by decide +kernel
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 10 d9States d9Moves d9Links 0) d9Stock 6 = true := d9RootAll
theorem d9Known : Known d9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Lower : Lower d9Mask d9Stock d9Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d9Autos _ _ _ d9Known _ d9Roots d9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d9Fact : Bound := (d9Mask, d9Stock, 7, d9Goal)

def d10Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d10Goal : Word := 0xaa008800a800000000000000000000
def d10Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [42577, 305745, 566851, 837187, 1091091]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[83, 85, 99, 103, 113, 87, 117, 115, 119, 83, 85, 99, 81, 71, 67, 97, 101, 49, 51, 53, 55, 19, 69, 21], rfl⟩
def d10Sample : DagSample := (0x4663309c42e57289c48e573299c2a552399c8a553098c26532198c865328954a253, 15)
def d10Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d10Data : Forest := fun i => decodeNode 1 6 0x3e i
def d10Tags := dagTraceTags d10Mask 15 (dagTagBases d10Stock 0x7fffd550f55cbe156bd 0x2eefc440644cbe0549c 15) 5 d10Data
def d10States := dagTrace d10Mask d10Stock 5 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNode d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 1 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 5 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 1 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 1 d10Check = true := by decide +kernel
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 1 d10States d10Moves d10Links 0) d10Stock 5 = true := d10RootAll
theorem d10Known : Known d10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Lower : Lower d10Mask d10Stock d10Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d10Autos _ _ _ d10Known _ d10Roots d10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d10Fact : Bound := (d10Mask, d10Stock, 6, d10Goal)

def d11Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def d11Goal : Word := 0xaa00a800a800a000aa00800000000000
def d11Stock : List Word := [0x88008800880088008800880088008800, 0xa000a000a000a000a000a000a000a000, 0xaa000000aa000000aa000000aa000000, 0xaa00aa0000000000aa00aa0000000000, 0xaa00aa00aa00aa000000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [24109, 286251, 553513, 810511, 1088013]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[47, 91, 107, 61, 77, 79, 57, 93, 59, 109, 121, 95, 43, 45, 75, 89, 105, 27, 29, 31, 15, 73, 41, 25], rfl⟩
def d11Sample : DagSample := (0x5a4d349e4d26d0e934b2790f8bc3e5b349345a6d2c9341e4d0f8f4563925934966b159ac3a5d0e8f4965b2c974365b0d8ec5a3d2593cd26b0793c3239158ec924d2c96c1a4d078bc5239158bc5a2f, 35)
def d11Links : DagLinks := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58838808807e57e07e07c17637606c56a16436406406406216205855615415215014e14c14a14814803e503e001 0x73870d24b16b10233143e010f18f1d99e3a03c73870ce4b16310223143e010e00c1bb203631c6a038d30e19c962b620426287c021901e3133460650bc04170082dc3859258ad881018a1f00854678a0cc94b182833e4f260980712b1e24028478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 7
def d11Data : Forest := fun i => decodeNode 5 17 0xc79d33ce81e770e340617640b18e58072d871492ca01e4ccd24651201090083b0e19258c620619e2d8c1267c8930380e198f0a0504c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def d11Tags := dagTraceTags d11Mask 35 (dagTagBases d11Stock 0x7df3dce706c9b46b1e9431fc692d7d34d2d830196eab 0x34a318c60e1890290e3ca1b84825ac3090c831f96a8a 35) 7 d11Data
def d11States := dagTrace d11Mask d11Stock 7 d11Data
def d11MoveCert : List (DagMoveRecord 128) := []
def d11Moves := dagMoves d11MoveCert
theorem d11Autos : DagMovesOK d11Mask d11Goal 128 d11Moves := dagMovesOfCheck (by decide +kernel)
def d11Check := dagCheckNode d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) 61 d11States d11Moves d11Links d11Sample d11Tags
def d11RootAt (token : Nat) : Bool :=
  let s := rootState d11Stock 7 token
  !dagAllowedRoot d11Witnesses s.2.1 || dagLocal d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) s ||
  dagRef 61 d11States d11Moves d11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11RootAll : treeBlock 0 32 d11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Blk_0 : treeBlock 0 32 d11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Blk_32 : treeBlock 32 29 d11Check = true := by decide +kernel
theorem d11Mrg_0_0 : treeBlock 0 61 d11Check = true := @treeBlock_merge 0 32 29 d11Check d11Blk_0 d11Blk_32
theorem d11Roots : dagCheckRoots d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) d11Witnesses (dagRef 61 d11States d11Moves d11Links 0) d11Stock 7 = true := d11RootAll
theorem d11Known : Known d11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Lower : Lower d11Mask d11Stock d11Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d11Autos _ _ _ d11Known _ d11Roots d11Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d11Fact : Bound := (d11Mask, d11Stock, 8, d11Goal)

def d12Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
def d12Goal : Word := 0xa8880000a0000000800000000000
def d12Stock : List Word := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [24109, 286251, 548391, 810511, 1088013]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[47, 77, 79, 99, 103, 107, 109, 111, 47, 77, 79, 99, 15, 39, 43, 45, 71, 75, 101, 105, 35, 73, 13, 97], rfl⟩
def d12Sample : DagSample := (0x1399c966b329b4d26d349ac46632399c8e4f2593cca670793c866322934924d3098c1a4d078bc4e2f158bc5a2f, 20)
def d12Links : DagLinks := dagLookupLinks 0x148b4c1 0xc183c60b18109001f 5 2 10 3 1 4
def d12Data : Forest := fun i => decodeNode 2 12 0xc62c6109107c i
def d12Tags := dagTraceTags d12Mask 20 (dagTagBases d12Stock 0xffff0fe52f79adfb3edfcff2f 0x7bde0bc42758a5ba369dc7b0e 20) 5 d12Data
def d12States := dagTrace d12Mask d12Stock 5 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNode d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 4 d12States d12Moves d12Links d12Sample d12Tags
def d12RootAt (token : Nat) : Bool :=
  let s := rootState d12Stock 5 token
  !dagAllowedRoot d12Witnesses s.2.1 || dagLocal d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) s ||
  dagRef 4 d12States d12Moves d12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12RootAll : treeBlock 0 32 d12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Blk_0 : treeBlock 0 4 d12Check = true := by decide +kernel
theorem d12Roots : dagCheckRoots d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) d12Witnesses (dagRef 4 d12States d12Moves d12Links 0) d12Stock 5 = true := d12RootAll
theorem d12Known : Known d12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Lower : Lower d12Mask d12Stock d12Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d12Autos _ _ _ d12Known _ d12Roots d12Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d12Fact : Bound := (d12Mask, d12Stock, 6, d12Goal)

def d13Mask : Word := 0xaaaaaaaa00000000aaaaaaaa00000000
def d13Goal : Word := 0xaaaaa88800000000aa00800000000000
def d13Stock : List Word := [0x88888888000000008888888800000000, 0xa0a0a0a000000000a0a0a0a000000000, 0xaa00aa0000000000aa00aa0000000000, 0xaaaa000000000000aaaa000000000000, 0xaaaaaaaa000000000000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [24109, 286251, 548391, 815657, 1099299]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[47, 109, 59, 61, 99, 103, 107, 57, 113, 117, 115, 63, 43, 45, 101, 105, 51, 53, 55, 97, 39, 49, 41, 35], rfl⟩
def d13Sample : DagSample := (0x189c4ca6d169b4c2711a8f4d26b159ac5a3d198ecca671399c563b188e4d26d3098c4663148e44e2f158bc5a2f, 20)
def d13Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0c0a2a0a091901801 0x16038b01851922407120388c383c9619880a654431a198a080a82010001f 8 4 12 4 1 6
def d13Data : Forest := fun i => decodeNode 4 16 0x18a324601c3c38192c1620132a131a1314102a1008101f0 i
def d13Tags := dagTraceTags d13Mask 20 (dagTagBases d13Stock 0xf6670999886f9cf6964706f37 0x54460888802714b6960502b16 20) 6 d13Data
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

def d14Mask : Word := 0xaaaaaaaaaaaaaaaa0000000000000000
def d14Goal : Word := 0xaaaaa888a8a8a0000000000000000000
def d14Stock : List Word := [0x88888888888888880000000000000000, 0xa0a0a0a0a0a0a0a00000000000000000, 0xaa00aa00aa00aa000000000000000000, 0xaaaa0000aaaa00000000000000000000, 0xaaaaaaaa000000000000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [42577, 301641, 563781, 828995, 1099331]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[77, 79, 83, 85, 91, 99, 103, 107, 109, 113, 121, 87, 71, 75, 81, 89, 101, 105, 97, 67, 69, 73, 65, 71], rfl⟩
def d14Sample : DagSample := (0x349c4c271349b4a2712596cb25d3299c966b2395cca6d28954c2632399c8a552393c964f2c96c86632194c8a4d24934a253, 22)
def d14Links : DagLinks := dagLookupLinks 0x142850a1264418100781 0x1264883283e1c1a4b0ac544620198c88c502010001f 7 3 12 4 1 5
def d14Data : Forest := fun i => decodeNode 3 15 0xc931944c38325858a8b1013192628402080f8 i
def d14Tags := dagTraceTags d14Mask 22 (dagTagBases d14Stock 0x3cd610dca4a4b50e626ef182e6f9 0x389400142086b406202ce10262d8 22) 6 d14Data
def d14States := dagTrace d14Mask d14Stock 6 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNode d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 10 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 6 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 10 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 10 d14Check = true := by decide +kernel
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 10 d14States d14Moves d14Links 0) d14Stock 6 = true := d14RootAll
theorem d14Known : Known d14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Lower : Lower d14Mask d14Stock d14Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d14Autos _ _ _ d14Known _ d14Roots d14Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d14Fact : Bound := (d14Mask, d14Stock, 7, d14Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaa888a8a8a000aa00800000000000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [24109, 286251, 548391, 815657, 1072655, 1350157]
def c1Cuts : List Bound := [d6Fact, d7Fact, d8Fact, d9Fact, d10Fact, d11Fact, d12Fact, d13Fact, d14Fact]
def c1Chart : Option RowChart := some ⟨[47, 57, 59, 61, 77, 79, 83, 85, 91, 99, 103, 107, 43, 45, 71, 75, 81, 89, 101, 105, 51, 53, 55, 67], rfl⟩
def c1Sample : DagSample := (0xb2792c9343e391b9dcd26b329540653048e4523d148ecca751b8bc5a6d0f93c8e53349e48e552c8e4ca6d348e43e2f259ac965b159acc2710d96cb25d0b94c8e670e8e44e67168e41e4d2393ca2710d8e48a55158e462713299cd26d259348e571198c8a4d2198cca4d0a9543a3d2194c6a3d28954c2630994c363b168f4663b2593cb25b0793c3239158ec623924934a253069341e2f148e44e2f158bc5a2f, 71)
def c1Links : DagLinks := dagLookupLinks 0x4ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef409de813bd0277a04ef019dd833ba0677404ee809dd013ba0277404ee809dd013ba027720cee019dc013b50e76a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b50276a04ed409da813b4067660cecc09d9033b20276404ec809d9013b20276404ec809d9013b20276404ec809d9013b20276404ec809d9013b10676204ec409d7073ad0675a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d6813ad0275a04eb409d4893a90275204ea409d4813a60e74a0ce9019d2013a3067401ce8009d0013a00273e0ce7c09ce0739c0273804e7009cd8339b027340ce6809cc833980673004e6009cc013980273004e6009cc013980273004e6009cb833970272e04e5c09cb813970272e04e5c09cb813970272e04e5c09cb813970272e04e5c09cb813970272e04e5c09cb813970272e04e5c09cb813970272e04e5c09cb813970272e04e5819ca833950272224e4409c8813900672004e4009c8013900272004e4009c78338f0271e04e3c09c50b3890671204e2019c4013831670604e0c09c181383027040ce0029c0013800270004dfc19bf8137b126f604dec09bd0337a026ec24dd419ba03373066e40cdc809b883371026da24db409b489369026d00cd9c19b303365066c80cd9009b18335c1e6b804d6049ab83353126a604d4c09a903352026a404d4809a901352026a404d4809a883351026a204d4409a881351026a204d4409a803350026a004d4009a60934a0a69014d1049a0093400268004d0009a0013400268004d0009a0013400268004d0009a0013400268004d00099f8333f0267c0ccf8099d873390a67204cd8399b013330e66604ccc0999813330266604cc03998013300266004cb829970132c0a65804ca43994813251264a04c940992813240664804c900990093200264004c80098f8331f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131f0263e04c7c098f8131e0663c04c78098f0131e0263c04c78098f0131e0263c04c78098f0131b0e63214c64098b073160262c04c58098b013160262c04c580989873130262604c4c0989813130262604c4c0989033110662204c4409888130c166160cc2c0985813061660814c082981013010660204c00197f832fb125f40cbd8497b012f6025ec04bd4197a032f20a5e404bc80979012f2025de1cbb03976012ec025d21cb9c2973812e7025ce04b9c0973812e7025ce04b9c0973812e7025ce04b9c0973812e7025cc0cb980973012e5065ca04b940972812e5025ca04b940972032e4025c60cb8c0971812e3025c40cb88096f872df025bc0cb78096d872db025b604b60396c012d7065a81cb50096a012d4025a804b50096a012d3065a604b4c0969812d3025a604b4c0969812d3025a604b4c0969812d3025a604b4c0969812d3025a604b4c0969812d3025a604b4c0969032d2025a404b480969012d2025a404b480967872cf0259c0cb380965872c90a59204b183963012c60258c04b180963012c60258c04b180963012c60258c04b180963012c60258c04b141962812c50258a04b140962812c50258a04b140962812c50258a04b101962012c40258804b0c1961812c2065820cb040960812c10258204b040960812c10258204b040960812c00657c14af4195e032bb0657604aec095d812bb0257604aec095d032b51656614acc0959812ad1a55a04ab01955832aa0655404a945951852a30253a34a74094e8129d0253a04a74094e8129c065360ca68194c83299025282ca50094a012940252804a500949832930252604a481948832910252204a4019480128f0651c0ca3419468128d025180ca2c1945032880a50c14a1419400b27f064fe049ec493c85279024f2049d4493a81274064e21c9c409388126d124d02c9a0093401268024d0049a0093401268024d0049a0093383267024ce0499c093303266024cc04998093301266024cc04998093301266024ca0c994093281265024c80c990093201264024c80498c193181263024c604984293081261024c00c980092f8325f024be0497c092f8125f024be0497c092f8125f024be0497c092f8125f024be0497c092f8125f024b81c970092c87259024ac1c958092b01256024ac04958092b01256024a61c94c092981253024a60494c092981253024a60494c092981252064a404944192881251024a20493059258324a06494049241924812480648e0c90c4921032420248404908092101241064800c9000920012400248004900091e8723a0e474048e8091b872360646c048d4191a812350246a048d4091a812350246a048d4091a812350246a048d4091a812350246a048d4091a812350246a048d4091a812350246a048d4091a81235024641c8c02918012300245a1c8b409160322b064540c8a80913872270244e0489c0913812270244c0c8980912832250244a048901912012240244804890091201224024460c88c091103222024401487c190f0321e0243814870090e0121a0a43404868090d0121a0243404868090d0121a0243404868090d0121a0243404868090d0121a024320c864090c812190243204864090c812190243204864090c812190243204864090c812190243204860190c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012180243004860090c012170642c0c858090a83215024280c850090a012140242804850090a012140242804850090a012140242804850090983213024240c8441908812100641c1483809070120e0241c0483809070120e0241c0483809068320d0241a0483409068120c064160c82c0905032090641204810590201204024080481009018320206404048080901012010640204804090081201024000c7f828fe831fd023fa047f018fe011fc023f8047f008fe011fc023f8047ec18fd031f9063f00c7e008fc011f8023f0047e008fc011f4123e8047d008fa011f4023e60c7b858f5091e80a3d00478478ef851df023bc0c77418ee811dd023b80c76c18ed811db023b60476818ec831d8063ae0c75c08eb031d6023ac0475808e88b1d1023a20474408e8811d1023a20474408e8811d0063a00474008e8011ca1a3920c72408e4031c70638e0471c08e3811c60638a0c71408e2811c20e3820c6fc28df031be02378146ec18dc851b9023700c6e008dc011b802364346c418d8811b00635e0c6bc08d7031a71e34c0c69808d2831a4063460c68c08d1811a2063420c68408d0811a00633e0c67c08cf0319d0633a0467408ce0319b063340c66808cd0119a023340466808cd0119a023340466808cd01199063300c65c18cb031960232a0c64c28c9031900a3143462028c3831870230c0c61808c3011860230c0461808c3011860230c0461808c3011860230c0461808c00d17e0a2fc045f418bb8d177022ee045c858b901172022d83459c58b10b162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b101162022c40458808b00515f062ba1457408ae8115d022ba0457408ae0315b062b40c56418ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac81159022b20456408ac03157062ac0c55418aa81151122a20454408a881151022a20454408a881151022a20454408a881151022a20454408a881151022a20454408a881151022a00c54008a80114d0e29a0452838a405148022900452008a401148022900452008a2871450228a0451408a2811450228a0451408a2811450228a0451018a201144022880451008a1051400a2800450008a0011400227e0c4ec489d031351626a044d4089a811350226a044cc28998113302266044cc08980712d0e25a044b408950712906252044a018940112802250044a00893831270224e0449c0893811270224e0449c0893811270224e0449c0893811270224e0449c0893811270224e0449c0893811270224e04490389105122022440447c388f8111e0623c04470288e011190e23204464088c811190223204464088c811190223204464088c811180623004460088b83117022281c450088a011140222804450088a01113062240c448088901111062220442c68858110a062120c4201883831060620a0c404488081101022020440408808110102202044040880811010220204404087f070fc0a1f8043f0087c870f9021f2043e4087c030f8021ea1c3d4087a810f5021e41c3c80879010f2021e4043c80879010f2021e4043c80879010f2021e4043c80879010f2021e4043c80879010f2021e4043c80879010f2021e4043c80879010f2021e4043c80879010f2021e40439cb86f910d42e190642f8a85c8b0ad321522426508481308a1a0fc641ccb8398106b220d40c180a82e8705d020b80c16c182d030570e0aa1412ca820950372a05a5405978078f00529ff84bfcc97f416fe705fc03bf7047eb0cfc839f8e0bf0c47db1afb211f6013ea087d08efa005f3e0be7427ca90f8931f0a23e1017c008f7725ec4abd7067a620f490de7283cdc27988cf2b19e5213c90578d92f1909e1e53bfd077e06ef325dc683b80376820ecc11d9413b1c375ba0eb605d5c43a9c775284e9c25d264ba4c074512e8a01d0443a08073e8ae7d01cfa039d8773692e5171c8e538f4a71a12e1871c1e4b80cc6fd12def2dbcc4b77496eb8cdcf21b86636f466da12db305b601b69c96d284da309b401b67c16cb12d9601b2c03630a6c38ad8701b0e0360c46bc16d7801ade4b594a6b202d6305ac01b57c16a998d4c1da902350866a100d3a21a68334d0069a00d3011a4c53490269182d2109a2e5345c06890ad1105a163342c068388d0701a06233f4667e80cfd019e84b371866a10ccb259844b2a986518ec973191e43200f6389ec557189a4312c26220ec410d87c1b0ec361c84c312185a230ac261502c231d83a33044c6058cc0b018140b008860082bff097f81afe825fb08bf6017ea0afd015f70cbe6217c812f7085e992bd10979e12f2855e404bbe2977c02ee845d520ba90574632e7c45cf02b971d72e02e4855c882b900571c12e3415c488b880571002e1c15c10ab79256ec1adb495b40ab64116c412d60a5a714b432d68212d00159e86b3b096740acc0a59782b2f016503ac35b58680b04255f64abd4657984aec1d5d21ab9c257284ade1d5ba0ab6c256b0aad4095a412b3065628eab83556e0aab4a55584aa90954e12a80754f82a9d0953612a5c454a84a8e1d50e3a9fc853c0ea654d4ca02984452f06a5e014bc02968452d00a5a014b20a960152c00a54114a802950052a00a501148e4a8d1351592a202d42e4a81134fe109ef353cc4a75cf4e41e9b06134c5266cb4c91297e512ec425d024b70c96b0d2d01a59434b18495c1d2b02255824aa8294f1928c4a50c34a180941092820250404a08093b1925a724b404950691c392321a460148a869130920c6a414148202903051ee623dc047a848f4051e4123c41477848ef011c46a3880471008d8291b0023447468028cb151883a30c1461808c00d17c122dc745b808b311166022b85456048ab05152122a40454808a9011463228034491c8920110a6a208343f8687d090d88a1a4342e1a85b050b60216424261a84c010921a124042306845050802a10004199a82b210540a08c74108480b590160200c8400067f820fe431fbc33f7027e620fb659f2913d7b67ab10f5409e9843d2047a304f3251e5c23cb0279114f2009e1c93c20678208efe19df423bc8877804eea19dd013b51476124ebc19d44d3a70674c08e9021cecd39d0273904e6439cc023970472230e4401c8413900271f04e3c09c74138e8071130e1439c0c7381026fe10dfa09be4437c806f318dc879b78636d866d128d9e11b381366046c228d8401b041360806bf08d7c09ad4935a806b404d6801acc1359026b104d6201a9ca3510a6a104d3829a70034b8a69700d1a51a2833450068418d06099ec833b8867508ce6119b073358266a04cd0119982332046592ccb20195c232b0264f1cc86618ec831b0a63210c524987ca30e8461520c261184813088260a1cc140182023038260604c0a0980052ff825fd08bf8097d862f88a5e530bc809768a2eb865d700bac09730a2e6005cc00b980172822e4045bf24b7e016fc02df805b624b6c016d802da825b500b68096d002da005b400b564969462cf0e59818b262963852c38e57e24aceb957c82aa9454c24a6ab94b872911851b1ca18793f4f270b84d82499a593109256304a61893e3925c82490a48828904311ec723b884644c8ba391548226904442484af9021d1f8ae3c9a0754f8e35d1b83a34c9065cf0c1e716c5e2b58c525189b651254622c7842ea880170f52c1d4583690067960c2b216c642a6c84fd408ec410a4c1d110325f054c008a7c0e8b018530213e02574003200001 0x130e31c4c30c7130a31c4c398c130c6304c3b0e130c92c4c28c5130831c4c18c7130431c4c230f1308c384c1a4b13043144c124c12f8f444b0b0e13026204440c512a892c482188110e3144c018c11a4c3c4bf8cc12be92c481988110c314467b0f12bc92c4a998812043144bf00a12fc6344be80a12fa0344be30f12f46284bd8cc12d2f444bdb0e12026204428c512f403c4bc80f12ecc3d4b3b0e12a092c48018812ee3144bcb1212f03484bbbd112ea9314b324b129e62047f8c512d60284b9a5012d46404bb0d212ecf444a718811fc3144ba80212e83184ba3d112d0c384a698811fa3144b900a12e23284b80ca12de3284b600712e6f444b2a4b12986204420c512e6f444b224b12966204418c5118a93c4b88ca12e03284b700712da3284b90cc12e2f444b830e12de92c4b718c52da6204b600992940084b53d112c692c4a498811f83144b598d12d4f444b124b129062047d8c512d23304b40c612ce6484b3bd1128c92c47c98812cc3144b2a5012c66404b225012c46404b2bd112c8c384a298810fe3144b1bd112c4c384a218811f03144b0b0f12c063c4afa4b11ee62043e8c5128692c43e0c5128492c47b18812bc3144a0a4b11ea62043d8c51280f4447a30e10f492c4ae98c12b86244ada5212b46484adb0e127e92c43c8c512b4c3849f24b11e66204ac8c512b0c484ac3d112ae92c47918810f03144ab00412aa0284aa24b11e262043b0c5128692c43a8c5128492c47818812a63144a03d111dec3843a24b12a43344a88cd12a4f444a8b0e128e6204770c510e60084a819212a0f444a724c528c92c476988129e3144a624d12926344a5a4d12906344a70cf129a0184a50c71298f444a5b0e128a6204390c5129431c4a4bd11290c384a218811d83144a38cd128c63c4a2a4d12886344a03d111d6c3843824b12869484a119212820484a03d111d4c38437a4b127e94849f192127a94849d192127264849c1921278c3c49d30e127292c49b0c5127602849d30e127092c49a8c51272c3849c24b126831449bb0f126cc3849aa4b126862047080f5264c4849930e125e92c4370c512666284993d1125c92c4368c51262948498012125ef4449724b10d831449680a125a02849598c1254630494b12125803c49630f124e6304930cc124ac3c49230f123a648494bd1124ac38490a4b122e6324358c512569484950121252f4449230e124092c48e18f922c6324350c5125062849380f124c028492bd11248c3848fa4b123663e4348c51246c484910121242f4449030e123e92c48d18f922a6264340c5123a93c48e24f123c33448da4c123af4448e30e123692c48d18810ce00848c807122801048c0041224628446804122262848818a121e62848718a121a62848ba4f121831c48b24f121631c485004122ef4448b30e122a62048480410cc0084840c71224f44488b0e121e92c4860cd92286484898d21224f4448830e121c92c4858cd911a33c488bd11220c38486a4b121ef4448730e121a92c4840ca9218f44485b0e12143254848c91210314483989120c0284838cd120a32847181251c003d48300a1170029482a4f120892c47898810c231447ba4b12066204300c511ec92c478188120431447a3d111dec3842fa4b12020244801921200f4447f24c51f292c47698811fe31447e18d11f663447f0cf11fa01847d00711f8f4447db0e11f06204760c511f401c47c98f11f063447a3d111d6c3842ea4b11ee94847b19211ea04847a3d111d4c3842e24b11e664847924f11def44475b0e10b692c478a5211e0648477bd111d4c3842d24b11dc02847698f11d8628475bd111d4c3842ca4b11d0348474a5211cc948472a5211c894847330e11ca92c47400f11ce32847330e11c892c472b0e11c892c46f80f11c6f5447124f11b2028471010118a02847099011ae03446b00d11c064c47031211aa03446f8cd11bc34046e8d011b633446d0cd11bcf4446eb0e11b892c46d98811b43144653d211b034946c8ca11b0f5446bb0f11ac63046a8cd118cc3c46930f11a8c3c469b0f119ec3c46925211a86484698d2119e0484590d21198f4446230e118492c45b988115233246925211a26484680d2119e04846724d119a3344663d11186c38460a4b116c6204588cf91503324658035194f4a46300f119263c4640cd118e048463b0f118c03c46330f118a328462a4f1188f484623d11186c3846024b116a6204578cf9184f484613d11182c3846024b11686204570cf914c32646030f117e04845fb0f117c63c45f30f117a63d45e18f117603c45ebd21178c3c45c18a5176c3c45d0cd917233445d312117293c45c18c916ef4845bbd1116cc3845aa4b11686204568cf914a32645ab0f1168c3c4593d211660344593d11162c38457a4b115c6204568c51160036456002115ec3c45730f115ac3c45630f114601c45580711426344500ca113e63444f18d113a63444e18d113663444d0ca113232844c0ca112e32844b0041152f4844a8c7112831c45500d1126010454bd11150c38453188114a31445380d912401045330f112231c452b0f1148010450bd1113ec3844ea4b113433e44a8cd9118314451992114434844c8cf1142f4444f30e113892c44a0cd9116314450004513ef4444f30e113692c44c0cc911431444ebd11138c3844da4b112e3324488ca911231444d3d11132c3844c24b112e62044b00a912af4444a30e112693244924c11223144480cd911c03e4478c7112034a4478cc111c326446807111c64a4468cc111862844598a111462844498a1118f44445b0e111492c4449881110930443a4b10ec6204308c510fa92c44318810c031443e24b10ea62043d3d110e8c3842fa4b110a02444218d110233444198d11003344410071108f44441b0e10fe6204390c5110401c440bd11100c3843f18810e231442f00210fe63443f0cd10f4f4443830e10ba92c43ea5210f864843d81210f4f44437b0e10b892c43c99210f093c43b98910e8f4443830e10b692c43b25210ea64843a3d110dec3842d24b10e602843918a10e23284383d110dec3842ca4b10dc948436a4f10dcf44436a4b10d8620435a4f10d493c434a4c10d6f4443530e10d292c43418810ce33e4330c990ce6304328c710c831c4318c710c431c43318c10caf4443230e10c692c43118810bef4442eb0e10b692c430a5210c064842fbd110b8c3842d24b10bc32842ebd110b8c3842ca4b10b6f4442d30e10b292c416bd11026c4942c30f8ecec38409a524fe893e3c324b0e566253899880b9a31419d80210aec493d1b0e10ac9493a824f4e2492c2e618810aa34919d0c5105725042a3d28f62f443f93128f96c38429a4f4e52931388a4b0b966204290cf46723144154940f44f4438830e10a294a42824f909e93242724c0ce864a30118c909a3251ca0c64670314414c940f42f44387b0e0b9492c426192909663e42518c89f234a2030cc87263263871880cbe3352e48c5095603519b002109292c386988109032b3000c6cbb03152e40c5108e02b202006c7a20131c8803c6e200919a8020f3ec3842318d8b8e31419a0020f9292d3cf24b108a62b4221880cbc32b3118c9d08631f2eb8c54b8c31425500ac89a027421007c7a00131c8003c6e00091998020f9092d3cea4b0e4e627386188095202b226009c80601b1b780246640083ce30e0e1692c2e298809503361e70c790820363e3a4b4f3692c393189ce1462032e8cacc443272ff8c6cbac3152e20c5108002b41f804d07c008418c941064f4441e3104fd0c3d3cc30e0e9c94939ca4f4e1292c2e1988099a33d1988c510652504163d10f2ec383a6a4f4e1092c2e1188066031441e80d907493041e4941076f4441830e102494a3f824c8f8a92c3839880b8231425380a465e00841d310107232841c00a106e33041b990106c03041b0d0106a03441a00710632544198040fdef493cb3d10e98c4938330e0ce49492e024b09ee649197188105e34241900450632504163d11060c413f3b0f4f2ac3839c24f4e0a92c2df988099833d1968c5105f2504173128fdcc3d3b330e102294a3f724f4ef892c3821880b7c314196002101ef493ca3d10ec8c49381b0e0d549492dea4b0a80649195988105a0424160048f88f453c9bd10e46c3f38130e0cb894330fa4fcbf89332eaa4b4b7892c253190c89263f20018cc79a62b1c6989c6dc62119518810483434100cad03631f415810d05402b414807d050013413b124f24c384132524e0292c2dd988104a3491948c51049250411bd28f58f444073128f86c3841124f4e0092c2dd188104233d1940c510412503c8bd10dfec3840fa52903c93e40ea4c8d5264a40e0c9464e31440dc940f20f4437f30e0b7292c40d192903263e40c18c8a7e34a2240cf902cf4440bb0e0ffc94140024d4f8292c3a598f4dfa6203388cf4b7031427b00f464a00840b3d51018c3d3e030e102a94937e24b0b6e62040a0d2464831440abd10f7ec382db0c5064600840a3d10f7cc3837da4b0b6a6202478cd8924036407c940fdaf4a3debd10fd0c4a3e530e0e4293d403a4d8e3693137d24b0b686202148cc464431440981090260364093100fd8f483f3b12102204040800d101f2504063d34f78f4440530e0e4093d40324d8e3493137ca4b0b666202140cc4642314407010501a0354063d10df06202d90c5064000840298a10160483e54941014f4437ba4b0b6262018f8c50ece04a40480f9010024403c94100cf44402990900831d2d80c5100601d18f002100862840198a10052543fd8d20fd6c3d3dd30e0ffa94937a24b0b5e6203fe0d24ff434818e8c51005250400bd10ffe94d4002504f7292c3b11924de66203538d24bf231b2d70c5091a02b18e0021000f543ffbd20ffcc543fc80f0ff00483fec940f70c382d68c506360083fe4940fd4c3d3dbb0e0de492c2d61880ac834e2450cd879431e24600d8ff6f453fd3d10ff29433fc24fcfd29313dda4b4f6c92c3b098fce3e6273789880d943433530cfcca032b30e8c9cbf031b2ea0c54b563143fb810c96602b3fb004cfea0083f6bd50fd0c543ee98d0fa03343fa0100fe60343f7c940fd6f4d3dabd10fccc3838ca4c4de092c3f118d8fb86342d518809e63493eb8cd8f9e3342128cc46343143f90104fe20353f83100fb63283e700a0fdf2503f63d28f68f443f3b128f84c3838c24c4dde92c3f098d8fb46342d49880fac3363e68cd084833118c8c50fdc0423f700d8fb23283e600a0fdb2503f63d10ddc6202d40c509e403d18c0020fd72503769880b4e3143f500f4fd203c18b8020fbe3283e980a0fd12503f3bd10dd86202d30c5062c0083f34940f84f44375a4b0b4a6202788cf462a3143f28128ecc03e3f20030fc663c3e900a0fc52503f0bd10fc0c383ef9938fbc3323750c509e003d3ec0074fa201c18a0020fbaf453ee3d10fb6c3f3ed30e0fb26433d99880ebe33f3a48cccdd23142b1010ca7a03f27a00cc91001f1fe803c6d80091898020912f483ec0ca09de0483ebc940facf443eab0f4fa8c383e99938dd03143e90074fa201c2d20020fa0f453e7bd10f9cc3f3e6b0e0f986433d91880ebc33f3a40cccdce314364010cd4803f33780ccc9e01f2fb003cba60092d18020f7af543d88d50f0c0403e24940f74f4e3dabd28e3cc3d37330e0c9c94130e24f4b4292c243190488c63d1881880f5a34a3d40cc8f4a31a3e58104f940113e4a550f906543e38d50f8c0543e2b100f5203c3da3d20f583483be0100f892503e03d38f78f4a38eb0f4dcac38326a504c3693d2d024b090a64122298f461e6203d80d28f4e3323d20c68f860413e10044ece0543e0b124f80c383dfa524dc892c2cf9880f7c3491870c50f5c0493dec940f78f44371a4b0b3c6201868c50f5603e3d30098f763483b30120f752503dcbd28f7093d37124b0b3a6203db8cf4f6c33c1860c50f5403d3dac940f68f44370a4b0f666342ce18809dc33d3d90cd06163143d78128f632503d83d10f5ec3e3d730e0e3893137024b0b366201850c50f5203e3d6c940f58f443d5b128f54c3836fa4b0b346201848c50f5204a3d44940f4ef443d33128b326201840c50f4b2503d23d10902c3836f24b0b306202888d0879031e3cc3d24f28f443aeb124dbac38351a524b2e92c29d992460e6203c40d24f2cf453c9bd10e8ec3f36e30e0d1c94333724fcbea9332e924b4b2c92c288190c9da63f1fd98cc78e62b1c4989c6d66211831880f0a3433c00cfcef63333bc0cacee43273b80c7ced631b3b48c54f460433d100acf4201f3d0004cf3e9493cf2520db692c3ce9920b2a6203ce0d24f363481828c50f340493cc8120f312503cabd10f2ec383a324f4e6e93136d24b0b286202658cc46083143be80c4f2d2503cabd28e8ac3d36cb0e0cda93d2c9a4b09d863d1819880efe33d3ca3d14f26f443ae30fcdb0c38362a50cd4493f2fa24ccba292d2c924b0abe64329d18fc7f46331e318ac7106271b518846046203c68d0cf0e33f3bd0ccceee32b3b88c9cede31f3b50c6ced03153c9010cf2202b3c8007cf1e0133c73124f1ac383c62524dae92c3c59920b226203c50d24f123481808c50f112503c3bd10dacc382c824b06006203bf0cf8ef23323b38c50efa03e3ad80c8a7001a3c30020f0b2503c23d28f0693d3c124f0daa92c2c79880f0233d2758cc45fe3143c04940efef4436a30e0b1c92c17f1880efc34a3b30c50efa04a3a180c89d201a3be0020ef72503bd3d10e88c3e2c6a4b05fa6203bc8d28eb604a3a180f87f201a3bc4940eeef44369b0e0eec94a3baa4f8ee89322f998c8ee632517e0c50ee52503b8bd10da4c38345a50878862917d9880ee12503b7bd10da2c382c624b0edc64a3b698f8ed86322750cf8ed72503b53d10da0c382c5a4b0a7264a286990878662a1b49880a7004a27480f87f203219f0020ed32503b43d10b1462017c8c50ece04a3b300f8ec92503aebd10e84c4a39ca528eb494238da4f8b126201f68c945f03143a0a520e80c4839c2520eca0283b24940eb8f443aca508e3493e3aa24b0b106201f60c945ee3143b180a4eac64029b8154ec52543b08120ec06343af8cd0ebc0343aaa500ebb2503ae3d10e7ec3e39ba4f8ea692c2c398807d632517b0c50eb60253ad4940eb2f443ac30f8eaec383ab2528eaa92c39f18f8c943292c30c505ea0083aa3d10ea6c382c298805e83143a900f8e9d2543a13150e729543a880a0e992503a3bd10e6a94238ca4f8e5e92c2f918c4b086201f40c945e63143a80134e9e0293a74940e9af443a330e0e8294a39e9934e5c6202f88c94b063141790020e992503a2bd10e80c4a39c2528e6894238c24f8be06312c118807ce3251788c50e96f543a518d0e626403a48cd0e900343982500e8f2503a33d28e8af4439fb128e6e94a396a4b0bde6312c098807cc3251780c50e880313a18094e852503a0bd28e80f4439fb0e0e7c9362c00c505de00839ebd20e78c5439d8d50e7405439cc940e70f4439bb0e0e6c6362bf8c505dc00839ac940e68f44399b128e64c38398a4f8e6092c2bf0c505da008397c940e5cf4a396b0e0afa6201760c50e5804a390bd50e369543958100e54028391c940e3cf4438ca528e2e92c2f718c4af86201ed0c945d63143948104e500293938d50e4c0543929900e3094839200a0e472503903d28e3af4438d2528e2c92c2f698c4af66201ec8c945d431439100a4e432503903d10bd83252bd0c505d200838f8120e3d25038ebd10bd66312bc98805d031438e0128e3725038d3d10af03141738020e3325038c3d10aee3141730020e2f25038b3d10aec6201728c50e2a04a38a00f8e12f49381bd10df4c4936eb0e0d3e9492baa4b0a686491721880e260363833d14e04f4437a310cde0c3f37330e4db8c3833ea50ccd493f31b24dcc309332e824b4ae892c284990c9cc63f23c98dc8846331e118ac7086271b418845c6620389010ce2203738800ace1e01f3872524e1a94836da4b0e186482b99880e163493850d205c4314384c940e0af4438430e0e0e93537624c4db492c2b918809943311708c50e0d250382bd28ddec3d36cb0e0cd293d2b8a4b09ca63d1701880e08036381bd14e04f4437e310cdf2c3f372b0e4db0c3835f250cd3c93f31aa4dcc2e9332e7a4b4ae092c2ac190ca6663f23c18dc8826331e098ac7066271b398845be620380810ce0003737f80acdfc01f37eb124df8c3837c24f4dc892c2b79880df634916f0c50df525037cbd10df0c4d37730f8dc6c3837624f8dee92c2b7188084e32516e8c50dec02a37a80a0de9250379bd28dda93137124b0ada6203790cf4de233c16e0c50de1250377bd10ddcc4a376b104dc2c383762528dd692c37518a8dd26282b618809c833d3740ca8dce3282118c945b63143734940dcaf443723138dc6c4a3713108dc2c3e31924d4c2c9312b5a4b08e863522018c45b46203700128dbe03e36f0068dbaf4536e3d10db6c4336d30fcdb2c3936c30e0d7894334ea4fccf493733424ccb9c92d2b524b0aac64329918fca0c63727198cc78062b1c1189c6cc62116c9880dae04336b00fcdaa03736a00ccda602b369009cda201f368006cd9af44367b0e0d9293d36724d4d8c92c36018f4d7e62016c0020d9af5435b8d50d98c49362b0e0d8694935f24b0d7634935b0d205ae3143663d10d7a62016b0020d96f5435a8150d9403c364bd50d6805436400a0d663543638150d8cc49362b0e0d8494935e24b0d743493590d205aa3143620124d86f4436130e0d8263616a0020d80f543588150d6005435fb124d7cc3835ea524d7892c35c8d24d5e3481698c50d76f4435d30e0d7292c2820d088e233635c00d8d6ec3935b30e0d6a93735a24ccd6692d35924b0d62633358189cd5e62035700dcd5a02b3560020d55250351bd10d3ec38318a508d386421690c50d5601c3554940d44f4434f30e0c6094234d99085a231435480a4d5001d34c0d00d4f2543530120d4a3342710124d480343172500d2e640351c940d44f4434eb0e05a03143508ca0d4032834fc940d3cf4434eb0e0c5693634b18d859e31434e4940d36f4434d30f8d32c3834c2528d2e92c34b188059c00834ac950d0e9483483124d1cc383452524d0c94833ea4b0bd462633c8d2459a31434ac940d28f44348a524d26941346a4b0cf86202f48c68a620491660020d24f5434298f0d232543421920d2125033d9880bd031a2a5813c596008341a520d1e0483474940d1af4a344a4f4d0493c33d24b0bce62633c0cf459431434600f4d160193454940d12c3834418d8592008343bd14d0cf44342a50cd0893f341a4b4d0492c340990cd0062b33f9880a9404329800fc8d802b21f009ccfc01f1b280245900082f30c90cfb25033e3d28cf693d33d24b0cee33d1638c50cf325033c30e0cee92c33b00d8cea01c3394940cdcf4433530e0cce6421630c50ce80293398074ce5250336bd10cd2c38333190858a314338bd50ce03343318d00cde0343311900cdd250336bd10cd0c381620c50cd83283358ca0cd5250334bd10cd0c3833098d8586314333c940cccf44332b128cc8c38331a4f8cc492c33098808d40291610020cb6f5432324f0c6265432e4940caef4a32730e0c9293d322a4f0c6c92c30a98c8c5433d1608c50cc0c5432fa550cbc65432218c0cba05432d3150cacc4832a30f0c8663032abd20c8493c32e4940cb2f4a326b0e0c9093d320a4f0c6a92c3181928c286323148cf458031432dc940cb4f4932cbd10ca8c3e32c30e0ca494d32624b0c68620297012457e00832bc940cacf4a32abd10ca8c4a329b0e0ca2941325a4b0c666203178d289c003d15f0020ca4c4832018c0c7e63c328b0f0c7c6303280120c7a63c32780a0c7893c3274940c9af443263128c96c3e323a4c4c7693031924b0c5c64a3140cc457a31432518d0c932503243d10c8ec383168d28c2633223400dc5780083233d14c8af44322310cc86c3f32130e4c82c38320250cc7e93f31f24dcc7a93331e24b4c7692c31d190cc726372ee18acc706203160cf8c243262a4010ca5a03f28080dc9be03323380ac87802731b807c6c800915d8020c6d25031abd10c68c4a319b0f8c6492c3159928c226263138cc4574314318c940c60f44317b0f8c5c92c31698c4c586303159880c4c03115c8020c55250314bd10c50c38313a4b0c4c64a2330cd8c2031c3128070c3f25030e3d10c30c3830aa508c1e31c15c0c50c4801d311a550c440543070040c423403068040c1831c3100070c3f25030dbd10c2ec3830a2508c1631c15b8c50c3c01d3050040c3a0483048040c3925030dbd10c2cc383040c7056c31430d0ca0c0e01030c8ca0c0c01030c4940c2ef4430b30e0c229363028c7056a31430ac940c28f4430998c4c246303089880c0801015a0020c20f45307bd10c1cc43306b0fcc18c39305b0e0c14943304a4dcc1092c30398fcc0c6333029880c0802a3018070bf92502fabd10be4c4a2f730f8bd494e2f2990874e3291590c50c040293008074c00c542ff8150be29482ff0d00be0c482fe8070bf92502fa3d10bdac3e2f2190874c3291588c50bf601d2f00cd0bd893c2fd0cd0bf32562fc0120bbe3402fb8cd09ba0492fb00d0bd6c3c2ef1900beb2502fa3d10bdec3e2f3a50874a3291580c50be60292f94940be2f4a2f83d10bdec382ee8cd874801d1578020bdd2502f6bd10bd8c4a2f5b0e0bcc6422ed8cd874601d1570020bd52502f4bd28bd093d2f3a4b0bcc6262ed0ca855a0082f2c940bc8f442f1b128bc4c3e2f0b0e0bc094e2efa4f8bbc92c2ee98f8bb86322ed9898bb4342295812c9b803f2ec80cc8c602b23100a47400111560020bab2502e93d10ba0c381559880bb0c542eba550bac3542eac940ba2f442e7b0e05546202ea0d20ba63342e94940ba2f442e730e05526202e84940b9ef442e730e05506202e1bd24b7af442da3124b2ec382c4a524aea92c294992454e6202e680d8b80f452de3d10b5ec432d530fcb42c392cb30e0b0893f2be24ccae892c280190c9b463f23018dc8746331fa989c6c66211531880b980432e580dcb9401f2e4a524b909482caa4b0b8e6492e31920ae66202e28d24b883481528c50b872502dfbd10b84c382e0a4d4b4c9312ca24b0b0663d2bf98c4ae46202648cc45483142e04940b7ef4a2d4b0f4b26c382c124f4ae292c26c98f45466202df00d8b7af452de3d10b6ec432d9b0fcb40c392c930e0b1093f2bda4ccae092c2a3190ca5063f22f98dc8726331fa189c6c46211511880b760432dd00dcb7201f2dc3124b6ec382d924f4b3e92c2db1924ade6202da8d245423142da4940b66f442d93134b50c3e2cf30e0b4c93e2d8a4b0af46312d818a8af06252b7188084c3251500c50b5f2502d73d28b4e9312cea4b0b5a63d2b69880b5833d2d58cf053e3142d54940b52f442d43128b4ec412ce30e0b4c94a2d2a4b0aee6252b618809b033d2d20ca8b463282110c9453c3142d100a8b432502d03d10b3ec4e2cf3128b3ac422ce30f8af29312b5a4b08b663521c18c453a6202cd8128b3403e2cc8098b3001a2cbbd14b2cf442cab10cb28c3f2c9b0e4b24c382c3a4fcb029332b524b0a8864329398fc9fa63726b98cc7e66271b098845386202c8810cb2003f2c780dcb1c0332c6809cb1801f2c5806cb140092c4c940b10f442c3b0e0b0093e2bf98f8b0c6362bc18c8b0a6201f50c645363142c24940b06f4a2c13d10b02c382c02528afe64a2bf18d8aee6322be98807ca31914d0c50af92502bdbd10af4c4a2bcb0e0af064a2bb98f8aec6201ec0c645323142babd14ae8f442b9b10cae4c3f2b8b0e4ae0c382b7a50cadc93f2b6a4dcad89332b5a4b4ad492c2a1190ca4c63f27d98dc9ac63322c98ac86e6271b018845306202b3bd10ad2c382b1a4f4ad09352b024b0ab463d2ac9880a8e3142b3bd50aaa6542b33124abec382aea524ab092c2aa1920a8c6202b33d10aae6202a28c50acaf542a98d50ac803c2b1bd50aa43542b10ca0aa26542b08150ac0c492afb0e0ab89492ab24b0aa06482a21880abc0492aebd10ab8c382ad98d8a863142ad3d50a9e3542a70d50ab2c492ac30e0aae9492ab24b0a9a6482a11880aaac392aa30e0aa69372a924ccaa292d2a824b0a9e6332a7189ca9a6202a63d50a9693d2a518f0a92c542a418c0a8ec492a330e0a8a9492a224b0a866492a11880a8125029dbd10a68c38294a4b09aa64a22c19087e46321c098986be6202668d28a4a3422148cf87da3321b90c509a86482660d20a820102a04940a74f44299b0e0a5092c22b99087e26321c018986bc6202920d0885033e1f60cc8a3831429f8074a7c01129ba5549a634a2908100a4003429e98d09a434829e00d08a864028f8d00a7725029d3d10a64c38293a4b09a263e1f818c86fe6261ae988099633e1f58cc8a3631429c8064a7000d29bbd54a6c02829a80a0a69250299bd10a64c3829324b09a063e22918d86fc6261ae188099433e28f0cd884e33228d0c50a632542982520a5e01c2973d50a5a93c2960070a566422950070a532502943d10a4ec3829324b099e63e22898d87de6261ad988099233e28e8cd884c3321f50c98a32314292c940a48f44291b0f8a44c38290a528a4094228fa4b0a3c62028e8c506b40081b94940a38f4428db0e0a3492c28c98808a033628c00f8a2f254289b124a20c382862524a1292c2801880a2f25028b3d10a2a941287a4b0a106202818d249fe31428a3d50a2725028398809fc3142890120a2200c2884940a1ef4a285a4f4a0c92c27e9880a1c03d2868034a19250285b0e0a1463627e0c50a132502843d28a0e93d28324b09f6620282bd50a08054281c950a04c4828098c0a0125027fbd289fc93d27ea4b09f863d27d98809aa6542668d509f401027bc9409e6f49276bd109ccc3826d24b086a63e1cf98a86b26202620d0884a33e1f40cc896431427c80749f001127bc9409d8f44272b0e09b292c26a192886863e1cf18a86b06202660d289863422120cf87ce3321b68c509ecf5425f80d897c0342793d209a635627a80d09e863425e81009e72502793d289dcf44278b0e09c892c271192c9e063626e989c9b06202690d289de3361ce8c786ae31425e010898a04124480d89620082773d2086663c25d8d009db2502763d109c6c3826ba4b09a264a1ce18a86ac6202658d287cc3322580c509d604127500749d200d27400a097404027380a09cd250272bd109c8c3d271b0e09ac92c26819288646321cd98a86aa6202650d289723362118cc895e3142713d2497004227080709c0f4826fa4f096e03426f00709baf4926e190873032825b01089b601c26d49409b2f4426c30f49aec3826b24b099e64a21898c86a86202648d2896a3362110cc87ca3262570c509ab25026a3d109a6c4b26930f49a2c3826824b099e62025a00d899c654266c940998f44265b0e099492c264988099003626380d098cf56262b120989250261bd10984c4b260b12892cc3d26030e097e94f25f253897a93e25e24f497692c25d189497262025c0d2c96e32925b0c6c96a31425a0128966032218009872e0121a980209652501b6bd10962c3d25830e095e92c257188072c31e256812894af5424e3d208b03542534940944f4a24dbd2090cc3823ea4f48f292c230188085e3322563150942c3c255a5509546542548d50950054250312093cc3c253a50093ef482534940948f4a242b0e08f893d23c24b08be62022b8d2885c332252c940948f4424f30f8946c38248a53492493524224b090064923b98808e034922f0c50945250250bd38940f4a24fbd1093cc4a24eb0e0916941244a4f4918935241a4b08fc63d23b18808da3412358cf48ba31422b012885a02624e3d14936f4424d310c932c3f24c30e492ec38248250c91c93f24b24dc912933243a4b490492c23f98fc92a63323d189c8ea6202390d0c8de33f24a0cdc9263332348cac8ca3272320c6c8c231522e0c508aa03e2160098924c54248b120920c3c247815091cf48246c958918c48245b0f0914048244bd20910328243bd2090d250242bd10908c4a241b0f8904c3c23da4c48e892c22d98808a834a24080c4900f5423fbd208fcf4823ec9408f8f4423db0e08b431422981288f4f4823cc9408f0f4423bb1288ecc3e23ab0f08e892c22c98808a434a2158c988e6c5423930f08e20542383d508def4823731208dac3c23619208d6f482350cd08d2c4823418f48ce63c23300f08caf482323d208c63362310cd08c2f4823049408bef4422f31288bac3e22e30f08b692c22d18c48b26202288d2885432622c49408aef4422b30f88aac3c22a24b08a663122918808a2314228002085235420d8ca089e010224c94088cf4422130e087492c21a992885e6421a9188084a34a1ed0cc884232920d0ca081a314227004489a954226195083201c225810083001c21a192084834820b8ca0894010224c94088af44220b0e087292c21719086a26202140d287b23322100ca482c3282060c5089001d223804482a01c20a007088d250222bd10880c3821c24b086663e1a8188082632822200a082401c22180a082201c2214940882f4422030e086e92c21918f88566361a7988084e34a2118cf883e3292080ca081631421f807087c94821e807087893c21d807087525021cbd10870c3821ba4b086263e21518d869c6202130d2884433e1ec0c9881431421b004886b25021a3d10866c3821924b08626202180cd881e01c217c94085cf44216b0f8858c3c2159880854314207004083a01c214c940850f44213a4b084c62020e007084b2502123d1084692c21118808432502103d1083e92c20f188083a04e20e0108836f4520d3d10832c4320c30fc82ec3920b30e082a94320a24dc82692c20918fc822633208188081e03220700a869a008206c940818f44205a4b0814620204812881003e1f919507da35420380408012501fdbd107ea92c1a618807d034a1f18d087b433e1eb8c5080c01d2028044808c5420199508040401f38d2080201020049407f4f441fa24b07e264a1a598807d834a1f10d087b233e1eb0c507fe0111ff00d07fa6341fe00d07bc3401fdc9407f4f441f9a4b07e064a1a518807d634a1f30cf87aa3141fc80347f001c1fb80707ba0341fb00707eb2501fa3d107e6c381f799286926201f50d287ca33e1ee0cd87b03321ea0c507e52501f8bd107e0c381f798807b60361f719507db2501f63d107d6c381f518807d20361f449407cef441f330e07ca6201f200d87c72501f13d107c2c4a1f030f87bec381ef24b07ba3291ee0c507b604a1a400207b52501ecbd107b06201ebc9407acf441eab0e07a86201e981287a403e1dfa55079b2501e3bd10784c381db252875c93e1d5a4c874e6321cf8d287a2c541e8255079e6541e7015077c6541d898f076a9481cf0d2079b2501e33d10782c381dea52875a93e1d524c874c6321e619507786541e599207940481da192073a0481e4809079000c1e3c94078cf441e030e077694a1d9a4f87529321d298c873833e1e280947880191e180347746561d20cc07463301e14940782f441e030e077294a1d924f87589321cd8cf877f2501df3d2477af441de3124776c381dd24fc77292c1d898f87706361db98807443261cd00f876d2501dabd10768c3d1d9b0e076492c1d899287606361d7988075d2501d6bd1075892c1d08c9873203e1d5c940754f441d4b0e07506361d3c94074cf441d2b0e074893e1d1a4c874464a1d098c87403361cc00f873f2501cf3d1073ac3d1ce30e073692c1cd19287326321cc0c9872e0361cb00207026541ca804071b2501c4bd10708c381a398806fa3421ca00a472601d1c90044722c541c8255071e0401c7004071b2501c43d10706c381c0192868c6201be0d087180111bc01007160341bb80d07140341bb0d007132501c43d10704c381bf992868a6201c380a06ea0421c300a070a0281c24940706f441c130e06fc64a1a218806e83361c0c940700f441bfb0e06fc92c1b980d86fb2501be3d106f6c4a1bd30f86f2c381bc25286ee9421bb24b06ea63f1ba18806e604a1a180206be6541b749406d6f441b430e06c692c1ac99286a463e1a618c868e6261a10d086e40111b8b1506e09541b799506b06481b749406d4f441b3b0e06c492c1af19286a263e1a598c868c6261a08d086da0111b618d06ae3481a818f067c3401b5c9406d4f441b330e06c292c1ae99286ac63e1a518c868a6261b480646d12501b3bd106ccc381b024b06b864a1aa98f869e6321a2189867a3361b2a5206c893c1b1c9406c4f441b0b0e06c092c1ad99286a863e1a718c869262619e0cd86bf2501af3d106bac381ae24b06b66201ad0cd86b32501ac3d106aec3d1ab30e06aa92c1aa18806a63361a949406a2f441a830e069e92c1a7188069a31c1a64940696f441a530e06926201a40cd868f2501a33d1068ac381a224b06863361a14940682f441a0312867ec3e19f24b067a62019e0c50662f49195bd10644c49183b0e05f094917224b05a464915398806760361973d14654f4418eb10c634c3f18830e460cc38179a4fc5d6933171a4b059a64316318fc58263715c18cc564627155988454c6201480d0c5103371400c7c67404319c80dc67001f19b804c66c94919aa52060a92c19a192466664817118806643481528c50663250196bd10660c38197a4d462c93118224b05e463d17718c45c26201520c5065d250196bd28632c3d181b0e05e293d17024b058a63d1519880658036195bd14654f44192310c642c3f187b0e4604c3817ba4fc5d493316fa4b05ae64316898fc58063715b98cc562627155188454462014b0d0c50e33713f8c7c65204319400dc64e01f193004c64ac4919230e064093d18724b064664916f18805423141914940642f441903134630c3e186b0e062c93e18fa4b05d263118f18a85ce62516e988054031418ec940638f4a18ba4c461892c18d98f45b862014f8c5063525018cbd10630c4a18bb104616c3818b252862a92c17318945b662018a0ca862632814f0c5051a04118900a8622028188494061ef44187313861ac4a1863108616c3e17424c45b492c15e98d456c63114e9880508335185012861203e184009860ef451833d1060ac4318230fc606c3918130e05ec93f17824cc5b292c16a990c5a063f16518dc588633158189c55262114e18805283431460cdc4fc31f180810c60003f17f80dc5fc03317e809c5f801f17d806c5f401317c80245f125017bbd105ecc38177a4f85dc63e17a98d85ce63217a1880536314179c9405e4f4a178bd105e0c38177a5285dc64a17698d85cc632176188055e32514d0c505d72501753d105d2c4a17430e05ce64a17318f85ca6201570c945323141723d145c6f44171310c5c2c3f17030e45bec3816f250c5ba93f16e24dc5b693316d24b45b292c169990c59e63f16398dc58663315d18ac56a62715418845306201490d0c5143371410cac4fa31f16c31245aec3816b25245aa92c16a19245a662016949405a2f4416830e059e92c15c98d859c33613c007459b2501663d2859693d16524b059263d16418f058e6201568c6858d250162bd10588c38161a4b0584336160c940580f4415fb12857cc3e15ea4b057863115d98c057462015c8d2856832615c494056ef4415b30e056a92c15a18d85660101594940562f4415830e055e93e15724c855a6421560cd85572501553d10552c3815424b054ef451533d1054ac4315230fc546c3915130e054294315024fc53e93714f24cc53a92d14e24b053663f14d18cc53262714c18805223431448cdc50232b14bb12452cc3814aa52452892c14999245246201488c50521250147bd2851c93d146a4c451892c14598f45146201448c50511250143bd1050cc4a142b0f850892c14198c45046201408c5050125013fbd104fcc3813ea4b04f864a13d98f84f463213c98984f034a135bd244c0f4512e3d104a2c49123b10c47ec3f117b0e4434c3810525243f693f0f4a4cc3b092c0df19243606430d118fc3286370bf18cc2e06270b018842a06200960d2422434307f8cfc1c43370620ccc14c3270440c7c0e431b0300c5408231413b80d84bef4512dbd1048cc4311f30fc45cc3910cb0e03f493f0f424cc3ae92c0d7990c34263f0c998dc2fa6330b7989c2be6210a7988022234307f0cfc1c23370618ccc14a3270438c7c0e231b02f8c5408031413b010c4ea03713a007c4e601313925244e2948116a4b443092c13819244de6480f3989c3ac6201370d2032432b0be0c9c2dc31b0af0c5429c31413681244d804807000ac184027052006c10c013038003c0bc00901f80204d725012f3d104d4c39134b0e04a094b11ea4fc4d0937133a4d44cc93311ba4c445892d10ba4b041264b0fc98fc3f063d13298cc3de6310f3189c3aa6200de8d2c34033f1320cdc4c63330c88cac2f63270b68c6c2ba3150a68c5025604b07e80fc4c403713080cc1ce03106f80ac182027051806c10a013037803c0ba00901f00204c125112fc9404bcf4a12ab13c49ec4b11e30f4456c3910b30e041094b0fba4f43ca9330ea24b039664f0de192c33e63d0c818dc2f46330b6189c2b86210a6188027e34f0950d2c1f833d06f0cdc1803330510c9c10831f0370c6c0b831501e8c504ba03612e3d144b6f4412a310c49cc3f11530e442ac38103a4fc3c89330e9a4b03946430dd98fc31e6370bc98cc2d66270ad988429662009f0d0c25233f06e8cdc17e3330508c9c10631f0368c6c0b631501e0c504b404312c80dc4b001f12b804c4acc4912ab0e44a8c38126a4f448893711da4cc45292d11424b04a66490fb18cc3c66270e9188035a3370cf0ccc31832b0bc0c9c2d431b0ad0c54294314129012421e03707d80cc1b202b05f009c14001b041004c0d800f02d0024076008128c9404a0f4b127bd1449cf44126b134486c4311d30f844ec38126250c46e93e125a4b040c64b0fa98fc3c463112518a83bc6250e8988037434b0d60d0c33a33f0c58cdc49232b0b48c6c2b23150a48c5025004b087010c1f403f06c00dc49002b056809413e01b040804c0d600f02c8024074008123c94448d250122bd2848894f121a52c47293111324b444a92c102992c48463d0f0989c3a06200e40d3c37234b0c50cac2ee3270b40c6c2b03150a40c5027804f093812c48203d12000f01ae02b05e809c13c01b040004c0d400f02c002407200811fc94447d25011ebd2c478f4411db13c474c4a11cb104448c3811c253c46e94a11b24b040864b0fa18fc3b86250e7988038e34f0dc0d2c33833f0c48cdc46a32b11a0ca84663280b38c6c2ae3150a38c5027604f093012c1f203f07c00f41ac03711900ac46202a11800a015602504e806c0fe013034803c0ae00901c002045f251117494045af4f1163d2c456f451153d10452c4f114313844ec4a113310c44ac4211230f840694b0f9a4fc3c09310e724b038c64f0db992c3546430cd98fc3106370c398d42ec6310b3189c2ac6210a3188027434f0928d2c21834307b8cfc1aa33706a0cd417833104e0c9c0fc31f0340c6c0ac31501b8c5044604b111012844203f11000f843e02710f009843a01b10e003c43600e10d3d14432f4410c310c42ec3f10b30e442ac3810124fc3e49330e6a4b038a6430db18fc3526370cd18cc2ca6270aa988428a62009c8d0c24833f0858cdc1ec33304d8c9c0fa31f0338c6c0aa31501b0c5042804310980fc42403710880cc420027107807c41c01b106804c41800f1058024415250104bd2c410f45103bd1040cc4b102b10c408c3f101b0e4404c380f8a4f84026430f798f84006370ff98d83bc6320ff188036a34b0d40d0c33233f0c30cdc2ea3330fe8c7c2a83150a20c5024604b085010c1ea03f06980dc1760330fe007c12001903e004c0cc00f02a002406a0080fdc9443f52500fcbd2c3f0f4a0fbbd103ecc4f0fab12c3e8c3f0f9b0e43e4c380f8a5283e064f0f799283dc6370f698d83b86320f6188038634f0da0d2c33033f0c28cdc2e83330b20c943d631f0a98c5428631409b813c24404b07a00fc1a403705d00cc3d401f04700640f6013032803c0a600901a00203d32510f449403cef4f0f33d2c3caf450f23d103c6c4f0f131283c2c430f030e03be64f0ef19283ba6430ee18f83b66200e10d3c36634b0d28d0c32e33f0c10cdc2c63250ed0c7c2a43150a10c5026c04f090812c21004307980fc1a00370ec807c11601903d004c0c800f02900240660080ec3d143aef440eb310c3aac3f0ea30e43a6c380e9250c3a293f0e824dc39e9330e724b439a92c0e0990c36463f0d218dc32c6330c098ac2e66270a8988428262009a8d0c24033f0838cdc1e43330678cac17232703c8c7c0c631b0288c540643140e63124396c390e530e03929490e424dc38e9330e324b438a92c0e219243866330e1189c3826200e0012437e04808300dc1e203306700ac17002704d006c0a0009018802037d2500debd2c378f450ddbd10374c4b0dcb10c370c3f0dbb0e436cc380daa52c36893f0d9a4cc36492c0c018d836233608f812c20a04307800fc19a03705b80cc13202702780240600080d8494435f2500d73d2835a94f0d6252c35693d0d524b435292c0d4192c34e63d0d318f034a6270d218802c431a099813c23c04b0d180f419802b05b009c13001b027002405e0080d149443432500d03d2c33ef440cf313c33ac4b0ce30fc336c390cd30e033294b0cc24fc32e9330cb24b032a336099013c23a04b07780fc19603705a80cc12e027026802405c0080ca49443272500c93d3c322f4b0c83d1431ef440c7312831ac3e0c6253c31694b0c5250c31293f0c424b430e92c0c3192c30a63f0c218c43066300c1189c3026200c00d282e4326098813c23804b082010c1dc03f0bf80c419402b05a009c12c01b026002405a0080bf49442fb2500be3d3c2f6f4b0bd3d142f2f440bc313c2eec430bb30e02ea94b0ba24fc2e692c0b918d826004f08d812c20604307680fc19203704a809c2e201002580240580080b849442df2500b73d3c2daf4b0b63d142d6f440b5313c2d2c4b0b4310c2cec3f0b330e42cac380b224f82c69320b119082c2336097813c23404b081010c1d803f06400dc16603303a007409400901580202c12510afc9402bcf4f0aebd2c2b8f450adbd102b4c4f0acb12c2b0c430abb0fc2acc390aab0e02a894b0a9a4fc2a49330a8a4b025c34f08c8d2c2023430758cfc18e3370590ccc1283270248c540543140a83d1429ef440a7310c29ac3f0a630e4296c380a5250c29293f0a424dc28e9330a324b428a92c0a218fc2866330a1189c2826200968d0c23033f0800cdc1d43330630cac1623270498c6c0903150148c50280c4909fb0e427cc3809ea52427893709da4cc27492d09ca4b027064909b98cc26c62709a98802683480998cdc2643330988cac2603270978c6c25c3150968c50259250095bd2c254f45094bd10250c4b093b10c24cc3f092b0e4248c38091a52c24493f090a4cc24092c08f992c23c64308e98fc23863708d98cc23462708c98842306200748cf818a3360490c980c431a0238c5022e04307380f822c03708a80d815a032048009822801f0898020225251088c940220f4a087a53c21c94b086a4f421892d085a4b021464b08498f4210627083988020c34f0828d2c20832b0818c9c20431b0808c5420031407fc9441fd25007ebd2c1f8f4407db13c1f4c4b07cb0fc1f0c3d07bb0e41ecc3807aa52c1e893f079a4cc1e492c078993c1e064b07798fc1dc63707698cc1d862707598841d46200748d281603320398c7808c314074013c1ce04a07300dc1ca03605580c811c026072007c1c600807149441c32500703d3c1bef4b06f3d141baf4406e31281b6c3e06d30f01b294f06c252c1ae94306b24fc1aa92d06a24b01a664b06918fc1a2631068189c19e6200670d3c19a34b0660d0c19633f0650cac1923270640c6c18e3150630c5018a04a0578098189251061c940184f4f060bd2c180f4505fbd1017cc4f05eb10c178c3805da52c17493f05ca4b017064f05b992c16c64305a98fc168637059989c164621058988016033e0578cd808a314057013c15a04a056010c15603e045809815401f054807415001c053802014d251052c940148f4f051bd2c144f45050bd10140c4f04fb12c13cc4304eb0fc138c3904db0e013464f04c992c13064304b98fc12c63704a98cc128621049988012434a0220c5012204f048012811e04304700f811a03704600d8116032045007c112008044494410f2500433d3c10af4b0423d14106f44041313c102c4b040310c0fec3f03f30e40fac3803e252c0f693f03d24cc0f292c03c19280ee63e03b18c80ea62603a0c980e603e03949440e32500383d3c0def4b0373d140daf44036313c0d6c4b035310c0d2c3f03430e40cec38033252c0ca93f03224cc0c692c0310d2808631403080d80c125102fc9400bcf4f02ebd2c0b8f4502dbd100b4c4f02cb12c0b0c4302bb0fc0acc3902ab0e00a894b029a4fc0a4933028a4b00a064f027992c09c64302698fc09863702598cc09462702498840906200238d2808c33e0228cc80883260218c68084036020bd14080f4401fb10c07cc3f01eb0e4078c3801da50c07493f01ca4dc07093301ba4b406c92c01a98fc068633019989c0646200188d0c06033f0178cdc05c3330168cac0583270158c6c0543150148c5005004301380dc04c02b012804c048f45011bd10044c43010b0fc040c3900fb0e003c94300ea4fc03893700da4cc03492d00ca4b003063f00b98cc02c62700a98800283430098cfc0243370088ccc02032b0078c9c01c31b0068c54018314005810c01403f00480dc01003300380ac00c027002806c008013001803c004009000802000003f 19 6 13 12 1 8
def c1Data : Forest := fun i => decodeNode 12 25 0x61c48524b2428629214c38893496449a4c2248c4109e63084919842318d20e406906cc3c82b61c40480f2019890ff43487f87a23fb3d11fa8010fd4f447e57a23ed8cc1f4de88fa4c387d24963e918c5f48c40fa40267d231a3e7bd11f38660f963187c37a23db8c51edde88f68c387b47a23d9b0e1ecd878f4663c7a14963cf8c51e70c60f2062479061c3c630e1e28628f14f447834963c18041dfc050e3492c70e18a385bd11bd9870decf446f218a3790cf1bb8030dd8f446ea61c3750c71ba5e88dd0c386e819a37218f1b8d268dc46346e24a436e1921b70090db8f446d94a436c1921b61290d92c3c6b901435ab0e1acd870d6092c6b061e35730e1ab5258d5a6206ad314342bd11a0d290d040486827a234024b1a00050cc8c3c6514a43228121915e88c8462864001e31f80a18f9e88c78c3863c62431d81218ede88c72c3863949631c8cd18c1e88c5ac3862d49631698818b4038c4e0106237a2309b0e184cc40c2664860f1a4307bd11831e88c12c386097a230330e1819258c0cf4460561c3028c95814648c0a31460519a2f680a1781278bb692c5c93102e38c51714048b64f445ac18a2d60cf16a0030b4cf445a461c2d2007168cc78b3c63459d4a42cb1921658090b2cf445933242c924f1641290ae86485747a22b880a15bcc78adc62856d7a22b5b0e15ad290ac603c5541942a9b0e1545870a9c92c54e7aa29601013ccc809c6c484dd19a269bd1132187099092c4c83102640c5132065097cf544b961e25c18c12e066896e6484a21a4251252126cc9093634849b02424da4d1268668934f44498006a4c3d2925cc7892a33449461e24830f122d278912f4448361c241bd111d98708ecc3c47561e23930f11b5e908d2c3c46861e233b1211912788c66324637a222eb0e11758788b8c3c45a01a22bbd111598708ac03645661e22ab0f114d8788a4c3c45100e22680d10b9e8885ac3842d01b216b0f10b187885601042932420d0d21069e8882e0114177a220a30e1051e88822c38411496208bd1104187082092c41031020800a9041e8881ec3840f499207a4c103c62881e34a3a11981d09928e64660730f4434e61c1a724b0d38c4069c93033949619b1880cd0048640f4431461c18a0070c4de88624c3831231a1860cd0c3129060c6483060241833d10c0cc9060493c30031217da520b8cc905c6f442e001416f18a0b706505b8f442da61c16d3d10b252585926202c97a215e30e0af12585786202bc31815d18c0ad5e88568c382b449615a1880ad129054c6482a67a21518ca0a7de8853ac3829d7a214cb0e0a65258532c3e27862493ba5249dc6924eef4a27649e93b0cf49d92944ea93e27549913aa4c09d464a4ea64a27431f13a18c89d12584e432b27201593918d89c4c564e062027018f938007c9c006c4dc02b26d00993680209b406c4d52502687a2134310099c6504ce0282673201320d009880684c401c26200813080449824a04bec4125f92812f31289780844ba01225d02192e00ac97003e4b801325c62492da52496c6924b725025a7a512d24f496867a4b52502594a512ca4f89652644b232525992812c1928960c7c4b063225861c12bbd50959e884a8f4425301b12931009440804a0034250928127810493c06a49ef4424e024126bd1093007c49802424c928125bd1092cc8449662824a314124c940919e8848cf542457a4122b1509164a04872502427a2920bd1090528648293f241021920804c90401048204024001a12001048fc06a47ec4023e92811e80d88f64a0476f4423b92811d00f48e80784752502387a211c49408dc09446e00c23731e11b49408d5e8846ac3823532711a8cc88d5e8a468f4423461f91a30e08d0c864683282339281193d108c987a464c3823232711900748c8038464f452317a2118b0fc8c587046264323102091780448bd2a845c65422e1aa11701508b988045b25022b02091580448ad892452c382294a49148d248a64a0450f442281a4113c940899e9444c93d22619e9130cf089a4a044af4422531a1128cd08964a0446f4422361f111b0e088e4a0442f44221625110b0e088409444325021f7a210fb12887e4a0438f4421c02190d00ac86803e43401321a4a490ca520864c904323492191a410c812486409043325021861c10c494085de9442ef452167a210b010c85805642c01f21600990b312485587042a94921532410a8d2485469042b2502147a210a00208524a0426f4a21349e909a4f084c67a4272502127a21090d28848094424008212928108bd108446944232502107a2108252884127c420932210192908494083de8841f25020e7a21071928838c7c41c63220e928106bd108364a0418f4420c02510600f8830050413250208014904495081809040c63420519a10280d08164a0406f44203012901c940801e88400c3e20061c1002528801258400f441ff61c0ff80f87fc0503f804d1fb0148fdc9407e5e883f32501f87aa0fb98d07d86683ea0341f59280f9bd287cde883e60311f30128f9c9407c9e943e4f441f261c0f924d87c9e903e2c541f11aa0f881507c64a03e0f441f061c0f818d87c24a03dcf441ee6250f730e07b927c3dc92c1ee9280f6bd287b58703da04a1ed0200f500a07a80823d20291e91aa0f401507a0c803ce0281e69280f280a47964a03c6f441e30240f14940785e883c204a1e19280efbd1077e4a03baf441dd9280ee3d107700943b803e1dc01b0ec810c76006e3b002b1d800f8ec252475d2903ae6481d71a48eb8d2075e4a03acc381d649a8eb4940755e943aa0361d57a28ea3d107500863a80371d40158ea007c7518923a6c381d31a48e9c940749e883a4c4d1d24960e900a87480503a52501d17a50e88cf47446783a32501d07a20e831287418823a094a1d04960e818a8740c503a032a1d01940e8494073de8839ec4e1cf6250e7b10873d87c39e04a1cf01f0e7806873de8a39cf441ce6218e730fc73987239cc381ce0218e700fc73806e39c0331ce0158e7009c73803e39c01b1ce61c0e6a4d4735ea8398f441ca7aa0e480f0725ea83900281c802a0e3b12471987038c0491c67a20e2b0e0714c6c38af541c46248e130e070929238492c1c27a20e0b0e07052583820361c161c8e030e070126e3809331c04968e024b0700c663806271c03100e000dc7000563800081c000e0dec9406f005237801d1bc92a0dd01206e86683720341b99280dbbd106dc65036a3281b49280d9bd106cd8703672501b27a20d930f86c987036494a1b24960d918806ca4a035ef441af4a08d7bd506ba4a835b2501ac0240d5c9406a9e9435403d1aa00c8d549406a18703506361a87a28d3bd1069d28634e93f1a74968d3a4b069cc8634e62b1a73100d3807c69e4a034af4a1a549e8d2a4b06964a0348c381a44960d200d86900383460291a200e8d14940681ea833e33419e01a0cec94066de8833632819a1940cc494065de8832ec381979280cb3d1065989432cc3819649f0cb24b0658c4032cc541934aa0c9995064c0a83272501909280c7bd2463de8831ec3818f9280c73d28639e8831cc4a18e61c0c7312063587831604818b0140c54940621e88310c4a18861f0c418d061e4a030af4418561c0c2bd14611e88308c4318461f8c230e461187030894318449f8c224dc61126630892d1844960c2190c610c6e30862018400f8c24940609e88304c4a18261f0c124b060a4a0302f4418161f0c0a4b0604c623026301813100c0c940601e88300c381804960c019286000382fe01d17e4aa0be81505f46802f801c17b9280bd00745e80902f12501777a20bb8ca05d86502eb2501747a20ba30e05d24a02e6f441733188b998c05ccc402e6f451727a20b9310c5c987e2e4c3917261c0b9250c5c926e2e492c17231f8b918cc5c8c402e402a17200e0b880a45c003a2e0c5416f02a0b78d005b80382db25016c00e8b60cd05aa4ac2d204816919a0b400d05a24a02ccf441660148b34940595e942caf4416561c0b2c940591e882c8c4a16461c0b2494058de942c693d1634960b1989858e4a02c4f441626250b130f85898702c494e16249f0b124b0588c7c2c46321623130b10d085880662c4c5415f4aa0af8d5057e4a02b834815919a0ac4940559e882ad2501527a20a930e054806c2a204315001b8a8007c54129229e94814f3248a7992053c69229e34814f9280a730e053926a29d25014d7a50a680d8535e8a298f4414c0218a600dc53003e298c4914b61c0a5992452c69229725014a7a20a5313452925829462a14a9280a4bd28524c7a29233d14919e0a4c940521e88290c4a1486208a4252852125829032a1481940a400a85224a028ef441476270a3b12851d88428ec3e1470250a380f851c04c28e01a1477a28a33d1051988628cc3f14661c8a330e051808628c03f14601b8a300cc51804e28c01f14600d8a3002451a4a028af4414561c0a298d8514c4028b2501447a50a23d1051187028894a1443250a218d8510c402892501437a20a1b12850d87028664a14331f0a1988050de8a284f441426218a130fc509872284c381424a18a124fc50926e2849331424968a124b05098702829351417aa0a03d104f9ea827a03c13d7aa09e0ca04f00a8276c4913a61c09d01244e9e88272c3813931b09cbd504e189226cc381364a489b24b04d987226ac3813549b89aa4cc4d525a26a92c13531989a989c4d4c4026af5413449e89a18f04d18a826463013262489730e04b929225c92c12e32489718804b802025725012a00e89500444a8c6824e034127928092bd1049403224a00d1257aa89200a048c0502452501217a2090b0e04864a823e94811f00e08f3d5047527823a01c11c32108d807046e4a0232f4411961c08ca4b04664a022cf4411661f08b30e045929422c94211649608b188045862822cf4411461c08a24b0450c4022803e114928088bd10445282222f54110928087012043401821b25010c7a508600f443001a21925010a61c08518d842a4a0210f4a10849e88424b0421ea820e05410792a0833120414c6020b2501017a5080a4f440525820263d101310080804040003a1fe0110ff92807ebd503f00681f66340fa92807cbd283e58701f26360f919b07cbd203e24a01eef440f702087b80743dc01a1ee0280f601407a49403cde881e6c3d0f361c079bd243c40381e2f480ef49e07780703b9e921da6420ed00e076c9403ade881d6c3d0eb61c075a4b03ae4a01d4f440ea62587530f43a98701d492c0ea31007519503a64a01d0f440e861c07424b03a0c401d00360e801a0743d5839d8901cf2500e67a2073312c3998941ccc380e64a7873253839927c1cc93d0e64960731894398c401cc34b0e61948730c6c3986281cc04a0e6019073494039187a1c8c380e449607218803900941c8c540e14aa07099503846a81c20540e14a0070494037a4a01baf440dd61c06ec940371e9c1b8f4a0dc7a206e31283718701b8f450db7a206db10c36d87e1b6c390db61c06da4dc36cc661b63370db19986db1503698901b4c3c0da02a06d3d203664ac1b0c480d861e06c0120361e901ae3280d77a406b4940355e881aac4a0d561f06ab0f03540621aaf540d47a406a3d2034e4a01a4f440d261c0693d203464a01a0f440d062506830f83418781a092c0d062a067b0f033c0a819ef540ce7a4067312033587819a6480cd7a40660cd033189019663d0cb31e06580f032de90194f480c919b0648cd0325e901912500c77a2063b12831d87c18ec3c0c749606398c431cc4018f2500c67a206330f831987818c92c0c6318863188031862818c0080c600806280443112a81866540c302006100403064a018001d0c000886049402f5e8817a0280bc01405dc9402e9e88174c380ba00e05c25202dc03816c93c0b500e05a49402c9e88164c380b249605900482ca4a0162f440b161c058a4b02c4c401623360b19280583d102c187c160c3c0b03100580c502c24a015cf440ae49605718802ba4a0158f440ac49605618802b24a0154f440aa49605518802a809c1540420aa7a2854bd102a5886152c3f0a961c854b0e02a52861529370a949605498fc2a4c661526200a901905480a82a64a0150f440a849605418802a009415003e0a8008053807429802214cc540a532a05281002900201472500a200885100d0280c6813c03409e92804e3d1027001a13801c09a00e04c007025a4a0128f4409461c04a494024de88126c38093310049995024a4a0122f4409161c048988024406c12325008f7a2047b0e023cc4011e03608f928046bd1023589411ac3e08d61c046a4b023465211a31408d025046c940231e8811862008c9280453d1022987011462008a02504500f82298a810e95408732a043815021e4a010865408332404081202040480fe00c07f92803f3d101f804a0fc01907e00683f49401e9e880f4c3807a92803cbd241e5e880f2c4907961c03ca4fc1e52580f263607931003cc9401e1e880f0c3d07861c03c24b01e0c940f063607831003c49401dde880ee92c07792803b3d101d98700ec63607692803abd101d58700ea93e07549903a99281d4c640ea33607592803a3d101d187a0e8c3807449603a19281d0c640e832607401b03a00201d00200e602907200e83900441c98a80e295407102003800401be4a00dc01106e01a03600d01aa4a00d0f4406801403380a01980500cb2500647a203230e01924a00c6f4406361c031a4b018e4a00c4f4406262503130f81898700c494a0624a103124b0188c7e0c462006202503100441818a80be95405f32a02fc9401700220b863405892802b3d101580320ad2500527a202930e014929009e93c04d928024bd1012587009292c0499280243d1012187009092c0483100240cd81224a008ef4404761e823b0e011d25808e62004719b023c940119e8808cc38046496023188011863808d2500457a2022b0e0114c4008a3360459280223d1011187008892c04419b022494010de88086c4a04361f021a4b010cc4008631404301b021010c10406e08201f041009820a5241012900806490403240200d201024a007ec3803f49a81fc9400f9e9407c03603e7a281ebd100f408607a03703d00f81e804c0f5892078c3803c32481e49400ede88076c4d03b49601d98a80ee4a0074f4a03a31e81d49400e5e88072c4a03962081ca5280e525807232a03919401c80a80e40500732500387a201c31380e1894070c4203861f01c01280e007c0700260387a281bbd100dd88606ec3f03761c81bb0e00dc08606e03f03701b81b80cc0dc04e06e01f03700d81b804c0dc01206f2500367a201b30e00d8c6c06c62003692801abd280d5e8806ac380354a501a99280d4c6c06a62003592801a3d100d1894068c3803432501a18f80d0c40068f450337a2019b10c0cd87e066c3903361c019a50c0cd27e066937033499819a4b40cd258066c4903261c01925240c925806464903231001949400c5e88062c380314960188cd80c64a0060f4a03049e81824b00c0c7a06063c03031001849400bde8805ec3802f4960178cd80be4a005cf4402e62501730f80b925805c63102e31801718800b869405d25002d7a2016b0e00b525805a63602d008016c9400b1e88058c3802c49f01624c80b0c8405833602c928015bd100ad87005692c02b7a28153d100a9886054c3f02a61c81530e00a928605493f02a49b81524cc0a925a05492c02a31f81518cc0a8c4e05462002a624814b0e00a529205292c02932481498800a46280532500287a501424f40a126205092c02831e81418800a06280512500277a2013b12809d87c04e92c027318813988009c62804f2500267a201330e009925804c64a02631f01318c8098c4c04c34a02601b012810c09006e04801f024009812252408d2900466490233240118d2008c09204604802392801130e408987004493702249a81124cc088c6604433702219981100dc088066045251021928010bd2808406c042f450207a2010010c08006e04001f020009810312407d87203ec3801f32480f812407e4a003cf4b01e7a280f3d1007989a03c94301e49600f18a807865603c02b01e92880ec940075e9403a94f01d4a580e98f407407a03a03c01d92880e4940071e96038f4401c62780e312807188203894f01c4a500e24b007065603832a01c19400e00ac07005403802801c92880dc94006de9e036f4b01b7a280dbd1006d89e036c4e01b62500db10c06d884036c3e01b02580d812806c07e03603e01b01380d809806c03603600f01b00700dbd14069e88034c4301a61f80d30e406987003404301a01f80d00dc06806603402701a00f80d006c06802603400f01a00480d4940065e96032f450197a200cb12c065886032c3f01961c80cb0e0064c8603263701931b00c988006463e03201f01992880c4940061e96030f4a0187a200c313c061896030c3f01861c80c30e006129403064f01832500c18dc060c6c03062001818f80c007c0624a202f2500177a780bbd2c05de8a02ef4401762780bb12805d88602ec3801732780b992805cc8602e63e01731000b8c7c05c03e02ef450167a200b310c05987e02cc3901661c00b250c05927e02c93701649980b24b405925802cc4901561c80ab0e005529202a93701549980aa4b405525802a64901531980a989c054c4002a04901502400ac940051e96028f450147a200a312c051886028c3f01461c80a30e005129602893f01449980a24b005066c029251013928009bd2804d29e02694b01349e809a4b404d25802664b01331e80998f004cc4e02662001301e809c94404a4a0024f4b0127a2009313c049896024c3f01261c80930e004929602493f01249980924b004866c025251011928008bd3c045e96022f450117a2008b12804587c02294f0114a5808a50c04527e02292d011496008992c044c7e022631011318008989c044c4002234a011018808c9440424a0020f4f0107a58083d14041e88020c4f01062180830e004129602093f01049600818d804002002125100f928007bd3c03de9601ef4500f7a2007b13c03d89601ec4300f61f807b0e403d87001e93e00f499007990803c66c01f25100e9280073d3c039e9601cf4500e7a2007313c03989601cc4300e61f80730e403987001c94b00e49f80724cc03925801cf4500d7a2006b10c03587e01ac3900d61c006a50c03527e01a93700d499806a4b403525801a63f00d319806989c034c4001ac4900c61c80630e003129201893700c49980624b403125801864900c319806189c030c4001834800c19b8060ccc03065601832700c18d8060c5403062801925000b7a5805bd1402de88016c4b00b621805b0fc02d872016c3800b4a5805a4fc02d26601692c00b325805990c02cc7e01663700b319805989c02cc4201662000b02180580dc02c06c01601f00b004005c94402a4a0014f4a00a4a7805252c02927a01492d00a496005192c028c7a01462700a3100050d3c02869601432b00a1938050c6c02862a01431400a928804c940025e96012f44009627804b12c02587e012c3d00961c804b0e002529601293f009499804a4b0024c9e01264b00931f80498dc024c66012627009310804988002469401204f00902500480dc02406c01201f009004004c9440224a0010f4f0087a58043d14021e88010c4a00861f00430f002129e01094b0084a180424fc02125a01092c00832580418fc020c620106270083100040d3c02069601034300819f8040cac02064e01031b00818a8040c50020094011251007928003bd3c01de9600ef450077a2003b13c01d88600ec380074a5803a4fc01d25800e64f007325803990c01cc7e00e637007313803988401cc4000e33e00719b003813c01c09400e04300701f003807c01c03a00e01c007004003c94401a4a000cf4f0067a58033d14019e8800cc4f006625803310c01987e00cc3900661c003193c018c9600c64300631f80318dc018c6600c6210063100030d2801809e00c04a00602180300f801806e00c036006019003007c01801000d251005928002bd3c015e9600af450057a2002b13c01589600ac4300561f802b0e401587000a94b00549f802a4cc01525800a64a00531f00298c8014c4c00a32600501f002c9440124a0008f4f0047a58023d14011e88008c4f004625802310c01187e008c3900461c002252c01127e0089330044960020d2801006c009251003928001bd3c00de96006f450037a2001b13c00d896006c4300361f801b0e400d87000694b00349f801a4cc00d25800664f003325801990c00cc7e006637003319801989c00cc420066200031a50018cf800c66400632600318d00180d800de8a004f4400262180130fc009872004c380024a180124fc00926e00493300249680124b0008c7e004633002313801188000868600433f00219b8010ccc00865600432700218d8010c5400862800404300201b80100ac008026004f450017a2000b10c00587e002c3900161c000a50c00527e002937001499800a4b400525800263f001319800989c004c4000234300119f8008cdc00466600232b0011938008c6c00462a00231400102180080fc00406e002033001015800809c004036002013001007800802400401000203f000 i
def c1Tags := dagTraceTags c1Mask 71 (dagTagBases c1Stock 0x378be9febaffd71c705cfcbec79bca55c71fb7e3d2f53e21f7ae91d3bafecba99547fefd52f2a0ab27aec545b8d2b07ad209a277a57 0x3308fdaa1a7b9618600e7c98c183c914c30ff01448743201b6aa81d39abecb298106faecd0faa07f24ae8441a990b47ad6a3a236a16 71) 10 c1Data
def c1States := dagTrace c1Mask c1Stock 10 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNode c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 2440 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 10 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 2440 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_0 : treeBlock 0 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_32 : treeBlock 32 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_64 : treeBlock 64 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_96 : treeBlock 96 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_128 : treeBlock 128 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_160 : treeBlock 160 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_192 : treeBlock 192 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_224 : treeBlock 224 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_256 : treeBlock 256 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_288 : treeBlock 288 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_320 : treeBlock 320 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_352 : treeBlock 352 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_384 : treeBlock 384 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_416 : treeBlock 416 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_448 : treeBlock 448 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_480 : treeBlock 480 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_512 : treeBlock 512 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_544 : treeBlock 544 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_576 : treeBlock 576 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_608 : treeBlock 608 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_640 : treeBlock 640 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_672 : treeBlock 672 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_704 : treeBlock 704 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_736 : treeBlock 736 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_768 : treeBlock 768 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_800 : treeBlock 800 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_832 : treeBlock 832 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_864 : treeBlock 864 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_896 : treeBlock 896 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_928 : treeBlock 928 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_960 : treeBlock 960 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_992 : treeBlock 992 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1024 : treeBlock 1024 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1056 : treeBlock 1056 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1088 : treeBlock 1088 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1120 : treeBlock 1120 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1152 : treeBlock 1152 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1184 : treeBlock 1184 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1216 : treeBlock 1216 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1248 : treeBlock 1248 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1280 : treeBlock 1280 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1312 : treeBlock 1312 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1344 : treeBlock 1344 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1376 : treeBlock 1376 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1408 : treeBlock 1408 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1440 : treeBlock 1440 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1472 : treeBlock 1472 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1504 : treeBlock 1504 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1536 : treeBlock 1536 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1568 : treeBlock 1568 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1600 : treeBlock 1600 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1632 : treeBlock 1632 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1664 : treeBlock 1664 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1696 : treeBlock 1696 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1728 : treeBlock 1728 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1760 : treeBlock 1760 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1792 : treeBlock 1792 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1824 : treeBlock 1824 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1856 : treeBlock 1856 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1888 : treeBlock 1888 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1920 : treeBlock 1920 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1952 : treeBlock 1952 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_1984 : treeBlock 1984 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2016 : treeBlock 2016 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2048 : treeBlock 2048 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2080 : treeBlock 2080 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2112 : treeBlock 2112 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2144 : treeBlock 2144 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2176 : treeBlock 2176 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2208 : treeBlock 2208 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2240 : treeBlock 2240 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2272 : treeBlock 2272 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2304 : treeBlock 2304 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2336 : treeBlock 2336 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2368 : treeBlock 2368 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2400 : treeBlock 2400 32 c1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Blk_2432 : treeBlock 2432 8 c1Check = true := by decide +kernel
theorem c1Mrg_0_0 : treeBlock 0 64 c1Check = true := @treeBlock_merge 0 32 32 c1Check c1Blk_0 c1Blk_32
theorem c1Mrg_0_64 : treeBlock 64 64 c1Check = true := @treeBlock_merge 64 32 32 c1Check c1Blk_64 c1Blk_96
theorem c1Mrg_0_128 : treeBlock 128 64 c1Check = true := @treeBlock_merge 128 32 32 c1Check c1Blk_128 c1Blk_160
theorem c1Mrg_0_192 : treeBlock 192 64 c1Check = true := @treeBlock_merge 192 32 32 c1Check c1Blk_192 c1Blk_224
theorem c1Mrg_0_256 : treeBlock 256 64 c1Check = true := @treeBlock_merge 256 32 32 c1Check c1Blk_256 c1Blk_288
theorem c1Mrg_0_320 : treeBlock 320 64 c1Check = true := @treeBlock_merge 320 32 32 c1Check c1Blk_320 c1Blk_352
theorem c1Mrg_0_384 : treeBlock 384 64 c1Check = true := @treeBlock_merge 384 32 32 c1Check c1Blk_384 c1Blk_416
theorem c1Mrg_0_448 : treeBlock 448 64 c1Check = true := @treeBlock_merge 448 32 32 c1Check c1Blk_448 c1Blk_480
theorem c1Mrg_0_512 : treeBlock 512 64 c1Check = true := @treeBlock_merge 512 32 32 c1Check c1Blk_512 c1Blk_544
theorem c1Mrg_0_576 : treeBlock 576 64 c1Check = true := @treeBlock_merge 576 32 32 c1Check c1Blk_576 c1Blk_608
theorem c1Mrg_0_640 : treeBlock 640 64 c1Check = true := @treeBlock_merge 640 32 32 c1Check c1Blk_640 c1Blk_672
theorem c1Mrg_0_704 : treeBlock 704 64 c1Check = true := @treeBlock_merge 704 32 32 c1Check c1Blk_704 c1Blk_736
theorem c1Mrg_0_768 : treeBlock 768 64 c1Check = true := @treeBlock_merge 768 32 32 c1Check c1Blk_768 c1Blk_800
theorem c1Mrg_0_832 : treeBlock 832 64 c1Check = true := @treeBlock_merge 832 32 32 c1Check c1Blk_832 c1Blk_864
theorem c1Mrg_0_896 : treeBlock 896 64 c1Check = true := @treeBlock_merge 896 32 32 c1Check c1Blk_896 c1Blk_928
theorem c1Mrg_0_960 : treeBlock 960 64 c1Check = true := @treeBlock_merge 960 32 32 c1Check c1Blk_960 c1Blk_992
theorem c1Mrg_0_1024 : treeBlock 1024 64 c1Check = true := @treeBlock_merge 1024 32 32 c1Check c1Blk_1024 c1Blk_1056
theorem c1Mrg_0_1088 : treeBlock 1088 64 c1Check = true := @treeBlock_merge 1088 32 32 c1Check c1Blk_1088 c1Blk_1120
theorem c1Mrg_0_1152 : treeBlock 1152 64 c1Check = true := @treeBlock_merge 1152 32 32 c1Check c1Blk_1152 c1Blk_1184
theorem c1Mrg_0_1216 : treeBlock 1216 64 c1Check = true := @treeBlock_merge 1216 32 32 c1Check c1Blk_1216 c1Blk_1248
theorem c1Mrg_0_1280 : treeBlock 1280 64 c1Check = true := @treeBlock_merge 1280 32 32 c1Check c1Blk_1280 c1Blk_1312
theorem c1Mrg_0_1344 : treeBlock 1344 64 c1Check = true := @treeBlock_merge 1344 32 32 c1Check c1Blk_1344 c1Blk_1376
theorem c1Mrg_0_1408 : treeBlock 1408 64 c1Check = true := @treeBlock_merge 1408 32 32 c1Check c1Blk_1408 c1Blk_1440
theorem c1Mrg_0_1472 : treeBlock 1472 64 c1Check = true := @treeBlock_merge 1472 32 32 c1Check c1Blk_1472 c1Blk_1504
theorem c1Mrg_0_1536 : treeBlock 1536 64 c1Check = true := @treeBlock_merge 1536 32 32 c1Check c1Blk_1536 c1Blk_1568
theorem c1Mrg_0_1600 : treeBlock 1600 64 c1Check = true := @treeBlock_merge 1600 32 32 c1Check c1Blk_1600 c1Blk_1632
theorem c1Mrg_0_1664 : treeBlock 1664 64 c1Check = true := @treeBlock_merge 1664 32 32 c1Check c1Blk_1664 c1Blk_1696
theorem c1Mrg_0_1728 : treeBlock 1728 64 c1Check = true := @treeBlock_merge 1728 32 32 c1Check c1Blk_1728 c1Blk_1760
theorem c1Mrg_0_1792 : treeBlock 1792 64 c1Check = true := @treeBlock_merge 1792 32 32 c1Check c1Blk_1792 c1Blk_1824
theorem c1Mrg_0_1856 : treeBlock 1856 64 c1Check = true := @treeBlock_merge 1856 32 32 c1Check c1Blk_1856 c1Blk_1888
theorem c1Mrg_0_1920 : treeBlock 1920 64 c1Check = true := @treeBlock_merge 1920 32 32 c1Check c1Blk_1920 c1Blk_1952
theorem c1Mrg_0_1984 : treeBlock 1984 64 c1Check = true := @treeBlock_merge 1984 32 32 c1Check c1Blk_1984 c1Blk_2016
theorem c1Mrg_0_2048 : treeBlock 2048 64 c1Check = true := @treeBlock_merge 2048 32 32 c1Check c1Blk_2048 c1Blk_2080
theorem c1Mrg_0_2112 : treeBlock 2112 64 c1Check = true := @treeBlock_merge 2112 32 32 c1Check c1Blk_2112 c1Blk_2144
theorem c1Mrg_0_2176 : treeBlock 2176 64 c1Check = true := @treeBlock_merge 2176 32 32 c1Check c1Blk_2176 c1Blk_2208
theorem c1Mrg_0_2240 : treeBlock 2240 64 c1Check = true := @treeBlock_merge 2240 32 32 c1Check c1Blk_2240 c1Blk_2272
theorem c1Mrg_0_2304 : treeBlock 2304 64 c1Check = true := @treeBlock_merge 2304 32 32 c1Check c1Blk_2304 c1Blk_2336
theorem c1Mrg_0_2368 : treeBlock 2368 64 c1Check = true := @treeBlock_merge 2368 32 32 c1Check c1Blk_2368 c1Blk_2400
theorem c1Mrg_1_0 : treeBlock 0 128 c1Check = true := @treeBlock_merge 0 64 64 c1Check c1Mrg_0_0 c1Mrg_0_64
theorem c1Mrg_1_128 : treeBlock 128 128 c1Check = true := @treeBlock_merge 128 64 64 c1Check c1Mrg_0_128 c1Mrg_0_192
theorem c1Mrg_1_256 : treeBlock 256 128 c1Check = true := @treeBlock_merge 256 64 64 c1Check c1Mrg_0_256 c1Mrg_0_320
theorem c1Mrg_1_384 : treeBlock 384 128 c1Check = true := @treeBlock_merge 384 64 64 c1Check c1Mrg_0_384 c1Mrg_0_448
theorem c1Mrg_1_512 : treeBlock 512 128 c1Check = true := @treeBlock_merge 512 64 64 c1Check c1Mrg_0_512 c1Mrg_0_576
theorem c1Mrg_1_640 : treeBlock 640 128 c1Check = true := @treeBlock_merge 640 64 64 c1Check c1Mrg_0_640 c1Mrg_0_704
theorem c1Mrg_1_768 : treeBlock 768 128 c1Check = true := @treeBlock_merge 768 64 64 c1Check c1Mrg_0_768 c1Mrg_0_832
theorem c1Mrg_1_896 : treeBlock 896 128 c1Check = true := @treeBlock_merge 896 64 64 c1Check c1Mrg_0_896 c1Mrg_0_960
theorem c1Mrg_1_1024 : treeBlock 1024 128 c1Check = true := @treeBlock_merge 1024 64 64 c1Check c1Mrg_0_1024 c1Mrg_0_1088
theorem c1Mrg_1_1152 : treeBlock 1152 128 c1Check = true := @treeBlock_merge 1152 64 64 c1Check c1Mrg_0_1152 c1Mrg_0_1216
theorem c1Mrg_1_1280 : treeBlock 1280 128 c1Check = true := @treeBlock_merge 1280 64 64 c1Check c1Mrg_0_1280 c1Mrg_0_1344
theorem c1Mrg_1_1408 : treeBlock 1408 128 c1Check = true := @treeBlock_merge 1408 64 64 c1Check c1Mrg_0_1408 c1Mrg_0_1472
theorem c1Mrg_1_1536 : treeBlock 1536 128 c1Check = true := @treeBlock_merge 1536 64 64 c1Check c1Mrg_0_1536 c1Mrg_0_1600
theorem c1Mrg_1_1664 : treeBlock 1664 128 c1Check = true := @treeBlock_merge 1664 64 64 c1Check c1Mrg_0_1664 c1Mrg_0_1728
theorem c1Mrg_1_1792 : treeBlock 1792 128 c1Check = true := @treeBlock_merge 1792 64 64 c1Check c1Mrg_0_1792 c1Mrg_0_1856
theorem c1Mrg_1_1920 : treeBlock 1920 128 c1Check = true := @treeBlock_merge 1920 64 64 c1Check c1Mrg_0_1920 c1Mrg_0_1984
theorem c1Mrg_1_2048 : treeBlock 2048 128 c1Check = true := @treeBlock_merge 2048 64 64 c1Check c1Mrg_0_2048 c1Mrg_0_2112
theorem c1Mrg_1_2176 : treeBlock 2176 128 c1Check = true := @treeBlock_merge 2176 64 64 c1Check c1Mrg_0_2176 c1Mrg_0_2240
theorem c1Mrg_1_2304 : treeBlock 2304 128 c1Check = true := @treeBlock_merge 2304 64 64 c1Check c1Mrg_0_2304 c1Mrg_0_2368
theorem c1Mrg_2_0 : treeBlock 0 256 c1Check = true := @treeBlock_merge 0 128 128 c1Check c1Mrg_1_0 c1Mrg_1_128
theorem c1Mrg_2_256 : treeBlock 256 256 c1Check = true := @treeBlock_merge 256 128 128 c1Check c1Mrg_1_256 c1Mrg_1_384
theorem c1Mrg_2_512 : treeBlock 512 256 c1Check = true := @treeBlock_merge 512 128 128 c1Check c1Mrg_1_512 c1Mrg_1_640
theorem c1Mrg_2_768 : treeBlock 768 256 c1Check = true := @treeBlock_merge 768 128 128 c1Check c1Mrg_1_768 c1Mrg_1_896
theorem c1Mrg_2_1024 : treeBlock 1024 256 c1Check = true := @treeBlock_merge 1024 128 128 c1Check c1Mrg_1_1024 c1Mrg_1_1152
theorem c1Mrg_2_1280 : treeBlock 1280 256 c1Check = true := @treeBlock_merge 1280 128 128 c1Check c1Mrg_1_1280 c1Mrg_1_1408
theorem c1Mrg_2_1536 : treeBlock 1536 256 c1Check = true := @treeBlock_merge 1536 128 128 c1Check c1Mrg_1_1536 c1Mrg_1_1664
theorem c1Mrg_2_1792 : treeBlock 1792 256 c1Check = true := @treeBlock_merge 1792 128 128 c1Check c1Mrg_1_1792 c1Mrg_1_1920
theorem c1Mrg_2_2048 : treeBlock 2048 256 c1Check = true := @treeBlock_merge 2048 128 128 c1Check c1Mrg_1_2048 c1Mrg_1_2176
theorem c1Mrg_2_2304 : treeBlock 2304 136 c1Check = true := @treeBlock_merge 2304 128 8 c1Check c1Mrg_1_2304 c1Blk_2432
theorem c1Mrg_3_0 : treeBlock 0 512 c1Check = true := @treeBlock_merge 0 256 256 c1Check c1Mrg_2_0 c1Mrg_2_256
theorem c1Mrg_3_512 : treeBlock 512 512 c1Check = true := @treeBlock_merge 512 256 256 c1Check c1Mrg_2_512 c1Mrg_2_768
theorem c1Mrg_3_1024 : treeBlock 1024 512 c1Check = true := @treeBlock_merge 1024 256 256 c1Check c1Mrg_2_1024 c1Mrg_2_1280
theorem c1Mrg_3_1536 : treeBlock 1536 512 c1Check = true := @treeBlock_merge 1536 256 256 c1Check c1Mrg_2_1536 c1Mrg_2_1792
theorem c1Mrg_3_2048 : treeBlock 2048 392 c1Check = true := @treeBlock_merge 2048 256 136 c1Check c1Mrg_2_2048 c1Mrg_2_2304
theorem c1Mrg_4_0 : treeBlock 0 1024 c1Check = true := @treeBlock_merge 0 512 512 c1Check c1Mrg_3_0 c1Mrg_3_512
theorem c1Mrg_4_1024 : treeBlock 1024 1024 c1Check = true := @treeBlock_merge 1024 512 512 c1Check c1Mrg_3_1024 c1Mrg_3_1536
theorem c1Mrg_5_0 : treeBlock 0 2048 c1Check = true := @treeBlock_merge 0 1024 1024 c1Check c1Mrg_4_0 c1Mrg_4_1024
theorem c1Mrg_6_0 : treeBlock 0 2440 c1Check = true := @treeBlock_merge 0 2048 392 c1Check c1Mrg_5_0 c1Mrg_3_2048
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 2440 c1States c1Moves c1Links 0) c1Stock 10 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d14Lower) d13Lower) d12Lower) d11Lower) d10Lower) d9Lower) d8Lower) d7Lower) d6Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 11 := by
  apply lowerDag (width := 128) _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Mrg_6_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 11, c1Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333000303030003300000000000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [301128, 553008, 815144, 1077272, 1349644]
def c2Cuts : List Bound := []
def c2Chart : Option RowChart := some ⟨[56, 57, 60, 61, 76, 77, 84, 85, 108, 109, 112, 113, 28, 29, 44, 45, 48, 49, 52, 53, 68, 69, 80, 81], rfl⟩
def c2Sample : DagSample := (0x88542213060700a9543a3d168f46a3d2895428540e0f0583c1a0f0a054069343239148e4623924934184c0c0e05038180e0904c, 23)
def c2Links : DagLinks := dagLookupLinks 0x9 0x3e 2 1 6 1 1 3
def c2Data : Forest := fun i => decodeNode 1 7 0x7c i
def c2Tags := dagTraceTags c2Mask 23 (dagTagBases c2Stock 0x3c63189739cebffb9c9cefff7ff188f83e0 0x3042109318c63bda9418cef77bd080f83e0 23) 5 c2Data
def c2States := dagTrace c2Mask c2Stock 5 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNode c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 1 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 5 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 1 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_0 : treeBlock 0 1 c2Check = true := by decide +kernel
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 1 c2States c2Moves c2Links 0) c2Stock 5 = true := c2RootAll
theorem c2Known : Known c2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c2Autos _ _ _ c2Known _ c2Roots c2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c2Fact : Bound := (c2Mask, c2Stock, 6, c2Goal)

def d15Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def d15Goal : Word := 0xc0c0c0c080800000c00000000000000
def d15Stock : List Word := [0x8080808080808080808080808080808, 0xc000c000c000c000c000c000c000c00, 0xc0c00000c0c00000c0c00000c0c0000, 0xc0c0c0c000000000c0c0c0c00000000, 0xc0c0c0c0c0c0c0c0000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [42578, 291890, 554026, 816154, 1091091]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[58, 59, 83, 91, 98, 99, 106, 107, 114, 115, 122, 123, 27, 42, 43, 50, 51, 67, 75, 82, 90, 66, 26, 74], rfl⟩
def d15Sample : DagSample := (0x1198c86632596c44622118886530d96c363b158ec663b2d16c26530d0e8543a190e8a453, 16)
def d15Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d15Data : Forest := fun i => decodeNode 1 6 0x3e i
def d15Tags := dagTraceTags d15Mask 16 (dagTagBases d15Stock 0xfe31d9ce27ff23eee7f1 0x6c2190c6037b23ace7d0 16) 5 d15Data
def d15States := dagTrace d15Mask d15Stock 5 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNode d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 1 d15States d15Moves d15Links d15Sample d15Tags
def d15RootAt (token : Nat) : Bool :=
  let s := rootState d15Stock 5 token
  !dagAllowedRoot d15Witnesses s.2.1 || dagLocal d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) s ||
  dagRef 1 d15States d15Moves d15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15RootAll : treeBlock 0 32 d15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_0 : treeBlock 0 1 d15Check = true := by decide +kernel
theorem d15Roots : dagCheckRoots d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) d15Witnesses (dagRef 1 d15States d15Moves d15Links 0) d15Stock 5 = true := d15RootAll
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

def d16Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def d16Goal : Word := 0xcc00cc00c800c000cc00c00000000000
def d16Stock : List Word := [0x88008800880088008800880088008800, 0xc000c000c000c000c000c000c000c000, 0xcc000000cc000000cc000000cc000000, 0xcc00cc0000000000cc00cc0000000000, 0xcc00cc00cc00cc000000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [46682, 285738, 554026, 809998, 1088526]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[91, 47, 58, 59, 78, 79, 46, 94, 106, 107, 95, 62, 42, 43, 75, 90, 31, 14, 15, 74, 27, 30, 26, 11], rfl⟩
def d16Sample : DagSample := (0x259a8946a151a8b43a2d178b44e0f178363b2593c365b0d0e8965b251381e4f078bc563b158bc1c4e070b8543a150b8b45b, 22)
def d16Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170381a2c158ac03401 0x70082c041a648c010580e2b0e132588620398e98c50a064402a180d080482010001f 9 4 12 4 1 6
def d16Data : Forest := fun i => decodeNode 4 16 0x10e3245010401c3c38192c1620131d13141032102a101a10121008101f0 i
def d16Tags := dagTraceTags d16Mask 22 (dagTagBases d16Stock 0x3bb711f123b86dc450e8ee8075e1 0x3726012001987d801020662075e0 22) 6 d16Data
def d16States := dagTrace d16Mask d16Stock 6 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNode d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 15 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 6 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 15 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_0 : treeBlock 0 15 d16Check = true := by decide +kernel
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 15 d16States d16Moves d16Links 0) d16Stock 6 = true := d16RootAll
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

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccccccc8c8c000cc00c00000000000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [42578, 285738, 547878, 816170, 1072142, 1350670]
def c3Cuts : List Bound := [d1Fact, d7Fact, d15Fact, d16Fact]
def c3Chart : Option RowChart := some ⟨[46, 47, 58, 59, 78, 79, 83, 86, 91, 63, 87, 62, 42, 43, 70, 71, 75, 82, 90, 14, 15, 50, 51, 54], rfl⟩
def c3Sample : DagSample := (0xb158363b23158663b2593c26530d0e88653190e8944e0793c1e2f158ec4e2f158bcb45b071381c2e150e84c2e150b8a453, 22)
def c3Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c3Data : Forest := fun i => decodeNode 1 2 0x0 i
def c3Tags := dagTraceTags c3Mask 22 (dagTagBases c3Stock 0xad61854a79ef789256bffea876d974fc1 0x2941044238ed6810529efaa034d174f80 22) 8 c3Data
def c3States := dagTrace c3Mask c3Stock 8 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNode c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 0 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 8 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 0 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
theorem c3Blk_0 : treeBlock 0 0 c3Check = true := rfl
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 0 c3States c3Moves c3Links 0) c3Stock 8 = true := c3RootAll
theorem c3Known : Known c3Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d16Lower) d15Lower) d7Lower) d1Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c3Autos _ _ _ c3Known _ c3Roots c3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def c3Fact : Bound := (c3Mask, c3Stock, 9, c3Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def c4Goal : Word := 0xf0f0c0c080800000f00000000000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [42578, 304721, 553008, 815144, 1077272, 1353235]
def c4Cuts : List Bound := []
def c4Chart : Option RowChart := some ⟨[83, 91, 58, 59, 56, 57, 98, 99, 106, 107, 112, 113, 27, 42, 43, 48, 49, 50, 51, 67, 75, 81, 82, 89], rfl⟩
def c4Sample : DagSample := (0xa238290e8c038289c0546221988c0702118894622194c60701198c363b158ec663b3098c44620d0e8543a190e8c0620d96c3239148e462392c96cb45b0994c3038140e060382894ca453, 33)
def c4Links : DagLinks := dagLookupLinks 0x9409409029009009009008e18e08c18a18818428407e37c17a17627417217016e16c16c06c06c06c06c06c06c06c06636606225e25e05834e54454403a53a03242c3244240240031001 0x179982e0305f260ba4c159982a330526789c0f16c9e283304c060b19014b1e2b93054c60a70f143202763c4f878999011b1e1f34836090898c09012206242a060964f1231e1e3304787c81898e99f1a03e2804c8a4f90b21206323867c640f8fe1e9e6403ac647189898131bc3d34c6465898901318c3c2ec60580c0ac99146322667c480f88fa210c3f1f8703a4fc6c998c92c16c84298c84b13086200e67c18c50281f040360604c0803808040003f 12 5 12 6 1 7
def c4Data : Forest := fun i => decodeNode 6 18 0x930a64c2793c8990219307d8c1fc3c79901dc3c6d901a93c318f0cc3e2e4f8a642298c8ac3d219008632218988c3d198c866261b0f05630140c05932118c8433e100f84f44070fc1c38064fc1933064b01642058c8162605880133e04c50103e040d81026040381008040fc0 i
def c4Tags := dagTraceTags c4Mask 33 (dagTagBases c4Stock 0x7fc631c7ff7ff71cf26e77fff0073bf71377ff1c600be0fe3 0x3df042186546f730cd02a56fb844633b61377bd0c328be0fa2 33) 7 c4Data
def c4States := dagTrace c4Mask c4Stock 7 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNode c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 48 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 7 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 48 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_0 : treeBlock 0 32 c4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_32 : treeBlock 32 16 c4Check = true := by decide +kernel
theorem c4Mrg_0_0 : treeBlock 0 48 c4Check = true := @treeBlock_merge 0 32 16 c4Check c4Blk_0 c4Blk_32
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 48 c4States c4Moves c4Links 0) c4Stock 7 = true := c4RootAll
theorem c4Known : Known c4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c4Fact : Bound := (c4Mask, c4Stock, 8, c4Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0c0f0f0f000f000c00000000000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [285740, 547878, 817196, 1072142, 1349644]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[46, 47, 60, 61, 102, 103, 76, 77, 78, 79, 84, 85, 44, 45, 70, 71, 100, 101, 38, 39, 14, 15, 52, 53], rfl⟩
def c5Sample : DagSample := (0x38540a1504c66221308c66231588c540793c3a3d229546a3d3299c1c4e0e0f088541a0f0c866069341e2f168f44e2f168bc184c070b8583c130b8582e, 27)
def c5Links : DagLinks := dagLookupLinks 0xe0e0e0e0e0e0e0d1d0c1b1b0b02902 0x1a650c01c5b122b0e132588620399b98ccca6284026180f08020207e003e 8 4 12 4 1 6
def c5Data : Forest := fun i => decodeNode 3 15 0xca380e5624987064b0b10133726664c50813101e201040fc01f0 i
def c5Tags := dagTraceTags c5Mask 27 (dagTagBases c5Stock 0x3fd6b08145adefc6e7108235affcb462b580f83e0 0x794a001018ce7c0a50010318ef4bc20a500f83e0 27) 6 c5Data
def c5States := dagTrace c5Mask c5Stock 6 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNode c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 14 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 6 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 14 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 14 c5Check = true := by decide +kernel
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 14 c5States c5Moves c5Links 0) c5Stock 6 = true := c5RootAll
theorem c5Known : Known c5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c5Autos _ _ _ c5Known _ c5Roots c5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c5Fact : Bound := (c5Mask, c5Stock, 7, c5Goal)

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c6Goal : Word := 0xff00cc00f800000000000000000000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [42578, 304721, 567376, 828995, 1098818, 1353235]
def c6Cuts : List Bound := []
def c6Chart : Option RowChart := some ⟨[83, 84, 85, 86, 98, 99, 102, 103, 112, 113, 87, 114, 81, 82, 71, 80, 67, 70, 96, 97, 100, 101, 49, 50], rfl⟩
def c6Sample : DagSample := (0x646232150a2700b1588e6723158c8660a9548c6622954a4563098c28542198c885428954c0620994c84622194ca0542894ca453, 23)
def c6Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def c6Data : Forest := fun i => decodeNode 1 7 0x7e i
def c6Tags := dagTraceTags c6Mask 23 (dagTagBases c6Stock 0x3fffffd54a50756b5ebfd6127ad3d84aaab 0x1bbdefe10840b1294ebf94027291c94aaaa 23) 6 c6Data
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

def d17Mask : Word := 0xf000f000f000f000f000f000f000f00
def d17Goal : Word := 0xf000c00080000000f00000000000000
def d17Stock : List Word := [0xa000a000a000a000a000a000a000a00, 0xc000c000c000c000c000c000c000c00, 0xf0000000f0000000f0000000f000000, 0xf000f00000000000f000f0000000000, 0xf000f000f000f000000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [46682, 308825, 553000, 815128, 1095195]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[91, 106, 107, 59, 56, 57, 58, 120, 121, 122, 123, 91, 27, 42, 43, 75, 89, 90, 104, 105, 74, 24, 88, 40], rfl⟩
def d17Sample : DagSample := (0x966a2596c363b158ec566b0d0e8543a349ac546a0c8e45239341a8365b0c0e050382c96cb45b, 17)
def d17Links : DagLinks := dagLookupLinks 0x119 0xe6001f 3 1 10 2 1 3
def d17Data : Forest := fun i => decodeNode 1 11 0x33083e i
def d17Tags := dagTraceTags d17Mask 17 (dagTagBases d17Stock 0x19333bff63b37ffe66f2d3 0x182231bb21226ffa23f2d2 17) 5 d17Data
def d17States := dagTrace d17Mask d17Stock 5 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNode d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 2 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 5 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 2 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Blk_0 : treeBlock 0 2 d17Check = true := by decide +kernel
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 2 d17States d17Moves d17Links 0) d17Stock 5 = true := d17RootAll
theorem d17Known : Known d17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Lower : Lower d17Mask d17Stock d17Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d17Autos _ _ _ d17Known _ d17Roots d17Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d17Fact : Bound := (d17Mask, d17Stock, 6, d17Goal)

def d18Mask : Word := 0xff00ff00ff00ff000000000000000000
def d18Goal : Word := 0xff00fc00f800f0000000000000000000
def d18Stock : List Word := [0xaa00aa00aa00aa000000000000000000, 0xcc00cc00cc00cc000000000000000000, 0xf000f000f000f0000000000000000000, 0xff000000ff0000000000000000000000, 0xff00ff00000000000000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [46682, 308825, 563272, 833099, 1102922]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[91, 106, 107, 120, 121, 92, 93, 94, 77, 78, 108, 109, 75, 89, 90, 104, 105, 74, 88, 73, 72, 75, 89, 90], rfl⟩
def d18Sample : DagSample := (0xd24d2c170b2792593cb078349e4944e349ac966b341e0924d341a8946a2596c904c2c96cb45b, 17)
def d18Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d18Data : Forest := fun i => decodeNode 1 6 0x3e i
def d18Tags := dagTraceTags d18Mask 17 (dagTagBases d18Stock 0x5bb06c45e91104e776b4b 0x10aa06801800004a336b4a 17) 5 d18Data
def d18States := dagTrace d18Mask d18Stock 5 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNode d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 1 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 5 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 1 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 1 d18Check = true := by decide +kernel
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 1 d18States d18Moves d18Links 0) d18Stock 5 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d18Autos _ _ _ d18Known _ d18Roots d18Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d18Fact : Bound := (d18Mask, d18Stock, 6, d18Goal)

def c7Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def c7Goal : Word := 0xff00fc00f800f000ff00c00000000000
def c7Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [46682, 285740, 547882, 815144, 1072142, 1349644]
def c7Cuts : List Bound := [d3Fact, d11Fact, d16Fact, d17Fact, d18Fact]
def c7Chart : Option RowChart := some ⟨[91, 47, 46, 106, 107, 59, 60, 61, 76, 77, 78, 79, 42, 43, 44, 45, 75, 89, 90, 104, 105, 27, 28, 74], rfl⟩
def c7Sample : DagSample := (0x1e4f0c8e4563b24934d06a071383038150e8904c2c96c1a4d078bc5239158bc5a2f061301c2e140e0542e160b8b45b, 21)
def c7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c7Data : Forest := fun i => decodeNode 1 2 0x0 i
def c7Tags := dagTraceTags c7Mask 21 (dagTagBases c7Stock 0x273842d63de63484ca5bdab55afe0fc1 0x63002521ce42400c219ca9452be0fc0 21) 8 c7Data
def c7States := dagTrace c7Mask c7Stock 8 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNode c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 0 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 8 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 0 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
theorem c7Blk_0 : treeBlock 0 0 c7Check = true := rfl
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 0 c7States c7Moves c7Links 0) c7Stock 8 = true := c7RootAll
theorem c7Known : Known c7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d18Lower) d17Lower) d16Lower) d11Lower) d3Lower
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

def c8Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c8Goal : Word := 0xfccc0000f0000000c00000000000
def c8Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [285740, 547882, 810022, 1072142, 1349644]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[46, 47, 76, 77, 78, 79, 98, 99, 102, 103, 106, 107, 14, 15, 38, 39, 42, 43, 44, 45, 70, 71, 74, 75], rfl⟩
def c8Sample : DagSample := (0x4c620793c866322934924d3098c1c4e21188884c24130c062069341e2f138bc562f168bc184c070b84c2e150b8582e, 21)
def c8Links : DagLinks := dagLookupLinks 0x148b4c1 0xc183c60b18109003e 5 2 10 3 1 4
def c8Data : Forest := fun i => decodeNode 2 12 0xc62c610910f8 i
def c8Tags := dagTraceTags c8Mask 21 (dagTagBases c8Stock 0x3ffc214a5ef5adffad6fff9cbdef83e0 0xf7801084e74a5bde94ef78c39cf83e0 21) 5 c8Data
def c8States := dagTrace c8Mask c8Stock 5 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNode c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 4 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 5 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 4 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 4 c8Check = true := by decide +kernel
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 4 c8States c8Moves c8Links 0) c8Stock 5 = true := c8RootAll
theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c8Fact : Bound := (c8Mask, c8Stock, 6, c8Goal)

def c9Mask : Word := 0xffff0000ffff0000ffff0000ffff0000
def c9Goal : Word := 0xffff0000f8f80000ff00000000000000
def c9Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xcccc0000cccc0000cccc0000cccc0000, 0xf0f00000f0f00000f0f00000f0f00000, 0xff000000ff000000ff000000ff000000, 0xffff000000000000ffff000000000000, 0xffff0000ffff00000000000000000000]
def c9Witnesses := unpackWitnesses c9Stock [42578, 304721, 567376, 815152, 1077272, 1353235]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[83, 91, 58, 59, 60, 61, 62, 63, 56, 84, 85, 86, 81, 82, 89, 90, 31, 48, 49, 50, 51, 52, 53, 54], rfl⟩
def c9Sample : DagSample := (0x181c03e53289c03e3a0b158363b198ecb05c0a954343a190e8a4560a1503239188e4a2552c96cb45b0994c3038180e0a0542894ca453, 24)
def c9Links : DagLinks := dagLookupLinks 0xd59 0x240983f 3 1 6 2 1 3
def c9Data : Forest := fun i => decodeNode 2 8 0x4231fc i
def c9Tags := dagTraceTags c9Mask 24 (dagTagBases c9Stock 0xe999e7b666181766d80999045e70e34687e3 0x2111c78222085544d05888005e70617687a2 24) 5 c9Data
def c9States := dagTrace c9Mask c9Stock 5 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNode c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 3 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 5 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 3 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 3 c9Check = true := by decide +kernel
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 3 c9States c9Moves c9Links 0) c9Stock 5 = true := c9RootAll
theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c9Autos _ _ _ c9Known _ c9Roots c9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c9Fact : Bound := (c9Mask, c9Stock, 6, c9Goal)

def c10Mask : Word := 0xffffffff00000000ffffffff
def c10Goal : Word := 0xf8f8f0000000000000000000
def c10Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa, 0xcccccccc00000000cccccccc, 0xf0f0f0f000000000f0f0f0f0, 0xff00ff0000000000ff00ff00, 0xffff000000000000ffff0000, 0xffffffff0000000000000000]
def c10Witnesses := unpackWitnesses c10Stock [42578, 304721, 563272, 825412, 1091139, 1349644]
def c10Cuts : List Bound := []
def c10Chart : Option RowChart := some ⟨[83, 91, 78, 79, 76, 84, 85, 86, 77, 87, 92, 93, 68, 69, 70, 71, 75, 81, 82, 89, 90, 27, 28, 29], rfl⟩
def c10Sample : DagSample := (0x793c8c562393c964f071388a5523138944e06934885422934924d2c96cb45b06130865322130904c2894ca453, 20)
def c10Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c10Data : Forest := fun i => decodeNode 1 2 0x0 i
def c10Tags := dagTraceTags c10Mask 20 (dagTagBases c10Stock 0xfffff444d3bbbecfff2cfb0d3b4bd3 0x777df000c3999e4eee28fb051b4b92 20) 5 c10Data
def c10States := dagTrace c10Mask c10Stock 5 c10Data
def c10MoveCert : List (DagMoveRecord 128) := []
def c10Moves := dagMoves c10MoveCert
theorem c10Autos : DagMovesOK c10Mask c10Goal 128 c10Moves := dagMovesOfCheck (by decide +kernel)
def c10Check := dagCheckNode c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) 0 c10States c10Moves c10Links c10Sample c10Tags
def c10RootAt (token : Nat) : Bool :=
  let s := rootState c10Stock 5 token
  !dagAllowedRoot c10Witnesses s.2.1 || dagLocal c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) s ||
  dagRef 0 c10States c10Moves c10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootAll : treeBlock 0 64 c10RootAt = true := by decide +kernel
theorem c10Blk_0 : treeBlock 0 0 c10Check = true := rfl
theorem c10Roots : dagCheckRoots c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) c10Witnesses (dagRef 0 c10States c10Moves c10Links 0) c10Stock 5 = true := c10RootAll
theorem c10Known : Known c10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower c10Mask c10Stock c10Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c10Autos _ _ _ c10Known _ c10Roots c10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c10Fact : Bound := (c10Mask, c10Stock, 6, c10Goal)

def c11Mask : Word := 0xffffffff00000000ffffffff00000000
def c11Goal : Word := 0xfffffccc00000000ff00c00000000000
def c11Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def c11Witnesses := unpackWitnesses c11Stock [285740, 547882, 810022, 1077288, 1360930]
def c11Cuts : List Bound := []
def c11Chart : Option RowChart := some ⟨[46, 47, 108, 109, 58, 59, 60, 61, 98, 99, 102, 103, 42, 43, 44, 45, 100, 101, 104, 105, 50, 51, 52, 53], rfl⟩
def c11Sample : DagSample := (0x6c62321c0c862191c06070321b0c070160f0586c1399c563b188e4d26d3098c4c66150e86038341b0c0621198c5239138bc562f168bc4462140e04c2e150b8582e, 29)
def c11Links : DagLinks := dagLookupLinks 0x160b0546a150a0d02814098cc2251088405e2e1703805802 0x4c0713018480f1132438071033c3c070e01c370e0c92c2d880a33724ccc832a1cc686314140dc40330c0a82008040fc003e 9 4 12 5 1 6
def c11Data : Forest := fun i => decodeNode 4 16 0x18f03cb324933c601c501c4c38192c162013371333132a131a131410371033102a1008103f003e0 i
def c11Tags := dagTraceTags c11Mask 29 (dagTagBases c11Stock 0x3fb39c20b66310805b9cf782e5239e819cdee00f83e0 0x19831801302100001a94b5f2e10296418c5ac00f83e0 29) 6 c11Data
def c11States := dagTrace c11Mask c11Stock 6 c11Data
def c11MoveCert : List (DagMoveRecord 128) := []
def c11Moves := dagMoves c11MoveCert
theorem c11Autos : DagMovesOK c11Mask c11Goal 128 c11Moves := dagMovesOfCheck (by decide +kernel)
def c11Check := dagCheckNode c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) 20 c11States c11Moves c11Links c11Sample c11Tags
def c11RootAt (token : Nat) : Bool :=
  let s := rootState c11Stock 6 token
  !dagAllowedRoot c11Witnesses s.2.1 || dagLocal c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) s ||
  dagRef 20 c11States c11Moves c11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11RootAll : treeBlock 0 64 c11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11Blk_0 : treeBlock 0 20 c11Check = true := by decide +kernel
theorem c11Roots : dagCheckRoots c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) c11Witnesses (dagRef 20 c11States c11Moves c11Links 0) c11Stock 6 = true := c11RootAll
theorem c11Known : Known c11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11Lower : Lower c11Mask c11Stock c11Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c11Autos _ _ _ c11Known _ c11Roots c11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c11Fact : Bound := (c11Mask, c11Stock, 7, c11Goal)

def c12Mask : Word := 0xffffffffffffffff0000000000000000
def c12Goal : Word := 0xfffffcccf8f8f0000000000000000000
def c12Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c12Witnesses := unpackWitnesses c12Stock [42578, 304721, 563272, 825412, 1091139, 1360962]
def c12Cuts : List Bound := []
def c12Chart : Option RowChart := some ⟨[83, 91, 78, 79, 76, 84, 85, 86, 77, 98, 99, 102, 70, 71, 75, 81, 82, 89, 90, 100, 101, 104, 105, 74], rfl⟩
def c12Sample : DagSample := (0x8e5329150d070289c0a254301c0c86c251a8c84c2596c9653341b0a054281c0c8662399c8c562393c964f3098c8c66229548c4e25138c0622198c885422934924d2c96cb45b21188865322130904c2894ca453, 37)
def c12Links : DagLinks := dagLookupLinks 0xb60b60b60b60b41b21b20b20b20b20b20b01ac2aa1aa0aa0aa0aa0aa0a81a80a80a61a60a60a60a41a219479219018e18a28438217c37a17817617417407217207016c26826616606226206015085004c24254204014003a33a03052c2244240031001 0x4031c403343f3243f6303e0303e3243d01c3d328390302f0283c635376293b31e34036320263a01e2e00e396303862438628386303102437626360262d00e356343563c343243303c3362a32630316343003c2f3302e6302d6342a0282c0402b01c2a32429348280482763c2663225631246301d042230321b0261701e1500e219302263421932206361f6341a0321400e1300c1e93d1d62a1c03c1b9361a62519042180291300e17936166321593614625130321201e11f4410c430fc380e9370d9360c92c0b6330a6250962008333073140604205033040320301e0200e010080003f 12 5 12 7 1 7
def c12Data : Forest := fun i => decodeNode 6 18 0xcd3c630d4c934328ad8d6531e9407a5630918c216268009a063c78c91e62a758c1c6346c0f1a330618c1663454101401c50c91334844121163c3d8c8e631398c0e032398d0c9322d8d8b6342e4f4762a1c0f07936158945042140a45936118c849360d89430320c0783f440710c1c38064dc1936064b0163305894162004ccc1314041081033040c8101e040381008040fc0 i
def c12Tags := dagTraceTags c12Mask 37 (dagTagBases c12Stock 0xdc5c63041f8d9084d303d0631e6254df79c32058fef1e700c2e8bd3 0x9a4842000b018000c32170210e24141e718230587ad0e330c2e8b92 37) 7 c12Data
def c12States := dagTrace c12Mask c12Stock 7 c12Data
def c12MoveCert : List (DagMoveRecord 128) := []
def c12Moves := dagMoves c12MoveCert
theorem c12Autos : DagMovesOK c12Mask c12Goal 128 c12Moves := dagMovesOfCheck (by decide +kernel)
def c12Check := dagCheckNode c12Mask c12Goal c12Chart (dagKnownCloses c12Goal c12Cuts) 65 c12States c12Moves c12Links c12Sample c12Tags
def c12RootAt (token : Nat) : Bool :=
  let s := rootState c12Stock 7 token
  !dagAllowedRoot c12Witnesses s.2.1 || dagLocal c12Mask c12Goal c12Chart (dagKnownCloses c12Goal c12Cuts) s ||
  dagRef 65 c12States c12Moves c12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12RootAll : treeBlock 0 64 c12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12Blk_0 : treeBlock 0 32 c12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12Blk_32 : treeBlock 32 32 c12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12Blk_64 : treeBlock 64 1 c12Check = true := by decide +kernel
theorem c12Mrg_0_0 : treeBlock 0 64 c12Check = true := @treeBlock_merge 0 32 32 c12Check c12Blk_0 c12Blk_32
theorem c12Mrg_1_0 : treeBlock 0 65 c12Check = true := @treeBlock_merge 0 64 1 c12Check c12Mrg_0_0 c12Blk_64
theorem c12Roots : dagCheckRoots c12Mask c12Goal c12Chart (dagKnownCloses c12Goal c12Cuts) c12Witnesses (dagRef 65 c12States c12Moves c12Links 0) c12Stock 7 = true := c12RootAll
theorem c12Known : Known c12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12Lower : Lower c12Mask c12Stock c12Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c12Autos _ _ _ c12Known _ c12Roots c12Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c12Fact : Bound := (c12Mask, c12Stock, 8, c12Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xfffffcccf8f8f000ff00c00000000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [42578, 285740, 547882, 810022, 1077288, 1334286, 1611788]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact, c10Fact, c11Fact, c12Fact]
def f7Chart : Option RowChart := some ⟨[46, 47, 83, 91, 58, 59, 60, 61, 76, 77, 78, 79, 42, 43, 44, 45, 70, 71, 75, 81, 82, 89, 90, 100], rfl⟩
def f7Sample : DagSample := (0x793c3239158ec623924934b25b071383038150e8603824130a253069341e2f148e44e2f158bc5a2f2d16c184c070b85038130b8542e160b8a453, 26)
def f7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def f7Data : Forest := fun i => decodeNode 1 2 0x0 i
def f7Tags := dagTraceTags f7Mask 26 (dagTagBases f7Stock 0x238e0c171c7cf9d74891ffefffa28b76ea695ebff07f81 0x30c08130c3c79554081efaefda08356aa285ab7f07f00 26) 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 0 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 0 f7States f7Moves f7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel
theorem f7Blk_0 : treeBlock 0 0 f7Check = true := rfl
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 0 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c12Lower) c11Lower) c10Lower) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 12 := by
  apply lowerDag (width := 128) _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [f7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def f7Fn (x : Fin 7 → Bool) : Bool :=
  (340282302030898431191906572105557213184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def f7Raw : List (BitVec 128) :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000]

def f7Target : BitVec 128 := 0xfffffcccf8f8f000ff00c00000000000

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
      { op := .and, inputs := [0, 1] },
      { op := .or,  inputs := [7, 2] },
      { op := .or,  inputs := [1, 4] },
      { op := .and, inputs := [2, 3] },
      { op := .or,  inputs := [10, 4] },
      { op := .and, inputs := [8, 11] },
      { op := .and, inputs := [12, 6] },
      { op := .and, inputs := [3, 11] },
      { op := .or,  inputs := [14, 6] },
      { op := .and, inputs := [9, 5] },
      { op := .or,  inputs := [13, 16] },
      { op := .and, inputs := [17, 15] }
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

end PEqualNP.Outside.V_meta_113758__k12_aux

open PEqualNP.Outside.V_meta_113758__k12_aux in
theorem PEqualNP.Outside.V_meta_113758__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302030898431191906572105557213184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302030898431191906572105557213184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨⟨c12, by simp [c12, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel, eval_c12⟩, f7ExactLower⟩
