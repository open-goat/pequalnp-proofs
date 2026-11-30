import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113141__k12_aux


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

def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem hcsWitnessEval {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  rw [hx]
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn fun j : Fin n => r.testBit j.val :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f (fun j : Fin n => r.testBit j.val) :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn fun j : Fin n => r.testBit j.val)).getD C.output false =
      f (fun j : Fin n => r.testBit j.val)
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]


def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555555500000005444000050000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [25648, 276504, 538644, 800780, 1074194, 1359904]
def c0Cuts : List Bound := []
def c0Chart : Option RowChart := some ⟨[28, 30, 50, 54, 58, 60, 92, 94, 96, 98, 100, 102, 52, 56, 34, 38, 42, 44, 46, 48, 22, 26, 76, 78], rfl⟩
def c0Sample : DagSample := (0x4c66201804c362a170b05c12190343a110c8683c1c0f0703a111882c36070782c1e0d078683610180243206070281c0c0706032, 23)
def c0Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c0Data : Forest := fun i => decodeNode 1 2 0x0 i
def c0Tags := dagTraceTags c0Mask 23 (dagTagBases c0Stock 0x37041073fc713befbe35ce3af33e7519fd1 0x16000052f8611aebae14ca2ad23a6518f90 23) 5 c0Data
def c0States := dagTrace c0Mask c0Stock 5 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNode c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 0 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 5 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 0 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
theorem c0Blk_0 : treeBlock 0 0 c0Check = true := rfl
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 0 c0States c0Moves c0Links 0) c0Stock 5 = true := c0RootAll
theorem c0Known : Known c0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c0Fact : Bound := (c0Mask, c0Stock, 6, c0Goal)

def d0Mask : Word := 0x88888888888888888888888888888888
def d0Goal : Word := 0x88888888888880808888000088000000
def d0Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [36419, 275987, 538123, 812563, 1084935]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[27, 31, 51, 55, 71, 79, 83, 99, 107, 87, 91, 63, 19, 23, 67, 75, 39, 43, 47, 15, 35, 11, 7, 3], rfl⟩
def d0Sample : DagSample := (0xb95c966b138dc26532198c46330793c2e370787c2e1f2593c0e47098cc161b0986c8647, 16)
def d0Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d0Data : Forest := fun i => decodeNode 1 6 0x3e i
def d0Tags := dagTraceTags d0Mask 16 (dagTagBases d0Stock 0xda316d08b5ce42e6a3f1 0x48212400914a42a4a3d0 16) 5 d0Data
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

def d1Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def d1Goal : Word := 0xa0a0a0a080800000808000008000000
def d1Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [13849, 275987, 538123, 812563, 1091091]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[27, 51, 83, 59, 91, 97, 99, 105, 107, 113, 121, 115, 19, 35, 43, 49, 57, 67, 75, 81, 89, 65, 41, 73], rfl⟩
def d1Sample : DagSample := (0x5269249a486532894c46632198c563b1c8ec4261209844633188cc2653098cc161b0986c321b, 17)
def d1Links : DagLinks := dagLookupLinks 0x119 0x381f 3 1 5 2 1 3
def d1Data : Forest := fun i => decodeNode 1 6 0xc7e i
def d1Tags := dagTraceTags d1Mask 17 (dagTagBases d1Stock 0x1f990cff4199ff0c0e7e7f 0xe8808bb0088ef0c0a5c5e 17) 5 d1Data
def d1States := dagTrace d1Mask d1Stock 5 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNode d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 2 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 5 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 2 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_0 : treeBlock 0 2 d1Check = true := by decide +kernel
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 2 d1States d1Moves d1Links 0) d1Stock 5 = true := d1RootAll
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

def d2Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d2Goal : Word := 0xa0a0a0a0a080a080a0800000a0000000
def d2Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [28213, 277013, 539149, 814615, 1084935]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[55, 31, 29, 61, 71, 77, 87, 101, 117, 93, 79, 103, 23, 53, 69, 85, 45, 47, 15, 13, 39, 21, 7, 37], rfl⟩
def d2Sample : DagSample := (0x1a9944a650b95c5a3d229341e4f2a9d44e371a8f4aa57069348a650787c2e1f2291c0e470b8dc1a1d0a8746a37, 20)
def d2Links : DagLinks := dagLookupLinks 0xb0b0b0b0b0a1a091901801 0x2404120508c383c96198d8ac404329198a080482010001f 8 4 12 4 1 6
def d2Data : Forest := fun i => decodeNode 2 14 0x28f0e192c58d96204ca53144049008407c i
def d2Tags := dagTraceTags d2Mask 20 (dagTagBases d2Stock 0xee730d390933ccf1cac6254f9 0xa520d1801a2c4b14284250d8 20) 6 d2Data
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

def d3Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d3Goal : Word := 0xaa00aa008800800088000000000000
def d3Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [26161, 298563, 550435, 812563, 1084935]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[51, 55, 71, 83, 87, 97, 99, 101, 113, 117, 103, 115, 67, 23, 35, 39, 49, 53, 19, 69, 81, 85, 33, 7], rfl⟩
def d3Sample : DagSample := (0x8a611098486632894c2e572098486532291c26530b8dc4e371a8dc0e47098cc46332191c6233, 17)
def d3Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700634c718030b318598c2b0e132588620399918ca8a63c4314180c880342010001f 9 4 12 4 1 6
def d3Data : Forest := fun i => decodeNode 4 16 0xce31c801863183c38192c16201332132a131e13141019100d1008101f0 i
def d3Tags := dagTraceTags d3Mask 17 (dagTagBases d3Stock 0x1ff12e4768d7b425e477ff 0x16e0240328c6a625e055de 17) 6 d3Data
def d3States := dagTrace d3Mask d3Stock 6 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNode d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 15 d3States d3Moves d3Links d3Sample d3Tags
def d3RootAt (token : Nat) : Bool :=
  let s := rootState d3Stock 6 token
  !dagAllowedRoot d3Witnesses s.2.1 || dagLocal d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) s ||
  dagRef 15 d3States d3Moves d3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3RootAll : treeBlock 0 32 d3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_0 : treeBlock 0 15 d3Check = true := by decide +kernel
theorem d3Roots : dagCheckRoots d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) d3Witnesses (dagRef 15 d3States d3Moves d3Links 0) d3Stock 6 = true := d3RootAll
theorem d3Known : Known d3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Lower : Lower d3Mask d3Stock d3Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d3Autos _ _ _ d3Known _ d3Roots d3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d3Fact : Bound := (d3Mask, d3Stock, 7, d3Goal)

def d4Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def d4Goal : Word := 0xaaaa0000a8880000a8880000a8000000
def d4Stock : List Word := [0x88880000888800008888000088880000, 0xa0a00000a0a00000a0a00000a0a00000, 0xaa000000aa000000aa000000aa000000, 0xaaaa000000000000aaaa000000000000, 0xaaaa0000aaaa00000000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [13849, 277017, 538131, 812563, 1091091]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[27, 29, 51, 55, 61, 83, 87, 93, 113, 117, 121, 31, 19, 23, 53, 57, 85, 89, 81, 25, 49, 21, 17, 19], rfl⟩
def d4Sample : DagSample := (0xaa532a97472792a874b2792894c6a752a9d46a3d1c8ec6271289c42e1f2c9746a370b95c2e370a874723d188cc2653098cc261b0c874321b, 25)
def d4Links : DagLinks := dagLookupLinks 0x142850a1424c88300781 0x1202083183e1c1a4b0ac40431a198a080442010001f 7 3 12 4 1 5
def d4Data : Forest := fun i => decodeNode 3 15 0x4298c3c383258588098d13142022402080f8 i
def d4Tags := dagTraceTags d4Mask 25 (dagTagBases d4Stock 0x1de6a102bf2b43c6631d4e3f8508973d 0x1ba280022e230142210f4e2f0000131c 25) 6 d4Data
def d4States := dagTrace d4Mask d4Stock 6 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNode d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 10 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 6 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 10 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 10 d4Check = true := by decide +kernel
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 10 d4States d4Moves d4Links 0) d4Stock 6 = true := d4RootAll
theorem d4Known : Known d4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Lower : Lower d4Mask d4Stock d4Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d4Autos _ _ _ d4Known _ d4Roots d4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d4Fact : Bound := (d4Mask, d4Stock, 7, d4Goal)

def d5Mask : Word := 0xaaaaaaaa00000000aaaaaaaa
def d5Goal : Word := 0xa888a08000000000a8000000
def d5Stock : List Word := [0x888888880000000088888888, 0xa0a0a0a000000000a0a0a0a0, 0xaa00aa0000000000aa00aa00, 0xaaaa000000000000aaaa0000, 0xaaaaaaaa0000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [13849, 277017, 538131, 800267, 1084935]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[27, 29, 71, 77, 83, 79, 31, 87, 91, 93, 95, 27, 13, 15, 19, 23, 25, 67, 69, 75, 85, 89, 73, 7], rfl⟩
def d5Sample : DagSample := (0x994c865322934964f2a95c1e4f0787c2e1f24934a253069341a1d0a87486472291c0e470586c261b0c874321b, 20)
def d5Links : DagLinks := dagLookupLinks 0x30c30c30341 0x5c38492c362023141008001f 6 3 12 3 1 5
def d5Data : Forest := fun i => decodeNode 1 13 0x30e325962098a402203e i
def d5Tags := dagTraceTags d5Mask 20 (dagTagBases d5Stock 0xfce70cb58f37b8f3fbf2df47d 0x78c608948716b0b2f3b0d705c 20) 6 d5Data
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

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaaaaa888a080a8880000a8000000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [13849, 277017, 538131, 800267, 1074707, 1347079]
def c1Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact]
def c1Chart : Option RowChart := some ⟨[27, 29, 51, 55, 61, 71, 77, 83, 31, 79, 59, 87, 19, 23, 53, 57, 67, 69, 75, 85, 89, 47, 49, 13], rfl⟩
def c1Sample : DagSample := (0x178ccb2610291c62712c94caa1d0b874a2712a974b25d149a48a650b95c46632c86c966b2894c42612194c9269229348a470994c8663118cc6a3d24934723b0793c82610787c2e1f2191c6a37069342e37068742a1d1c8f462330391c26330586c261b0c874321b, 46)
def c1Links : DagLinks := dagLookupLinks 0xf203c80f203c80f187c60f107c40f103c21f083c20f007c00ef87be0ef07ba1ee07b42ec0bb00ec03ae1eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83aa2ea83aa0e893a20e883a01e803a00e7879e0e7839e0e783964e507940e503921e483920e483920e483901e4038c2e3038c0e3038c0e20b842e103821df8b764dd07740dd03740dd03740dd03740dd03740dd03740dd03740dd03740dd03740dd03740dd03740dd03721dc83720dc83720dc836e2db83664d983660d983660d983660d7935e0d593560d507521d38b4c1d3034c0d0973e2cf833a2ce833a0cd8b360cd07340cd032c4cb03244c9031c4c7031c0c6871a0c6831a0c6831a0c6831a0c683181c603180c603104c403084c203004c003000be12f80bd86f60bd82f60bd82f41bc86f01bc02ee1bb82ee0bb06ec0b5aed60b582d41b502d40b502d40b502d21b482cc3b20ac80b186c41b102c21ae92ba0ad8ab60ac8ab20ac06b00aa12a80a90aa02a7869c1a702925a292824a0827669d066c49b026c09b026c09a866a09a826819a026809a026809a0266199826609982660998266097925e0959256093924c1930244491024408f123a18e823a0873df7378a9c306c259105c4156d4dc120b4420f10389cc4f2d9c8971c305e9122c2af00d0001 0x4580208b0c911519222801044c6308900911218c222010448c608800411119b22032a43004c878c910b01821e62643866a8500990d0092183284146508598950a18d212041420022848ca10819420e3184186308280c10731ea0801a418c628180690418c20a93c40c6308219090331b202011408020808c910031e1c63323fc0507f3d10f761c1e692c304c407f3d10f661c1e492c300c407f3d10f561c1e292c2fcc407e9920fc3241c403134403a7d9920fd7a21f8c383ed2587c18d8be0041c23323400507d2520f90241c003133c03a7c0d20f77a21ecc383c12585e9880f77a21eac383bd2585e1880f67a21eac383b92585d9880f400e1bc0253cde887930e0f04961746203cde8878b0e0ef4961726203c9e8878b0e0ee4961706203c1e8877b0e0ee49616e6203b4090760cd0eb19a1d43343946506e00c8ec7a21d6c383a925874989ce83101ce31b398634728c50dd0139b6026308010721900e31aa1c4c543846a8638ca0e062418c32837c0386f1938dd19a1b832a36c6506d0134d700e9b43483580386c8100d80141aa01c35c694620ca8d60271aa02a3518786698c0d361e19863032cc606818a0d47a21a6c383492586718d8c818a1a2949340c90650c60c701319e93d338c48648c60c601319af4433187065a4b0ca32119263631404c6424c0c732718c642314648620044c301518603230865060bd10c061c17a92c2e8c4060bd10bf61c17892c2e4c40603d10bf61c17692c2e0c405f0d20bd7a2178c382ed2585b9880ba7a2172c382e12585b9880b61a4152f4d299e885231249f61c13494d229258421924763100da34d19c692118c50b50211680322cc054590038a57a213cc3824928644a4b07c3198ea6201706862b0ccc4219586c31b0b862a110c50b10219600332bc05657006cad00995800f2ac012554940a97a2150949275258489934883100e831429c0922a809c2100414cf45295e8851b0fc9c61c13294321d2584198fc7b3198e66201b0686330cfc5419988232b0d4636168c542018a14925028de88512508a1496140629218c40390c504801283e00827de8a4f3d109d621938c3825d28646a4dc8549610463f1c4c40350d0c6519f8b23371006561a0c6c2c18a83c31426e4a04d3d1091626932c382612924ba4b08c31b12c34b2546944a0d208119f8e031424c09229809c3c00e83a00824a4a048bd38907a511ef4423927a46a4b08c32710034b1bc6284580f45201387601d070010453d14897a2110c4321d8704324fc854960fe63f1e8c4e371880691a18c833f16066e288c9c3318d85631506c628424940837a2104c3820529e40250c7f4960fc3421f46542800cc3a0158340081f24a03dbd107a4960f234e1e06843b8ca84f0188320081d9e8a3abd10746218e6c381c927e38a4b0703218de6371b8c40340d0c6319f8ae33713864e1c0c7c2a18a8303141b5e883630e06b4a48d492c1a4c40340c506201f0cf250199e8832b0e0644960c662018869c268ccc4c1990523141840842400c8600150be0291780502e80205c9280b6f4a16927a2ca4b0583100ae31412c04c2b4940557a78a8f4414d29e29250c514960a064b13cc622718804d1a589834a12c6841b8ca83218d05031412809e2481384802508e0421180562280a84400e88600810a4a020bd104061c07e94a0f92641ea4c03c3270766420e86961c8c903818a06e0320da4a01abd103461c06692c0c8664138c50310270600420bc0541749402d7a2058c380ad258151880291a505033209c6341301382502104802a08de8a113d1021621840c3807d27e0f24b01d32183863706cc400d0cfc1919383031405c0860b00dc1500f828f4504de8809310c1161c02093f03d25807190c0d31b81862002c67e050c9c0918a01004301c07e0300dc0501380801f00c01e0100240100400003f 14 5 13 9 1 7
def c1Data : Forest := fun i => decodeNode 9 22 0x649111924380210b18c424c610419b40c6550331339c66ae700939c650e4312b70634dc19436c650d831eb2cc62ca49e31cc84c631b318020c6192314c78ae0142a1e889d7a225587095496255290920242486908d7a2221e888661c218038837a21d1e887261c1c9e886f61c1bd2586f0241b5e885f61c17d2585f31397cc405f18d97c6345f18a17cc805c1aa1598a8541aa1518905300e144c9c5019a1386544d1941346904b020124050491a511409c45015115e883e61c0f92583e4a48f4c903d49e8f0c483c7a20e98703a4960e8c843a31b0e9260393270e0c84381920e0022380190c06502a7a2085e881f61c07c6901e7a20718701c496071e881961c06525819310064690180210540641501505401c15021850066140158500361400985001e140048524a0137a204d2921302484de8a127a204a4a0117a204528411496044c52117a2841e88106218418701092803de880f61c03d2920f49603c6960f1a503c6900f02483e4a00e7a7039e940e7a203927a0e496038c9c0e01e839e8a0d7a20358860d61c03527e0d4960364a00c7a20318700c4a78312860c4960306840c1950324a00b7a202d2580b1a702c6840b19502de8a0a7a20298860a61c02927e0a496028c860a31b828c400a7a2025870094a48252580931002462809928021e880861c0212580831002069c0802102005408014820050080040224a0077a501d27a0749601cc400718a01e4a0067a7819e88064a781928606496018c9606318818c40061a5818694061a101809e06027018094060210180560601501803a0600401a4a0057a2015870054a501526405498014c9c0532101469605192014628050190164a0047a20118700449601066404027010084040150124a0037a200d8700349600cc40031a500c6640318d00c09c0302100c054037a2809e88026218098700249f80925802321808c6e0231000867e021938086280202180806e0200f809e8a017a20058860161c00527e01496004c860131b804c400119f80464e0118a0040860101f80406e0101380403e010078040120100400407e00 i
def c1Tags := dagTraceTags c1Mask 46 (dagTagBases c1Stock 0x79fdff2ca08344d547514d09fcaa2d35f7c1b8c61ecb8f26d80c6bfe8aa03e9e6f47d 0x4dd3bd248002409103410c05fca8251575f218c40e8a8ba6980c4b7c8208348e2e43c 46) 9 c1Data
def c1States := dagTrace c1Mask c1Stock 9 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNode c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 279 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 9 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 279 c1States c1Moves c1Links 0 token s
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
theorem c1Blk_256 : treeBlock 256 23 c1Check = true := by decide +kernel
theorem c1Mrg_0_0 : treeBlock 0 64 c1Check = true := @treeBlock_merge 0 32 32 c1Check c1Blk_0 c1Blk_32
theorem c1Mrg_0_64 : treeBlock 64 64 c1Check = true := @treeBlock_merge 64 32 32 c1Check c1Blk_64 c1Blk_96
theorem c1Mrg_0_128 : treeBlock 128 64 c1Check = true := @treeBlock_merge 128 32 32 c1Check c1Blk_128 c1Blk_160
theorem c1Mrg_0_192 : treeBlock 192 64 c1Check = true := @treeBlock_merge 192 32 32 c1Check c1Blk_192 c1Blk_224
theorem c1Mrg_1_0 : treeBlock 0 128 c1Check = true := @treeBlock_merge 0 64 64 c1Check c1Mrg_0_0 c1Mrg_0_64
theorem c1Mrg_1_128 : treeBlock 128 128 c1Check = true := @treeBlock_merge 128 64 64 c1Check c1Mrg_0_128 c1Mrg_0_192
theorem c1Mrg_2_0 : treeBlock 0 256 c1Check = true := @treeBlock_merge 0 128 128 c1Check c1Mrg_1_0 c1Mrg_1_128
theorem c1Mrg_3_0 : treeBlock 0 279 c1Check = true := @treeBlock_merge 0 256 23 c1Check c1Mrg_2_0 c1Blk_256
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 279 c1States c1Moves c1Links 0) c1Stock 9 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Mrg_3_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 10, c1Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333333300020003000000030000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [39500, 276504, 538644, 800780, 1097792, 1350157]
def c2Cuts : List Bound := []
def c2Chart : Option RowChart := some ⟨[77, 29, 60, 61, 28, 92, 93, 96, 97, 100, 101, 104, 76, 44, 45, 52, 53, 56, 57, 69, 73, 13, 84, 85], rfl⟩
def c2Sample : DagSample := (0x4864229945a3d1a8f4723d109848864160f0683c1c0f04060209841a1d0a874321d06934806006070281c0c070984d, 21)
def c2Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c2Data : Forest := fun i => decodeNode 1 2 0x0 i
def c2Tags := dagTraceTags c2Mask 21 (dagTagBases c2Stock 0x318c63ffe1039ce71ce7bfef3def83e1 0x1084237bc0018c6314a5afce35af83e0 21) 5 c2Data
def c2States := dagTrace c2Mask c2Stock 5 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNode c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 0 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 5 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 0 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
theorem c2Blk_0 : treeBlock 0 0 c2Check = true := rfl
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 0 c2States c2Moves c2Links 0) c2Stock 5 = true := c2RootAll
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

def d6Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def d6Goal : Word := 0xc0c0c0c080800000c0c000008000000
def d6Stock : List Word := [0x8080808080808080808080808080808, 0xc000c000c000c000c000c000c000c00, 0xc0c00000c0c00000c0c00000c0c0000, 0xc0c0c0c000000000c0c0c0c00000000, 0xc0c0c0c0c0c0c0c0000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [13850, 275987, 538123, 812050, 1091091]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[27, 83, 51, 58, 50, 91, 98, 99, 106, 107, 59, 114, 19, 26, 34, 35, 42, 43, 67, 75, 82, 90, 74, 18], rfl⟩
def d6Sample : DagSample := (0x961b151a88462150e846630d0e846332d16c4462098cc44322914c2653090c8161b0986c341b, 17)
def d6Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d6Data : Forest := fun i => decodeNode 1 6 0x3e i
def d6Tags := dagTraceTags d6Mask 17 (dagTagBases d6Stock 0xd3307ee44bbff540f16b7 0x142205aa002aef540b1496 17) 5 d6Data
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

def d7Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc
def d7Goal : Word := 0xcc00cc0088008000cc000000000000
def d7Stock : List Word := [0x880088008800880088008800880088, 0xc000c000c000c000c000c000c000c0, 0xcc000000cc000000cc000000cc0000, 0xcc00cc0000000000cc00cc00000000, 0xcc00cc00cc00cc0000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [36422, 298563, 549922, 812050, 1084935]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[71, 83, 54, 55, 50, 51, 87, 98, 99, 102, 103, 114, 67, 23, 34, 35, 38, 39, 19, 70, 82, 86, 22, 18], rfl⟩
def d7Sample : DagSample := (0x8653111882e37138dc2e570b0d84c362b15c2653098cc46332914c0e47090c844322191c8c47, 17)
def d7Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d7Data : Forest := fun i => decodeNode 1 6 0x3e i
def d7Tags := dagTraceTags d7Mask 17 (dagTagBases d7Stock 0x1933376665ffb0fc2773f3 0x10223522216ea0fc2371d2 17) 5 d7Data
def d7States := dagTrace d7Mask d7Stock 5 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNode d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 1 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 5 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 1 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 1 d7Check = true := by decide +kernel
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 1 d7States d7Moves d7Links 0) d7Stock 5 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d7Autos _ _ _ d7Known _ d7Roots d7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d7Fact : Bound := (d7Mask, d7Stock, 6, d7Goal)

def d8Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def d8Goal : Word := 0xcc00cc00c8008000cc000000c8000000
def d8Stock : List Word := [0x88008800880088008800880088008800, 0xc000c000c000c000c000c000c000c000, 0xcc000000cc000000cc000000cc000000, 0xcc00cc0000000000cc00cc0000000000, 0xcc00cc00cc00cc000000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [13850, 277530, 538123, 816154, 1089039]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[79, 30, 58, 27, 91, 94, 106, 107, 110, 62, 63, 31, 26, 75, 78, 90, 46, 47, 15, 42, 43, 11, 14, 74], rfl⟩
def d8Sample : DagSample := (0x2596c9c1e171b89c6e150e8566b259ac1e1f2d178b45b151a8946a07078964f2713c1e4f0d0e8161b0d078341b, 20)
def d8Links : DagLinks := dagLookupLinks 0xb0b0b0b0b0a1a091901801 0x2407120388c383c96198d4ac40432a198a080a82010001f 8 4 12 4 1 6
def d8Data : Forest := fun i => decodeNode 2 14 0x1cf0e192c58d56204ca931440a9008407c i
def d8Tags := dagTraceTags d8Mask 20 (dagTagBases d8Stock 0xb6f703e308c9c8f718f287475 0xd2d602c20000c0b710b087054 20) 6 d8Data
def d8States := dagTrace d8Mask d8Stock 6 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNode d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 10 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 6 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 10 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 10 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 10 d8States d8Moves d8Links 0) d8Stock 6 = true := d8RootAll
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

def d9Mask : Word := 0xcccccccc00000000cccccccc
def d9Goal : Word := 0xc888808000000000c8000000
def d9Stock : List Word := [0x888888880000000088888888, 0xc0c0c0c000000000c0c0c0c0, 0xcc00cc0000000000cc00cc00, 0xcccc000000000000cccc0000, 0xcccccccc0000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [13850, 277530, 538131, 800267, 1084935]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[27, 30, 71, 79, 83, 94, 87, 91, 31, 95, 27, 30, 15, 19, 23, 26, 67, 75, 78, 86, 90, 70, 22, 14], rfl⟩
def d9Sample : DagSample := (0xb95c86532b178b45e2914c26530787c2e1f2593c9c4f0793c1c1e0b07886472311c0e470586c261b0d078341b, 20)
def d9Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d9Data : Forest := fun i => decodeNode 1 6 0x3e i
def d9Tags := dagTraceTags d9Mask 20 (dagTagBases d9Stock 0xfce70ff18f33f8fb3ff2cfe7d 0x78c60bd08712f0ba37b0c7a5c 20) 5 d9Data
def d9States := dagTrace d9Mask d9Stock 5 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNode d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 1 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 5 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 1 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_0 : treeBlock 0 1 d9Check = true := by decide +kernel
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 1 d9States d9Moves d9Links 0) d9Stock 5 = true := d9RootAll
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

def d10Mask : Word := 0xcccccccccccccccc0000000000000000
def d10Goal : Word := 0xccccccccc88880800000000000000000
def d10Stock : List Word := [0x88888888888888880000000000000000, 0xc0c0c0c0c0c0c0c00000000000000000, 0xcc00cc00cc00cc000000000000000000, 0xcccc0000cccc00000000000000000000, 0xcccccccc000000000000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [36422, 298563, 572502, 828995, 1098818]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[94, 79, 83, 91, 71, 87, 98, 99, 102, 106, 107, 110, 67, 75, 78, 86, 90, 70, 82, 74, 66, 67, 75, 78], rfl⟩
def d10Sample : DagSample := (0x29188946a2b15c8c6627178b45e2914c86632596c964f2713c84622194cac5e2191c8c47, 16)
def d10Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d10Data : Forest := fun i => decodeNode 1 6 0x3e i
def d10Tags := dagTraceTags d10Mask 16 (dagTagBases d10Stock 0xd1102e8c4ce43c6723eb 0xa6044ce0382501ca 16) 5 d10Data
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

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccccccc8888080cccc0000c8000000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [13850, 277530, 538131, 800267, 1074194, 1347079]
def c3Cuts : List Bound := [d0Fact, d6Fact, d7Fact, d8Fact, d9Fact, d10Fact]
def c3Chart : Option RowChart := some ⟨[27, 30, 71, 79, 83, 94, 55, 58, 31, 50, 51, 87, 19, 23, 26, 67, 75, 78, 86, 90, 39, 42, 43, 46], rfl⟩
def c3Sample : DagSample := (0x9c622b11ca4720d0e84e372198c86532118844620b95c2e37110c8ac5e2d178a4530994c2c360787c2e1f2593c9c4f0793c2633070782c1e2191c8c470391c24320586c261b0d078341b, 33)
def c3Links : DagLinks := dagLookupLinks 0xc4188310620c4188310611c21807005f1be17c2f85f0be174ae85d0ba1706e05b1b616c2d85b0b43682d0591b21606b8d61aa3542a8505a0140280500a014028049788b10218c2178cca9902c6544919111e42ee41c0f801 0x1f00c3e3187a038f0ca1d0143c3286a022ec0a1d1943901c70080d8071c1a0396267066cdcc65b01f3500e69e88cb0e184992c6424cc4084d08b18a34f4463870be4c92b10153146607aba4c197a231c3854c6c91881019b1431461e88bf0e174962d6365266c8cc51101f9f0363a04e4c02167a22bc3854c40a4c68e00d92008500629c0c137a225c38492588d898f19b11314452646ccc90fa2206203e63478020ec991c6423669468108c80f1801d2e0385bd10ae1c1492c26c4c48cd8898a100361fe883b0e06c9f8c9371725a2a4b04b13083370e66c18cac298a0403f0606c0809c08040003f 11 4 12 6 1 6
def c3Data : Forest := fun i => decodeNode 6 18 0xc63601cd0ca2a0288cca2062660cd98319600f9800e63d10f03d37d10bc382fd10ac382a4b0a6362bd108c3821880831a200c470301fd106c381a4b066261a4c85f4411880431a1002049320d908334a0c108301e0c074301c0fd102c380a4b0262608cd82314080d82f44070e0193f064dc192d064b0162604cdc133604cac1314040fc10360409c1008040fc0 i
def c3Tags := dagTraceTags c3Mask 33 (dagTagBases c3Stock 0x39f3c71c17b6104103a7fe38f88063ec3d21b3f7c49cc6fced 0x39c38618011200000706fa28bc8022e82f21a3b6c01cc2ecac 33) 8 c3Data
def c3States := dagTrace c3Mask c3Stock 8 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNode c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 63 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 8 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 63 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_0 : treeBlock 0 32 c3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_32 : treeBlock 32 31 c3Check = true := by decide +kernel
theorem c3Mrg_0_0 : treeBlock 0 63 c3Check = true := @treeBlock_merge 0 32 31 c3Check c3Blk_0 c3Blk_32
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 63 c3States c3Moves c3Links 0) c3Stock 8 = true := c3RootAll
theorem c3Known : Known c3Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d10Lower) d9Lower) d8Lower) d7Lower) d6Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c3Autos _ _ _ c3Known _ c3Roots c3Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c3Fact : Bound := (c3Mask, c3Stock, 9, c3Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def c4Goal : Word := 0xf0f0f0f080800000c0c000008000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [13850, 275993, 538131, 800267, 1074194, 1353235]
def c4Cuts : List Bound := []
def c4Chart : Option RowChart := some ⟨[27, 83, 51, 58, 50, 91, 59, 96, 97, 98, 99, 104, 19, 26, 34, 35, 42, 43, 48, 49, 56, 57, 67, 75], rfl⟩
def c4Sample : DagSample := (0x2586c5060111888060150e8703a10984343a118cc62332d16c4060098cc4432180c8a4530994c24320586c261b0c86c341b, 22)
def c4Links : DagLinks := dagLookupLinks 0x119 0xe4803f 3 1 10 2 1 3
def c4Data : Forest := fun i => decodeNode 1 11 0x32487e i
def c4Tags := dagTraceTags c4Mask 22 (dagTagBases c4Stock 0x723181ff7908deffe3480fadeffe0ba6f 0x902101bb580056bdf3480ba9adf60b22e 22) 6 c4Data
def c4States := dagTrace c4Mask c4Stock 6 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNode c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 2 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 6 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 2 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_0 : treeBlock 0 2 c4Check = true := by decide +kernel
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 2 c4States c4Moves c4Links 0) c4Stock 6 = true := c4RootAll
theorem c4Known : Known c4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c4Fact : Bound := (c4Mask, c4Stock, 7, c4Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0f0f080a080f0c00000f0000000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [36422, 289844, 538644, 800780, 1076246, 1347079]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[54, 55, 71, 77, 87, 29, 60, 61, 30, 31, 79, 28, 23, 52, 53, 69, 76, 78, 85, 86, 46, 47, 15, 22], rfl⟩
def c5Sample : DagSample := (0xac1d26170683c261b06a1d229344c36170d848640b95c8a650787c2e1f2a95cac570793c8864070782c1e2291c9c4f069342e37068742a1d1a8dc984d0391c2c3606070281c1a0d88c47, 33)
def c5Links : DagLinks := dagLookupLinks 0x360d8360d8360d4741cc730c8711c4301b8ad1b06c0b02c0a4e7294a509425094250906137c9f07858660171549234090007c01 0x13808270284ec6098c71298e240244cc60800a1299a2462446c6c88ca508092293c40020870f100141f31c3d27868c70981a1d6403265070090db129a3363264c580f8901b1801a2e06858c78a81494c3c266524804888201001c1fe883b0e06c960c63f16c6e2989c4b100831f0e63c18c50281f8403e0606c0806c08040003f 10 4 12 6 1 6
def c5Data : Forest := fun i => decodeNode 6 18 0x630858c1b334698919636564f14c3c4c0a1331c364f0c6402c090962520cd8832620068803418c785029170f043291004840400c0703f44070e0192c058fc16370589c162004c7c131e04c50103f040f810360406c1008040fc0 i
def c5Tags := dagTraceTags c5Mask 33 (dagTagBases c5Stock 0x1539e70c267410492eb5e63cf7e0cb6d300d7de96718fe3fe1 0x3509a608257000082a84e22cb2888a69220d6da86218fa2fa0 33) 7 c5Data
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

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c6Goal : Word := 0xff00ff0088008000cc000000000000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [36422, 287792, 560707, 812066, 1074194, 1347079]
def c6Cuts : List Bound := []
def c6Chart : Option RowChart := some ⟨[71, 83, 54, 55, 50, 51, 87, 96, 97, 98, 99, 100, 67, 23, 34, 35, 38, 39, 48, 49, 52, 53, 19, 69], rfl⟩
def c6Sample : DagSample := (0x22180a253209808653201808a47101802e37138dc6a370b95c2c36130d868362b15c2653098cc4633188cca4530391c2432110c88647180c88c47, 26)
def c6Links : DagLinks := dagLookupLinks 0x1a0c8e432190c86432190c86430380b15828531984c2251080c003e01 0x5cc61662854c9140244d89100184d8912c3c440c103243fd10ec38364b0c63e2d8d8a62a2588083251cc646314140f840360c064200e04020003f 9 4 12 5 1 6
def c6Data : Forest := fun i => decodeNode 5 17 0x318bb1434c916048b624461e140c0a6483f440e1c064b02c7c16360b1505880264a1319098a040f8206c1019080704020207e0 i
def c6Tags := dagTraceTags c6Mask 26 (dagTagBases c6Stock 0xfe23196af739a51fff6817f82555ffffd578fe5 0xfc021140b318a4177b4a17f82111bbdf5d787a4 26) 7 c6Data
def c6States := dagTrace c6Mask c6Stock 7 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNode c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 24 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 7 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 24 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_0 : treeBlock 0 24 c6Check = true := by decide +kernel
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 24 c6States c6Moves c6Links 0) c6Stock 7 = true := c6RootAll
theorem c6Known : Known c6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c6Autos _ _ _ c6Known _ c6Roots c6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c6Fact : Bound := (c6Mask, c6Stock, 8, c6Goal)

def c7Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def c7Goal : Word := 0xff00ff00f800a000fc000000f8000000
def c7Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [13850, 275993, 538648, 800267, 1078298, 1350157]
def c7Cuts : List Bound := []
def c7Chart : Option RowChart := some ⟨[27, 58, 77, 79, 91, 59, 60, 61, 29, 30, 28, 92, 26, 56, 57, 75, 76, 78, 89, 90, 46, 47, 15, 25], rfl⟩
def c7Sample : DagSample := (0x25934b2682596c70782586c543a261b0924d149a4946a07078703c2c96cb45b141a0926906874341e1c8ec9c4f0793c906806070321d1c0e8984d06934343a0586c301c0c86c341b, 32)
def c7Links : DagLinks := dagLookupLinks 0x1108844221108840600f170b81c0e068b403801 0xf3303d894e62434100cf442f0e0a92c2589c86201cc98631e14c5040360c09c201b04020003f 9 4 12 5 1 6
def c7Data : Forest := fun i => decodeNode 4 16 0x625862470403f441c38192c162716201326131e131410361027101b1008103f0 i
def c7Tags := dagTraceTags c7Mask 32 (dagTagBases c7Stock 0xf3cf1c6056d324903c3ce39f8330db642c6c789ba98db96b 0xeb4d144014922080501c619702209a60ac645819e989a92a 32) 7 c7Data
def c7States := dagTrace c7Mask c7Stock 7 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNode c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 16 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 7 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 16 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_0 : treeBlock 0 16 c7Check = true := by decide +kernel
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 16 c7States c7Moves c7Links 0) c7Stock 7 = true := c7RootAll
theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c7Autos _ _ _ c7Known _ c7Roots c7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c7Fact : Bound := (c7Mask, c7Stock, 8, c7Goal)

def c8Mask : Word := 0xffff0000ffff0000ffff0000ffff0000
def c8Goal : Word := 0xffff0000f8880000fccc0000f8000000
def c8Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xcccc0000cccc0000cccc0000cccc0000, 0xf0f00000f0f00000f0f00000f0f00000, 0xff000000ff000000ff000000ff000000, 0xffff000000000000ffff000000000000, 0xffff0000ffff00000000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [13850, 275993, 538648, 800275, 1074194, 1353235]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[27, 83, 87, 30, 50, 51, 54, 55, 58, 60, 61, 28, 19, 23, 26, 52, 53, 56, 57, 85, 86, 89, 90, 81], rfl⟩
def c8Sample : DagSample := (0xb86c72702c9c0a85c1c1e0ac1e1a0f0343a0d0c8b05c2894ca070189c42e370b078703c1a0d8b45b181c02c360a874341e188ccac570b95c26330a070321d180c8a4530994c24320986c301c0c86c341b, 36)
def c8Links : DagLinks := dagLookupLinks 0x350d4350d4350d4341cc730cc330c8711c4310c06e2b46c1ac6a1a0a809c6619465094232886208818a60162581424c5214090007c01 0x29010506309d891381e2631c4c6689404128082434048c488c0c1198d2201142c4880070fb121d6243c09071890eca11c93636c82698d4b9929931e2a06c4c094c00f1100e2f26058d30a98d1403027260480a08b131001d1fe883b0e06ca18c937172582989c4b13086200e64e18c50281b040270601e0803808040003f 10 4 12 6 1 6
def c8Data : Forest := fun i => decodeNode 6 18 0x1090c62303c78cd1a01065891731a5404556244c071262444120e9422a4d8a641298d4a31e28078a93020d30831a180c06930140a046260c0743f44070e01943064dc192c0589c162605880132704c5010360409c100f040381008040fc0 i
def c8Tags := dagTraceTags c8Mask 36 (dagTagBases c8Stock 0x7878618606b9db24909f434c30f16479db0485a6d7cfb802c4bd6b 0x3470410404a09a208069c144107960699a00858655c79e02c0ad2a 36) 7 c8Data
def c8States := dagTrace c8Mask c8Stock 7 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNode c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 42 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 7 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 42 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 32 c8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_32 : treeBlock 32 10 c8Check = true := by decide +kernel
theorem c8Mrg_0_0 : treeBlock 0 42 c8Check = true := @treeBlock_merge 0 32 10 c8Check c8Blk_0 c8Blk_32
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 42 c8States c8Moves c8Links 0) c8Stock 7 = true := c8RootAll
theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c8Fact : Bound := (c8Mask, c8Stock, 8, c8Goal)

def d11Mask : Word := 0xff00ff0000000000ff00ff00
def d11Goal : Word := 0xf800a00000000000f8000000
def d11Stock : List Word := [0xaa00aa0000000000aa00aa00, 0xcc00cc0000000000cc00cc00, 0xf000f00000000000f000f000, 0xff00000000000000ff000000, 0xff00ff000000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [13850, 275993, 538648, 800267, 1088013]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[27, 77, 79, 91, 28, 29, 30, 92, 94, 93, 31, 95, 13, 15, 25, 26, 75, 76, 78, 89, 90, 12, 24, 11], rfl⟩
def d11Sample : DagSample := (0x961b07078924d2d16c1a1d0d0789c4f0793c181c0c874b25b261341a4d0586c301c0c86c341b, 17)
def d11Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d11Data : Forest := fun i => decodeNode 1 6 0x3e i
def d11Tags := dagTraceTags d11Mask 17 (dagTagBases d11Stock 0x6670dce7b7ed35c9776fb 0x164601463a5cc35c1352da 17) 5 d11Data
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

def d12Mask : Word := 0xffffffff0000000000000000
def d12Goal : Word := 0xf888a0800000000000000000
def d12Stock : List Word := [0xaaaaaaaa0000000000000000, 0xcccccccc0000000000000000, 0xf0f0f0f00000000000000000, 0xff00ff000000000000000000, 0xffff00000000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [36422, 298565, 560707, 825925, 1091139]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[71, 77, 83, 91, 92, 94, 87, 93, 79, 95, 71, 77, 67, 69, 75, 76, 78, 85, 86, 89, 90, 84, 73, 70], rfl⟩
def d12Sample : DagSample := (0x27178ac5e2c170b25b2914c985c2a974964f2a95c9c4f2596ca85c24934a2532613486532293486472291c8c47, 20)
def d12Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d12Data : Forest := fun i => decodeNode 1 6 0x3e i
def d12Tags := dagTraceTags d12Mask 20 (dagTagBases d12Stock 0xfeb50f77a8e7dafd9e571beff 0x7a940b56a0c6d2bc961513ade 20) 5 d12Data
def d12States := dagTrace d12Mask d12Stock 5 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNode d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 1 d12States d12Moves d12Links d12Sample d12Tags
def d12RootAt (token : Nat) : Bool :=
  let s := rootState d12Stock 5 token
  !dagAllowedRoot d12Witnesses s.2.1 || dagLocal d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) s ||
  dagRef 1 d12States d12Moves d12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12RootAll : treeBlock 0 32 d12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Blk_0 : treeBlock 0 1 d12Check = true := by decide +kernel
theorem d12Roots : dagCheckRoots d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) d12Witnesses (dagRef 1 d12States d12Moves d12Links 0) d12Stock 5 = true := d12RootAll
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

def c9Mask : Word := 0xffffffff00000000ffffffff
def c9Goal : Word := 0xf888a08000000000f8000000
def c9Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa, 0xcccccccc00000000cccccccc, 0xf0f0f0f000000000f0f0f0f0, 0xff00ff0000000000ff00ff00, 0xffff000000000000ffff0000, 0xffffffff0000000000000000]
def c9Witnesses := unpackWitnesses c9Stock [13850, 275993, 538648, 800275, 1062411, 1347079]
def c9Cuts : List Bound := [d5Fact, d9Fact, d11Fact, d12Fact]
def c9Chart : Option RowChart := some ⟨[27, 71, 77, 83, 28, 29, 79, 30, 87, 91, 92, 94, 13, 15, 19, 23, 25, 26, 67, 69, 75, 76, 78, 85], rfl⟩
def c9Sample : DagSample := (0x2c170924d261701e1b2194c8a4d0994c1c1e0b07886472a95c9c4f0793c1a1d0a874341e2894c984d06934181c0a070321d2291c8c470391c161b0986c301c0c86c341b, 30)
def c9Links : DagLinks := dagLookupLinks 0x1682d05a0b41682d05a0b41682d05a0b41682d05a0a49482904a494120602400708e01b0b605c8b81702e05c099019001 0x21f4441870664b0b31021f443f870624b0ab101a63141e887f0e0bc96146203de90764f0e19e1b03c3587c67d10c61c1792c26c405bd10ae1c1492c26c404bd108e1f90c391f8703a4fc6c998c92c16c7e298dc4b19886270ec4219880299f843330664e08c6c098a0003f 11 5 12 6 1 7
def c9Data : Forest := fun i => decodeNode 5 17 0x3d121e88dc386fa42e4f16678b03c5e1f27d10f870792c3fa20b0e05258262017a2070fc38721c380c9f864cc3258163f0b1b858cc2c4e16210b1004cfc26661327098d84c50207e0 i
def c9Tags := dagTraceTags c9Mask 30 (dagTagBases c9Stock 0xee78e382ee9e71ff59f7c7f97fdfe41bf983ed79fb9fb 0xec70c3020a8e30ff11d745cd6f9ee01bd901e579ba9ba 30) 8 c9Data
def c9States := dagTrace c9Mask c9Stock 8 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNode c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 34 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 8 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 34 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 32 c9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_32 : treeBlock 32 2 c9Check = true := by decide +kernel
theorem c9Mrg_0_0 : treeBlock 0 34 c9Check = true := @treeBlock_merge 0 32 2 c9Check c9Blk_0 c9Blk_32
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 34 c9States c9Moves c9Links 0) c9Stock 8 = true := c9RootAll
theorem c9Known : Known c9Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d12Lower) d11Lower) d9Lower) d5Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c9Autos _ _ _ c9Known _ c9Roots c9Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def c9Fact : Bound := (c9Mask, c9Stock, 9, c9Goal)

def c10Mask : Word := 0xffffffffffffffff
def c10Goal : Word := 0xfccc0000f8000000
def c10Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def c10Witnesses := unpackWitnesses c10Stock [13850, 275993, 538648, 800275, 1062411, 1336338]
def c10Cuts : List Bound := []
def c10Chart : Option RowChart := some ⟨[27, 28, 29, 30, 50, 51, 54, 55, 58, 60, 61, 31, 26, 22, 23, 25, 19, 52, 53, 56, 57, 12, 13, 24], rfl⟩
def c10Sample : DagSample := (0x2e37070782c1e1c0f068360b0d81a1d0a874341e188cc263306070281c0c8746032090c8161b0986c301c0c86c341b, 21)
def c10Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c10Data : Forest := fun i => decodeNode 1 2 0x0 i
def c10Tags := dagTraceTags c10Mask 21 (dagTagBases c10Stock 0x2718c1fffff739cfffce13b38f706c9b 0x610817bdef5294bf78c039287306c9a 21) 5 c10Data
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

def c11Mask : Word := 0xffffffffffffffff0000000000000000
def c11Goal : Word := 0xfffffffff888a0800000000000000000
def c11Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c11Witnesses := unpackWitnesses c11Stock [36422, 298565, 560707, 825925, 1091139, 1359936]
def c11Cuts : List Bound := []
def c11Chart : Option RowChart := some ⟨[71, 77, 83, 91, 92, 94, 87, 93, 79, 96, 97, 98, 67, 69, 75, 76, 78, 85, 86, 89, 90, 84, 73, 70], rfl⟩
def c11Sample : DagSample := (0xa0602418088602198c9c5e2b178b05c2c96ca45321188985c2a974964f2a95c9c4f20984965b2a170924d2894c984d2018086532293486472291c8c47, 27)
def c11Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def c11Data : Forest := fun i => decodeNode 1 7 0x7e i
def c11Tags := dagTraceTags c11Mask 27 (dagTagBases c11Stock 0x3c1041007da6900f3ae901c7cd3c773a4b88cfddf 0x43ca2804b2aa80586c92c732a0a888ed9e 27) 6 c11Data
def c11States := dagTrace c11Mask c11Stock 6 c11Data
def c11MoveCert : List (DagMoveRecord 128) := []
def c11Moves := dagMoves c11MoveCert
theorem c11Autos : DagMovesOK c11Mask c11Goal 128 c11Moves := dagMovesOfCheck (by decide +kernel)
def c11Check := dagCheckNode c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) 1 c11States c11Moves c11Links c11Sample c11Tags
def c11RootAt (token : Nat) : Bool :=
  let s := rootState c11Stock 6 token
  !dagAllowedRoot c11Witnesses s.2.1 || dagLocal c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) s ||
  dagRef 1 c11States c11Moves c11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11RootAll : treeBlock 0 64 c11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11Blk_0 : treeBlock 0 1 c11Check = true := by decide +kernel
theorem c11Roots : dagCheckRoots c11Mask c11Goal c11Chart (dagKnownCloses c11Goal c11Cuts) c11Witnesses (dagRef 1 c11States c11Moves c11Links 0) c11Stock 6 = true := c11RootAll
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

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xfffffffff888a080fccc0000f8000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [13850, 275993, 538648, 800275, 1062411, 1336338, 1609223]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact, c10Fact, c11Fact, d2Fact, d3Fact, d4Fact, d5Fact, d8Fact]
def f7Chart : Option RowChart := some ⟨[27, 71, 77, 83, 50, 51, 54, 55, 58, 60, 61, 28, 19, 23, 26, 52, 53, 56, 57, 67, 69, 75, 76, 78], rfl⟩
def f7Sample : DagSample := (0xac47289c4ac5322994a81c22990b2532c934561b27170aa47178c85c3c0d070aa570194c0a4d0191c8261209802e472c1e0506012180a8742b15c981c2c0706874251a89c5e2c870b21b2d178a47223198b25b2586cb05c2894ca0700791caa4d1c1e04864141a02e53130d81e1b0b95ca4530b86c986c181c084622b178985c160f0924d1018044321a0f0343a0d0c88653229348647201808a470994c2e37070782c1e1c0f068362713c1e4f0b0d81a1d0a874341e188cc984d06934263306070281c0c87460322311c0e47090c8161b0986c301c0c86c341b, 97)
def f7Links : DagLinks := dagLookupLinks 0x3b6c0edb03b681ed907b601ed707b5c0ed607b541ed503b540ed30bb481ed00bb3c1ecf03b3c0ecf03b3c0ecf03b3c0ecf03b3c0ecf03b3c0ecf03b3c0ecf03b3c0ecf03b381ecd07b301ecb07b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b2c0ecb03b242ec903b240ec903b1c2ec50bb140ec503b140ec30bb081ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec203b080ec107b040ec103b040ec007b000ec003b000ebf07af81ebe03af80ebe03af80ebe03af80ebe03af80ebe03af80ebe03af80ebe03af02ebb07aec0ebb03aec0ebb03aec0ebb03aec0ebb03aec0ebb03aec0ebb03aec0ebb03aec0eb90badc2eb703adc0eb50bad40eb503ad01eb403acc1eb207ac02eae0bab80eae03ab41eac07ab00eac03ab00eac03ab00eac03aac1eaa07aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa80eaa03aa41ea903aa01ea60ba902ea307a881ea203a841ea007a7c1e9e07a780e9e03a780e9e03a741e9d03a701e9c03a700e9c03a700e9c03a700e9c03a700e9b07a6c0e9b03a681e980ba5c1e940fa482e9203a441e9103a440e8f0ba3c0e8d0ba2c2e8b03a2c0e8a07a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a280e8a03a1c3e8703a1c0e8703a1c0e8703a1c0e8703a1c0e8703a1c0e8703a1c0e8703a1c0e8703a181e8603a180e81179f05e790f9d83e76039d80e76039c84e6e139b80e6e039a84e6a039a80e6a039a80e66139884e62039802e60039782e5e039780e5a139584e52139480e52039480e52039480e52039480e51079440e51039440e51039440e51039440e51039440e51039440e50079400e50039400e50039400e50039400e50039400e50039400e50039400e50039400e50039400e50039400e50039400e4f0793c0e4f0393c0e4f0393c0e4f0393c0e4f039303e4c039300e4c039300e4c039300e4c039300e4c039300e4c0392c1e4a079280e4a0391c3e470391c0e470391c0e450b9140e45039101e440390c1e43039081e41079040e3f0b8f42e3d038f40e3d038f40e3a0f8dc3e37038dc0e37038d03e34038c82e2f0f8a46e24178900e230788c0e1d1b8644e10278304e0b0782c0e071381c0e011b8040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e01038040e00078000e00038000e00037fc1dff037fc0dfd0b7f40dfb0b7e42df5137d40dee1f7b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80dee037b80deb0f7a03de4137900de0137800ddc137604dd8037600dd8037600dd8037600dd8037600dd8037600dd8037600dd8037600dd8037543dd5037483dd2037480dd2037480dd2037480dd2037480dd2037480dd2037480dd2037480dd1077401dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dcf0773c0dcf0373c0dcf0373c0dce077302dcb077281dc80b7200dc60b7180dc6037180dc6037180dc6037180dc6037180dc6037180dc6037180dc40b7100dc4037100dc40370c1dc3037042dc0076f82dbb0f6ec0dbb036ec0dba076e80dba036e80dba036e80dba036e80dba036e80dba036e80dba036e80dba036e80dba036e80dba036e80dba036dc3db50b6d40db20f6c80db2036c41db1036c40db1036c40db1036c40db1036c40db1036c01daf076bc0dae076ac3dab036ac0dab036ac0da7136942da1136840d9e0f6702d9c036682d9a036602d960b6502d94036500d94036500d94036500d94036404d90036304d890f6240d860f6180d830f6081d82036080d81076040d80075f04d7a0b5d84d730f5bc4d6c0f5b00d690f5a40d660f5980d66035980d66035980d65075940d65035940d65035844d61035840d60075800d60035800d60035800d60035800d5f0757c0d5f0357c0d5f0357c0d5d0b5740d5c075700d5c035700d5c035700d5c035700d5b0756c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b0356c0d5b035681d5a035680d5a035680d5a035680d5a035680d59075601d560b5541d540751cdd470351c0d46075180d46035180d46035180d46035141d45035140d45035140d430b50c0d400f5000d3f074f42d3c074e82d3a034d84d330f4cc0d2d1b4948d25034901d24034900d230748c0d230348c0d23034881d22034880d22034880d22034880d22034880d22034880d22034880d22034841d21034840d21034840d21034840d21034840d21034840d21034840d21034840d21034840d21034801d20034800d200347c1d1f034781d1d074740d171b45c0d170345c0d170345c0d170345c0d170345c0d170345c0d170345c0d170345c0d170345c0d170345c0d170345c0d140f4443d0d134283d0a034184d02134080d02034080d02034080d02034080d02034080d02034080d02034080d02033fc3cff033f03cfc033f00cfc033f00cfb073e81cfa033e41cf4173d00cf4033d00cf4033d00cf4033d00cf4033d00cf4033d00cf4033d00cf4033d00cf4033cc1cf3033cc0cf3033cc0cf3033c03cf0033b43ceb0b3ac0ceb033ac0ce80f39c1ce6073980ce5073901ce4033747cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdd033740cdc073700cdb073681cda033680cda033680cda033680cda033680cda033680cda033680cda033680cda033680cda033680cda033680cda033680cda033641cd8073600cd8033600cd8033600cd8033600cd8033600cd8033600cd8033600cd8033600cd70735c0cd6073502ccd1f32c2ccb0332c0ccb0332c0ccb0332c0ccb033281cca033280cca033280cc9073240cc9033240cc70b3181cc6033180cc6033141cc5033101cc30730c0cc30330c0cc30330c0cc30330c0cc30330c0cc30330c0cc30330c0cc10b3001cc0033000cc0033000cc0032fc1cbe072ec3cb90b2d44cb30b2cc0cb2072c41cb0072bc1ca72329c0ca70329c0ca70329c0ca70329c0ca70329c0ca70329c0ca70329c0ca70329c0ca70329c0ca7032981ca40b28c1ca10b27c2c9e072684c99072583c91172401c8f072342c832b20c0c830320c0c810b2040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c81032040c80072000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c80032000c7f071fc0c7f031fc0c7f031fc0c7f031f03c790f1d44c720f1c80c6e131a84c6a031a80c6a031a80c6a031a80c6a031a80c6a031a80c6a031a80c6a031a80c670f19c0c640f1900c64031900c64031900c64031900c64031900c64031882c62031880c5f0f17c0c5c0f1682c5a031680c5a0315c3c570315c0c570315c0c570315c0c570315c0c570315c0c570315c0c570315c0c570315c0c57031542c530b14c0c510b1401c4c131300c4c031300c4c031300c4c031300c4c031300c4c0312c1c4a071241c49031240c48071200c48031104c44031100c44031100c44031100c43071081c42031080c3f0f0fc0c3c0f0e82c3a030e80c3a030dc3c37030dc0c340f0cc1c33030cc0c33030b07c2b0708c8c23030803c162b0349c061f0006bf91efcc6bed1af909bdd1ef605bd11ef287bca02f088bc202f080bbc1aef00bb22ae90eb8d5ee0cab7732db89b671ed6ccb5226cf94b2e42cb80b2526c940b1c26c586b1602c388b0e02c10ab0306c081b0106c001b0002bf82af81abc47aec16b84bade0eb50aad306b289ac126af05ab61aa9cfa915aa248a764e9b0aa632696c8a541e9308a43268d8da340a8bc5a2c0e8908a1e1a8549a005680009fb167ec09f6167cc39f3027cc09f2067a889e51677489da0e74c79cd1a72449c70a6e8d9b80a6cc59af126b819ab0e6a819a612684599d1266c299226640298a1a62419821e5ec79712a590d96402584396102578395b0e56c095b0256c09580e528e9384a4c0892042458a90c2a41868fd263b8f8e81a38478d33a34c08d10a34018ca1a32808c70e31818c30e30c08bc1e2d088b3062a0b8a802274b89a0e26808970e2503888322104884022004880021e08878021b4b8661e19418573a144684f0a11c8843120ec882d3a0a058260a074981b0a054680e1e038080c0a02438090200877fa21fd067ec21f9477dc25f5087ce19f3027c619f0067be09edc77ae25e75179035e2c577f31df037712ddbc276331d78575c09d60475315d4c074635ce8c73125cbc272529c7c671c0dc48a71201c24970805c14370405c0046fc11bec16fa05be416f60dbc066ea19b7cb6d42db4826c925b1c26c605b0846c105ad0d6a92da84869729a389682319e4966e2d9b416632998c065a2595c36570195c065605930a64a099280649059240649019240640258e86632218a886231d870760e397e165f11d77935d52573095c7156f895ab4d694659f1966855970d638958b0d5f0f574215b475661d580656001560855801540854c11530054a0951c353f214fc053d094d09534014d00532094b4552b0949c45270147c851f0146075150d45015140144c15120544805092541054f92d3d444e93139c24dd2936c24da0533cb4c3312f854b5252b484a61d24944892521c247c2d1b104651d178745b0d15074510d12874470d0e0f437050cc4429290a014250d09014210d078341e01074141d0106834190506014180105824150505404120d04024062901803fc28fe433f804fdc13f40cfa8a3e904f9c23dd28f6053d11cf10d3c400efc53b918ee403b024ebc13aa14e8c739634e11237d1cdb5036424d6c935614d34933e3cce4533318c8d031d18c48b30b1cc1072f92cbbca2e624b5cf2afa0a4dc2767497592465c88a420f4c7d5a1dd6072d21b55869111992c615417540585414e4c4bdf11a5442120ec70384b0cc542c9a09a601ea005a8012900335c07d4001780001 0x3a40031d24020e9203074818e3a31891d10c48e8e31c7440123a300f1d18c78e8a01074419e3a18091d0c698e8633c74331839f1895d04034e7a6247420243a10cf5cf0632e766247411a439d1891ce4c48e80c4873831239b9891cd8c48e7e04273531239f0d21cec048e7a63e73c01f39d8d09ce8084e720487397a439b00c1ce0660e6c03073719839a80c1ce0090e6e93c73602439aa4f1cc9278e6802473131e39a0c91cccc64e5e6267303183998091cc8060e620267301a63978091cac668e5c93c72d4983960cd1cac6b0e5403072c31e3962551cac690e5202472b31e3940091c9c048e5464a7291a739524f1ca06b0e526307281a43938d61c9a4a0e2af4463e3103933d21c8dea8e44c5471f4aa38c1951c946a8e4b2506eb61c34624b18f4c40e4800d723928345a4b18f0c40e4725068a49631d9881c8a4a0dd4c3872149631d1881c8a4a0dd2c3872049631c9881c864a0e40f446e849631c1881c7e4a0dcec3868949638d1881c7e4a0dccc3868849638c9881c78c60e3a03071c49838d8091c6a4a0e32f446e54963439881c624a0dc8c3868649631b9881c624a0dc6c3868549631b1881c5c0a8e2c0307157a43714941a11e88c6ac38714624389b121c524a0e26f447124963883151c20ca8d626257110243581895c1c0c0e1ec5470632a3873151c14ca8e2125070f7a2385a4b1c424a0e1cf4470a496387c941c39e88e1292c70d19e38600f1c2e4a0e14f4470961c3844941c19e88d5e9316834963810d39be0628e112507057a235724c5a09258dee314707324b834941c15e88d5a9316814963800d09bd8628e086496ac312b818d21be8034e052507017a238024b1bfc67eda032b6b8193b558c65a00628dfc03e6fd31eb7e18f1aa8c4adf633c6a9498b5ba4f9aa1260df434e6f902737c4941bdde88decc386a7312b3f9881bd4084de86346f34a63792551bbc6a8de29546ee1aa379bd51bc0ca8de4f446f161c37825098d0628ddef446ee61c35b18cd9f8c40c663146ed0213760021b8a4a0cfaf4463261c3753151b9d2a8dc86546e962a3732551b8cca8dd60546ea928374bd11ba1258c626206e79283733d119f1258dca6206e4928371bd119ed258c606206e292833d3d118bd870dc52506797a231730e1b85ea8dc2f606e019436f9901ad527cd4c9306de32036e98d1b70cb0db664c6dc62736ea539b712b0db694c6da1a436d30f59b463adae6366d832636c9901b65890db0c3c6d702436b0151b558aad4a6246d402a36ad581a90c48da92546b43193519891b4d2b0d843486c11a43600121b3dea8d9c9546bf32a3693d39a88c48da203e6bd01e3668cf1af8078d426246cc19e3680139af4078d406246cb19e35e00f1b28678d7603c6cf9283169881b3e4a0c586206c94a435d1921b21290d726486ce928364b0e1a7d264d8a6206ce92836430e1a79264d886206cd32a34e9891b300a8d96c486ca32434e1891b264a0d90f446c33103638151b18060d369326c59283623d11b0d258d346266994993610069afe4a0d74c386984993159881b06ab8d2e6266c01aab5fc941ae5870d2c93262a31035f1951a54c48d7a0546bc62435d9921a50c48d752506b97a231498819a0c90d6a9566b44a735c0139adc04ad6c0606b50303599931994662d680606b37aa3590c71abc6a8d5c3546b16273522539ac24c0d5a3546af9283573d11ab5870d4c94a6a34a1350a4d9a49258d580436ab02135500ddaa4066d500256a70043502501a980a8d4a958693326352bd21a912aad460546991a434f9921a60690d2e03c69e32434b0d21a898a8d3a3306a102a34a80c1a81290d3833069401834fc941a79e88d3a94e69c4a134d8c55a68628d3325169892834bbd3da59e88d2a94e6944a13390d2d8a0628cc633d6937aa3310cf5a49260d243546911aa3480d51a3c6a8d22f4469061c347a4b188c628d1c04268d00434249419f5e88c44c3868b62a344a551a18ca8d14c546884aa3429951a300a8d1725068a7a23109881a264a0d10f4467c4963439881a1a4a0d0af4467b4963101881a124a0cf4f4461f61c34249419e5e88c3cc3868332a3411951a04ca8d072506827a2340b0e1a00684cfe31467e1aa33ec9419e9e88c3ac3867d92833cbd11871870cf895467b32a33d49419e5e88c36c3867832a33b99519d8ca8cea65467892833bbd119d9870cea92c61a31033a0d099cc628ce49326720243308cf99c4650cd093d66e19433800c199d290cde03066e61eb3498f9998c78cc863266d19333600999ac048cca93c66a1ac3348cd19a0cc0cce33566619a332c959990668cc6f606627aa32f8d6594066acc262866002c3278ca197cca8c9c33465e03032fa4f5934654cbc93d64c19532e8105970032cb435465b02a32c8d519606a8cae0606561aa32d3d11965870cb092c657319b2b1881954084ca801f6530043290d9194927ac9632a64a018328a52193c668c7e62464118a32480c19458acca065664e1ad32400c191c060ca094864d1b232300c193d2c0c9c63c64d1aa3260181914048c880306430123258d91908060c94c3d64949f32424f191d264c8c6566451ad3220d5990c69cc8433264018a320b0f1900660c7e93063e61e31ac9418c9e88c44c3863c62a31d25518dcca8c76c546394aa31b19518f40a8c7925063b7a231098818ea4a0c72f4463149631c18818de4a0c6cf4463049631018818d64a0c5ef4461f61c31ac9418b9e88c3cc3863432a3198d518ca4a0c5ef4461d61c31949418b9e88c38c386314aa31819518be4a0c5cf4461b61c316b1218acc90c58c4862a324316c9418b1e88c5263c62b9283153d118a5258c506266271943130ca1894650c5033c6279283133d11895870c483146241943118d5188a4a0c3ef4461d61c3114941879e88c38c386214aa310195187e4a0c3cf4461b61c30ec941871e88c36c3861a32a30cb1256dd870a3892c4003139c9988186069245e3146179302ff4941731e9cb4cf4451b61c1ffa4cce4925845c62061602730ab1818518787fc93e5fd9282db3d1156589ea78c3f51a61c252a538c08c7e50263322d31030981397f24a0b6af4451961c252253d20d28689c93f3fc4999c8a4b184809cc22f555b37a228c30e18412aa72092c60f32a91618817eeab8a2ec3860e4a49c7a4b1834c924566205faaae2e5c96970e4a0a2cf4438e61c11524b18300b4bf355c5b2928305bd294ed894c1493d38d4962fc55716c64a0ab0f5a38c61c114a4b18240b4bef55c5b092828abd11821894c0ec3c44d4a51fda4f9818c624506205f6aae2d7c941451e88946c5a3be61c113a4b18140b4beb55c5ae928289bd10e2d870c0805a5ac7a228930e120928689693f3f94999c4a4b0898c40c06f555ab7a2288b0e18052aa71092c60032a912988180eab8b82f4460261c29ca4f544125870e6202fd1989120c51806ab8b54f4453861fa87b0e0bfc67e446314600aae2d4bd1143987090094344a49f9c324b0bf8c7c5006322fd19f2ff8c517d24b2bb32555a89282c93d655adeaaa1af444ef62ca6ab154e1587065a9552224962ff01297f4064bf80265c0928ad3c941515e9ea6ef4b5227a2a863d111fd89e892c4b4136219fc30fcef1872708c382fc4a593fa4fc9bd26644292c5fb027afd012d7e4086bf003f5f701bafb00cd7d404ebe92505f262a285b0e17c12aabda9543834962f41955790ca84406205db1aa2fa4941761e94be2c5450a61c2f7a5557b12a870492c5e732aaf1995087cc40bb43545f302a2f949417c5e889a864b49f3219dd9884e04c4065834b26e18d90f0c517c2ab8bdf25050961c24f253904526cbdc64e21d18a2f6c9417b1e88ad494b5544a1a90a4b5421258bd66435ea315af49880cac6964fc32721c18a2f4557179e4a0a0ec3838049615e19589f4c644da6265e61a72f28c517924a0bc6f445694a5aa9a50d48125aa0c92c4d3325a4e990d040c567ee6273ba3109bf9880af0696bc43435e1195af00c9d77c63ebbc31b5dd18aaee0c5176e4a0bb4f445684a5aa9250d47d25aa0a92c4d2325a4e190d03cc567ec6273b93109bf1880ca86964f832726c18d90d8c51766ab8b7f2505d77ad2e13d1141187085093d37d49615698f4868c40bb355c5d892d2df494174de88a06c3842749e9be24b0ab0c7a4326205d87a22eab109749870a0492c37b31010c0c5175eab8bad2505d562d2deb0e14052586f46205d41a490b8c5170aab8ba72505d27ad2da3d114018706f292c2163102e8813974007ab9e01a5ce4982e73101734c60b9a9405caab02e600f13fd870b909553784962e39954854c40b9603d5caaae2e4c9413f92589a26553773101940d24850628b9155c58a62da7eb0e09ec6664263145c7aae27e30e13a52b69a09573f44999bb24b0ca4cac4d46263281ab2e30cad714628b7f2605a60242e20041702ab8a6cf494fb7a22243124dd58705f69492124962dd0d6970c092b840115c17b02e055716fa4aca6af494fa7a2223b124dd18705f49492114962de0d696feab8b7d2505bd7a72da3d113e587084c93d37349615598f4840c40b78f444f84961b918816ec6aa41e3145baaae2dcc9593dd2586e26205b81a49070c516ae4b2b512505887acab33d553d9e889cec594ce62a9b830e0c992aa41a92c5a51acadb81396d8064b6a0265b40092d3c941529e9ea3cf454f57a224b313d0358867e4c3f3b861c9b7b0e09e927e4d093320c4962d08d3d66c686b2c3375b3027ad9010d6c407eb600375af019ad7009d6b4026b5955c5ab92827a30e16a92aa6dc92c5a932a90598816800b2b512515a79282c3bd3d595e96a3af454f37a2273313d335896818c433f161f9dbb0e4db587064a94b27949f933a4cc829258b4834f59a1a1aca8cdd69aab8b4b2505a07acad23d113c9870b4695536c4962d11954824c40b380425a1aae2d0496967e4ac9e2c3859e4a49b5a4b1674c9241062059c02d2cdd57166a4a0b32f5656462b2cc24f565d2787e093136a4962cb55716564a09e0f4459462b266255964cc6240e6205929282c8bd55621e88b0c9555824aa1f724c4da1258af23545929282c83d5561de88ac4c4a5854aaac0a550fb52626ce92c5781aa2c8d5716424a0b12f4458f6272c730e15852ac994657492327a2318fd634c6eb186333ec3129b31881600cc0aee06058b9302bf9981628c927d66255760302c4bd815f92c0aea3605889282c3bd11581894b0895557d4aa1f524c4d95258ae8354586aae2c2c941611e8892294e4794a12c1993960a4a0b02f44580625abfb10d5f9872afac3857c321abd98dd5e8c40af32505787a22bbb12d5d9886aeac3957461c264992d240c868f06374453199f49894ed4c426c8620573021ab901095c406eae003356f00fab7006d5b4012ad800856baae2b3494157d8b46c692c2063102b5d5715964a0ac4f5a36249610298815a8cc0ad23605680302b380d159aab8acb2505607ad2ae3138d85258408620564020ab180d5589e88ac2c5556061c2ada508d80c40abf55c55e9282aeb125571870ab695a35f3102ad0d2480c628aaf5603e8498aac8099545eaaa94f4453461f2a42554f9d2626bc92c558018aabd57155a4a0a9ec4954961c299a4c8d74c40aab2605543302a98d815480c0aa0f5454f62a2a8d571541eaca96f4454f62b2a730e138ccb6990657476320a2198fd534c6ea986333e63129ae188152dea8a64c3c54aaae2a4c95951d2927ca93135b4962a4557151de88a62c3e4754a12a24981516ab8a8094935a4962a33d81516ab8a8725653f4a49aca4b1512ab8a872505427a72a0bd10d60c40a8155c53f92824725394f8c9ca7a03453c01329bd5714da4a0a68f5a52962d1aba4b0be0c9240462053b020a9d00d54e5ec0a70661537aae29ac9414c18b46ac92c2f732490098814bd2c8a6d55c5359282993d394b98b4a4cc4e35549610018814d2ab8a6725653261c296a56931ccaea626493543102983d114bd892a5cc3852d4a12961951108c666a662052b1aa8ff8c514a80a8a5355c52892b293c9414998709c065b4c632ba92993d490c969186414413199a9188148c6923fc314522aae28f4940d45870a4555c51d9281a830e14852c0a4066051f1b028f55714764a069ec3851192ca86c94142deb2a08f554f67a226fb16530d8aa69cc383224aa8fea4b147009ca3603e51a01928c80994324a09fef4f4fb7a2a7abd1122d89e8e0c4344061f9da30e4d358705ec93f2634998fe24b146009ea2e04351601fa8a80dd450066a26027512aae288c9414418aa9e8c3850f4aa9a624b1438caa3f662050d928a864941429e9ea06f4b4fa7a2a79bd1137989e984c4b46f621a1fb0fcecd872696c383214a597aa4fc9892663f492c50b9282853d11409894a129555084aa1a524b141ccaaa0c6541f93102828d51412ab8a072505027ad27cbd1140589ca00c384254989a4a4b0aa8c623f06204ffaae27f49593f529269092c4fc3248fb98813eeab89f52504f97ab21f30f4d1d8705e893d1f649627c01693dc09c9ed2514f592827a3d3d3cde889b8c4f4c1625a44310cec987268cc383204a5930a4cc7d52589e404f4f1021a7800dd3be4a09dcf554e77a226fb0e136ccaa3e86204ef928276bd55399e889bcc384c04a526d19547ccc409dd55c4ed9282743d113b189c9d6c384e44a7a70a4fd37525897e6562f319f9790cf4bbc6624f03271f218a27549813a46929d0f604e79282733d1137187097c94a4d932a8f898813964c09c8c614e3624a713d81385ec29c094e2f119ea6fc941379e889bac554dc61c25ea529360caa3e06204dbaae26d4941365e889b0c382f031f26b8d38bbc67c9ac3143e461f26ad57133a4a0986f4443d6251f1b0f8ec587097695a4284a51dea4b092cc4a3de6204d5aae266c941309e88980c5a43c6251f130f8ec187084e94a4ab49612518947b8c409a8c604d31b02690181346ac07c29324d01aaa1db12109929099e0284ceaae266c941305e8897cc5a3e061f1d7b0e12dd29c95492c2493128f6988133006a9960294ca7b0a1d24f8f7d2609920604c87aaa63b0f90e527c7bc9304c77ad26331690e129496c65a4b1326a6298d5310c685dc3494c3aae2614941305e8897ac5a43761f1d730e12d529c84a93e4a949612418947b0c40980f444bf62aa5f30e12f52589686424a83100f58c512f2ab897755c4ba928a5cc9412e189296ec384b6499a5aa4b12d0cb486c6323dd3131d698812cc6925da3331ea18a25931212c587a9586364b01a4a578d212b809095af4a4ac3271ded5712ae4a0954f444a961c25425687a4c4094e03e4a600d2515580f7126494a0244a400d24d3d55259e88916c3843549f1eda4c921ccaa3d06204a3012a5155712864a0936c55499624a4ab0e124d2b291a93348a49621a18c8f68c4c63e35531e1a49748ccc79c62894126049f4b024f19812746c093806049bab024cb15126aab892ef4449962b24c30e12252585d033f2e719e9720cc479862892ef5443349e24b55712564ac910c383d94992431924794c4092926049392a2493185244cc08646323d8312248018123dea891c63c48dab12462530b9867a91755c48a92b244b1252218708629324853248f2188121eab890cf4448561c1eba4c8b94c7c63c3562e419f2420c511fa4c08e8c483d6499234192116069090601a47faae239b1211c18707aa93246d324a33992078cc408ae348482c34240bd811c92787a86264801b0a330cf11580788ff55c47d92b238b1211bd8707a693246c324a329920788c408aa34847eaae23ec9411f1e9c8f6f4446e4961e91898c6c67a3c231447a7b023c9980f44c488c833c47803022a00f118c6908a60484777aa23b31511d4ca87a062446219e22900f11d24a28e72504727a7a38bd10c746963c03144613242288d211c2ab88df25046e7ab23598f5180c783be62045019e236d5711b24a08d6c383cf49918e19589dcc6463635646a1a72348c511a24a28cf2504667a7a32bd1119129e8c694b4624a1a30a4b518125879c62645f1a7a2f0d2d1746868b832b45b193a2d0c551646288b125145792822b3d3d155e888a894f4534a5a29250d14525a8a092c3cd31318d0d2c9d864e3bc31443d6302142580b78c9289e02844e00d224d5711224a0880f4443562d1d630e10852b483492c2dd32491d9894774c4089a03544c014a25e1a11286c25b833d449aae223c9410fde88878c563ab61c217a56909d2ac83292c2db32491d1894770c4085c6642e31a4a24557111e4a087cf4443b62b219b138ea987085a95a4264ab20f2538ed92584726251db3102233d850e92ac86494e43032ca228181110c685b43494437aaa1ca589088c9a83a64c442633220b1690e12c48586662e21a4a2055710fe4a087cf4443762b218b138ea587085695a4254ab20e25390612585b263d2383128ed18810f6ab887925043b7a221d316d0e589e870c3f43761c21b2538b8467e5b033d2751998ec8c510d6ab886925643361c219256d0c525885465a41731016b8cc4760628860c592d619ea17bd110b989285ac3842c499a15a4b10a8c847506204291aa9700ccc75c62885155c4279282133d1109587084864e1d618a211d57108989a5aa33d421aae210495907e4a083cc3841d4a0a0e24b0e9cc408363492df1998ea8c5106aab88332503b67a220c30e105d29c5a863d1d431020b0159054034816f60413aae206c941019e94828c60413aae2064941029eac80af4a41263020899810406c081e06040361e2073151011e9081b55c40c928204bd5902eab88152504097a2204313900d87c80ec38406aae202c941011e88806c56402627200b0e0fb9ec87d0f5a3e46311f1b180f718b47acc4e40002d1ff8128ff806a7fa0283fc00d1fc5570fca4a07cef5a3db62d1eab138e9987078c95a2603188e99880fec06a7f40293f9c341ea2508fe2ab87e32503ed7ad1f13158f4d89c74ac383cc4ad12f98c4748c407ee3603f60301fa9900fad8cc7c29623c23261fa0d54fcc0507e555c3f19281f53d68f95e9c7c0c563d96271d230e0f292b478294e25e3188e89880fc00827de0293ee9281f6bd10fb18aa7d6c433ea61c1efa528f612847a29363a34961e01908fa40a87d155d3e7aae1f33124f958707bc9563d049b1d124b0f24cb47c955d3e3aae1f14940f85e9e7c0f443df62d1ef3138f7529c5a633f1d018a1ee5574f6eab87b52563d961c1ec2568f20cb47ae3492d21998e78c50f5aaba7ab55c3d492d9e9c940f49eac7a295a3d04a718c0d5cf3c67a79c33c1ce18a1e680f0f31e88796c553ca61c1e4a508f20c847426203c71aa9688ccc73462878d55c3c592b1e24940f0d892784c413c161c1e02568e80c4077e3492d01998e60c50ec58c077955c3b89281da3d10eb189474cc3e25d4988e524b0e646b477c0313bd0089de5570ede4a0766f443b062b1d5b128e9587c4b89311c94961cf8d68eed8c07746603b91b01d53120ee2ab876f2503b27a21d7b158e9187c4b69311c84961ce8d68e5869c76c0113a34981da8d80e8926076955c3b39281d93d10eb98ac752c3e25a4988e3a4b0e706b472a34e3b1aae1d84940ebde8875cc383ad4a70e31880eb2ab87572503aa7a21d4b0e0ea12b474e94e2ce31e8e29880e9aab874b2503a47a21d1b168e8989c74295a3a04a70e21880e7de8873cc5539d61c1ce24b0e6c6aa38631439a02a1ccd570e624ac72ec4939661c1caa4b0e5069238431438892c9c2c940e0deb26faf553707a21b43164d8d8aa69cc383164aa8e0a4b0d146b272604e39201f1c88098e124a06f0f4f3757a29b7bd10d7989e6b4c4335761f9a8b0e4d3587059a93f2744998e024b0cf869e67034333319b9c8013ce3c08671c03f38d01b9c600cce2c04e714013389aae1c44940e1d8aa6dcc3834c4961c319546fcc4070b2513849281c13d3cdf1e966e8f4536d7a21b3b13cd898966b2c4335661f9a830e4d2d87062a94b2cc49f939a4cc6f925868834f3371a19990cdce0e4a0704f4437b6251c0a550d2925870065537f32a0de9880df86a86fb55c37c9281bdbd68dcde886f4c4e37961c1a4a4b0aa4c62378620378aae1bbc958d212586ec6491bb3101bad570dd24a06e6f5635561e9a3b0e0b2d27a37492c37202d1b88138dc24a26df25036e7a79b6bd10d9589e6c2c4b35b6219a7b0e4d1987062894b2724998dca4b0d0869e67634333119b9b6013cdac0866d40373690099b44940d9de886ccc5536561c1b02528d906a86c755c3629281b0bd10d818b46be94e1b83101af5570d764ac6b8c4935b61c1aa24c8d6aab86b32503587ab1abd570d5a4a06aaf443546271a9a568d4929c59463d1b731019700d4d46ab86a125034f7a21a74944d364a0698f4f34b7a21a5313cd25896690c4334761c9a330e0c4d2965929331b64961a08d3cce868666a3373459281a23d10d0d8aa684c383414961a019546d4c4067e35433eaae19ec958cf1892676c3833a49619c99246d0c4067155c33792819b3d58cd525866863d2c83188d99880cceab86652503317a21983158cbd87c65c93e32daae1934940c89e8862cc382c74a51891968ab4c9449663232daae192c940c85e8862ac382c64a51561928928c6461462032c630195a580af0cc065406032932a1940d50b1529055664832700e1935570c964a0640f4431461c1879938924c6461262032400e9621920c8c66864555c3219281903d10c4d87058693e30e32715518f8920c6461062031fab018f0d50c7589063093231c32418d8d20c6809058464831919418c3138b04c9462e32830718a18b5570c564a0628f4431361c16024f8c34c9c55263e3063101895570c464a0620c4930f61c18724b0c34c4057e3322bc32415f18f0c3067861864c30b19218598d0c2a4a0612f4430861c183a4ccc1925857a63e30502718200f8c0c0325bcc492c74b01569980c0806460201c2fcaae17dc940be1e925ecf442dd624966b0e096526454865a23b3191451880c0003a5fe9612dc49e97f1980bf46c05f955c2fa92817bbd24bd5e885b6c492cc61c163255896126456c65a2ac32b11d18c8a24c405c69492b51b217dd570bea4a05e8f442cb61c162a55895d26456865a2ab32b15099388e4c645b49492f919a1712524be2ab85ef2502f14ad977255cb9929e59492c2c432b12b1898a6c65651c31528818a17b5570bd64a05e8f442d961e964b0e0b0d2ac4aa9322b332d1551958a80c9c470632287310179bd84bc9ec05e2c3d2f03301778d80bb9e925c2c4a2d8624169b0f8bb52b448e6242ec1951758ca4ba86505d35622e87aa973bd50b9987a5ae93c2d24991729950b906a85c72622e27a4970b188b812cc5be95a2b21b314c0cd4b7aaba5bb55c2dc92d96dc940b69eae5b2f442d862b16bb138b398705ac95b2d54a796a24b0b08cac57235b2af1ab9528d3ca7467e52e33528d18a9430c50b4d8c45a4c5a2d14b31682568b04cc44a863029f1ad14b0cd4b3c65059cc48253498166d570b324a0596f442ca61e964b0e0b012ac56265a2a932b14f1938a14c405900412c7aae1634940b15e88588c3d2c361c16124f4b0526658092c2bf32715f190491cc4c57a6202b81ac94a8cacaf063c5083142bbc3415d2584ae527a5706542ae1aa14a0ca8adc0c056cf442b562495a30e0acd2585646332b13101580150abd89255c66429331b156d570ab24a0556f442aa61c154a4b0aa069c54e3142a6aae152a4f4a4865454955c2a392b1514940a8587054092c29f31394f1880a7589252263629c1b214dbd24a698c4532c3c2984a514ba520a5927c52a66225231214a0d98a4c6c452435a29119f1478c90a3062852003028f31a1473d24a3589251863628b0191455570a264a0510c3d28761c14324f4a152585086562513131418158a0809c50203227faae13d49409d187050066027faae13cc9409cd8704fc96027d33013e01809ed2aa4f555c27992813930e09e1ec24eac4a27732413b01209d58c44e955c2739281393d1092ccc04e201c26faae134494098de884c0c3e25d61c12ca528914cb447664a23631013800749beab84cf2502627a212fb0f89718704b094a25032d12519588e8c9446a62026e63013699809b00c04d634026a32a12ba5208e4c904d201c268aae133c940985e884bcc3e25b61c1271968924cac48264e23431013300749946684ac64826419a131d57098a4a04c2f4425a61c12aa4f8934cb449065624032711c18f88ccc404c155c25f92812f3d10950c7c47e34e25daae12e494096de884b4c3825349f12619688f8c9c4b355c25892812bbd1095987a4aac38254499129a4b0948c524a26202471ab11e8d388f06824643142507a2127b15493987049a92c24c310125d57092a4a0492f4424861c12398f891869c48b55c24492b121c940909892482c3824049611f98988f8c4047a33223c31e11dd5708ea4a0472f4423861c11b8d388daab846b2502347a2119b0e08c8c7c46205623001f112c96488a4a0440f5921a7aa906bd108198aa3fac381f44ac8f7a55470525845e04e22e01f11680988864a042af4f2127a29063d1080987e3f8c381e84a78f1a50c77527e3a69331ca4968e024b08b009e45604322a01f91480cc8a005644e027226aae112c9408918aa416c381fb49611199546fcc4044525122192810fbd3c865e96422f4520a7a2102b12c80587e3f4c381f34a78f7252c7892863b893f1d24998e4a4b46f925844125021f7a210c31288792a83f292c21d32a90e19506f4c4043635421aaae10cc940861eb4420f4421762710b30e07e12583ac6311bc31010ad5708524ac3ee92c2133248dd988084aab84232502107ab10030f47d98703b693d1ba496107816883809c41b25120c928105bd3c829e88408c4b1f561c0f8a53c7b52963ca9431d14998e424b46e525841204f20802190380ac81aab840b2502047a2101a5386e0c4040555c2019281003d107fd2b43fc94e1b73100fec9447f24a03f6f4f1fa7a20fcb13c7e18963eec431f661c8fab0e07c129e3d894b1e44a18efa4dc76926638e92d1b64960fa49407cde883e4c551f161c0f824b07acc943df55c1ee9280f6bd107b18703d695a1d949f0e824c87192583d464e1d631f0f498807a2ab83cf2561e66248f2b0e07912583b06321cf3130f1d57078a4a03c2f561e049e0efa4b0738c4c3bc33c1ddaae0ee494076de883b4c381d94ab0ec25387152583ae65a1d632b0ea9938750c403a755c1d29280e8bd107412ac39e94e1ce4a10e224b0734cb439864e1cb00e0e555707264a0390f441c761c0e3255871527c3889321c302d0e101387064a23812501bf7a78df3d106f589e378c4b1bb6218dd30e46e587037094b1b74998db24b06d409e3680431b301b8d0c9646664a032ef5918f7ab8c73d54605e9e2f8f451757a20b6b16458d8ae2c4c551586278a7b10c52587e280c3913761c09725644812ae23e95510a4a787da50c3b527e1b09370cd49985ea4b42a125812865709332a83b98fc164c660926270323100d9013c6c409c3600431af01f0d700dc6b40563580261ab00d0cc4940601e9e2f6f451747a20abb13c539886290c3f13f61c89b30e042529e1f49430ec49f86ba4dc33126617892d0a749603b18fc160c660906270313100d5013c6a408635003f1a701b8d300cc6940563480271a300d8d155706864a0340c5719f62a8c6b12c5e98722e6c3819e4ab8b0a52c53526e28e93313e49689aa4b0674cae33865511e32587c98dc3acc661ac62b0cb31385d9884298c4033635719a1aa8490d2c1d46660ae32704718d8180c506664a23312501967a78c63d2c5e5e8a2e4f4416c6278b0312c53188628cc3f13d61c89a30e04b529e23a94b0f84a187524fc35526e1949330ba496852a4b0244c960e863f056319823189c0bcc4032f2501967a20c5b1286552a82be94b1554a189e24b44cd25832865519332a08e192c41cc861a862b0c931385c9884290c403243551911aa0480d2c15464e08a31b02e18a0c8015063eaba31d55c18d92d8c6494062deb42f0f4418a6278c4b13862187230ec3816a4ad8af255c55129e28a93f18649b8c2a4cc4ed25a26492c12b32d88d995c418c9e1d263f18431b8c198cc374c621a662b0c831385c188428cc4011e35707319f8c10ccc1846620a832704418d8168c50606aba30155c17f92b0b4a56c5752ae27492d131496095196c468cae2fc6490d2315863989c2dcc4214462008e1ab8be8d2414c64e08631b02c18a0be55745eeab82f525b1799280bc3d585a18b62b8c571526278a230f44e5872260c381294ad88ca55c41129e1d093d0d149b86324cc2d925a14292c08d32b83918f4148c6608462702b3100bb81685d809c2eb2511749280b9bd3c5c9e882cec4f15b6258a8b10c4e187225ec381284a788c252c40d2861a09370c549985aa4b428125811864b051319820989c0a8c402e204f1700218b780dc5b80562db25016c7a20b5b1545a98962d2c4316861c8b3b0e05692942cc65516532a08b992c408c861ec6370e731986218942d0c4213e62016402a0b1d57458aab82c325b1609280afbd6c579eae2baf4f15c7a28adbd105698b42b294e12732d88b195c404c9e1ea6430e631f8599884278c4011635707119f8200c6c0a46282b155d157aae0ab49585558b62a8c571536248a930e454587028693212632d88a995c540c921e86370e531986198942c8c4213a62014faae8a755705364b629925014b7ab092996c450cae20064f14a31e8589884270c4029355d148aae0a3c96c51a4a028af571447a20a1b1385092b428294e12432d889995c3fcc9e1c863f0b031084d98802286ae0e033f06f19e81f8c6c0a062828155d13faae09f496c4f64a0278f5b13b7ab89d3d3c4e5e8a270f441234ad889255c3f929e1e49430e349f857a4b426925826f25113692809abd3c4d1e88266c4f132625898b10c4c187225ec381224a7888a52c3f52861e29370e249985724b426525811264b06e31981f189c09cc4025d25012d7a209631544ad896254c4312961c89430e049d29624c94312549b89224cc48d25a24492c1103250908d542206960da3330501938130c50482aba23f55c11e92d88ec940471eb6236f5711a7a788cbd14461e8822ec5b11662b88ab13c451886226c3f11261c888b0e04412b41c293e0c2499056a4b043cc9e21c64e10d32186e98f8430c6e2166200871ab8360cfc13c66607031902518a0855574426ab821125610762d883315c415892208c3910361c081256c4052ae2009370ff49987f24b43f52581c06320c13130430d5c3f06920d633304e1938120c503eeaba1f555c0f992d87c49403ddeac1ec95b0f54ab87a253c3cd2781e492d0f149606018982146ae1e033d0ef19e0268c9c08c6281dc03c0edaae87655703ae4b61d52500e97ab8743d1039d8b61ccc570e562787230fc38d8721c4c380e14ab07025382b12581be65b0de32d06e9958370c9e1b664e0da31b86c98802106ae0d433f06919e8260ccc0d06320443140d8aae86bd57035a4b61ab2500d47ad869bd5c349e9e1a2f450d07a2067b15833987c19b55d0ccaae065c96c32a4a0192f5b0c87ab863bd3c319e8a18af440c462d061b1383092ac18294e0c04a1055a4b02fccb417c64e0831ab8340cfc0f464a0423140bdaae85e55702ee4b61752500b97ad85c3d5c2dde9e16cf450b57a205a316c2cd8ae164c4f0b162185830fc2bd87215cc380ad4ab05624f82ad26410465706731f82598cc0f0c4a0406200aa02d05481382a24a214f2500a67a7852bd1029189e146c4b0a2621850b0e428187013e94f09e4a584ea50c27126e13693309a49684ca4b0204c960cc63304a31380f988026009e12e04309601b84a80ac252aba12755c09292d848c940241eb611ef5708e7a7846bd14231e88116c5708a61f844b0e02212b610e9570864a7842a50c21127e106933082496840a4b0194c7c10034f07f1a703f0d0c1f467e0c233e07c19983d8cac1e864e07032607918a83c0c501deaba0ed55c07592d83a49401cdeae0e4f4407162b83830fc1bd87a0dcc3806d4ad836255c1ad29e0d493f06949e83424cc19d25a0cc92c06532b01d98981906b60c635a0621ab8308d5818069e0be34e05e19982e8cac17064e06832605b18a82d0c50166aba0b155c05792d82b4940155eb60a8f570537a78293d14145e880a095b04f4ab827253c13528609893f04b49682524b0126aba09155c04792d8234940115eb6088f570437a78213d14105e88080c5703f61f81f30e00f526407892c03b31f01d0d6c0e46b40703560371a781b0d380d468606833e03318a01949440c64a0060f4f02f7a2017313c0b5896058c4302b61c81530e00a5296050933027496013193c094c9604864302331b81118cc084c4e04062101f31000f49440764a0038f4f01b7a200d313c065896030c4301761c80b30e005529e02894b0134a180924dc04526602092d00f496007193c034c9601864300b31b80518cc024c5601062700731080318800146960083330031938010c6c00462800007f 18 6 13 11 1 8
def f7Data : Forest := fun i => decodeNode 11 24 0x1874618e74518e73f31e73d00873d19e73c31872919eeff1a46fb6246d10216be1a46ad31f6ac01f6ac1a16a90216a97a46a402469e49e69d02469649e69519266d01266a0186680136671a666601266549e65e4986554aa64f31e64e49e6473186461a46461ac6437a45f89285f4006df49285f29285ed9285ea7a25ea9285e43185e20185e24985e00125e09285dd7a25dd9285db02a5d30185c77a45b19285987a259849659802458e92858292857e7a257e19e57c01e57c92857b7a257b61c57b928579324d779285757a2575324d741a45749285737a257349657319fd7301f57331ed7231e57219e5721a756f02756f92856d7a256d61c56d02156d31a5397aa52e7a252d61c52d4a152d7a252b61c52b02152b00452b02a50b9285097a25094965099285077a25073105079285067a25069284f47b04e41944d13204cb3204c94a74c54ac4b74a64b761ecb06244ad61e4ad0244ad02a4a9ab049392a4914ac48e7a747b01f47b02747992847292846632a46502a4656244633244639284617a246102a46001845d92845a7a245a49645a00d459aae4571aac5792845632a45502a4556244533244539284517a2451027446012c4603044303043b0304337aa42b18e3f86273ed9303ec9283ea7a23ea61c3ea021bea0213ea01bbea019bea012bea0043ea02a3e07a43d94aabd902a3d962a3d202a3d24a43d19283cf7a23cf4a73cf4a13cf18abcf18a3cf928bce9283ce7a7bce7a23ce4a73ce4a13ce7aa3c91aa3a47a239b61c39b49639b02139b00439b02a3839283827a23829283807a238031038092837f7a237f92836e9283657a236561c3651a136518a3651aa35492834c4aa34b32a34b9283477a23479283407a234061c3404963401a134018a3400243191943000182ed0182ec61eaeb1932eb0132eb0122eb1ac2ea19a2e23302dd19aad919a2d992b2d819a2d47b02d27aa2d13142c202c2bc49eab949eab8020ab800cab802a2b77a22b161c2b14962b1319ab13102b10212b100fab10042b149ea9d62b2984a42964b029531e2951aa2950302951b229261ea9149f29149e29149929132b2911ad2911ab2911a729119929161e28d19828d49825361e22902a22092821f7a221f92821d7a221d31021d92821c7a221c92820b32a2001aa2009281fb4aa1fa32a1fa9281f67a21f69281e17a21e19281df7a21df4961df19e1cf9281cc7a21cc61c1cc1941c51aa1c49281bf4aa1be32a1be9281ba7a21ba9281b77a21b761c1b732a1b66249b21a49b29301b10271b06301ae61e1ae0271ad0271ac7aa9ab4aa9ab32a9ab4a49aa3249aa02d1a97a51a849e9a802d1a76251a661e1a63189a602d1a502d1a4aae1a061c1a0aae19daae19b18a19b02519a01919a01319a02799902599902199901f99901b99901999901399992819702a1979281967a2196aae1959281953271959281947a2194321994315994310194aae1939281931a719318a1939281927a21921a199219599219399218f99218d99218a99218a1929281917a2191aae18d7a218caae18a92818a62d18a1a498a9281887ad18802718801e98800d1886201864a018401e18201e981aae180928180aae17faae17e19597e18a17e00817d02497c00897c7b017baae17aaae1799281797a71797a21781aa978aae17792b1771a497702717601917601317600917602797502197501f97501b975019975013975009975aae1749281744aa97432a974928973928173aae1729281727a21724aa97232a972aae17192d17192b1714a497132497102d171aae1709281707ab17049e97049e170aae16f92816f62b16f31896f92816daae16c92816c62716c61c16c31b96c31996c93016a32496a7b01699281687a2168aae1679281677a21673271679281667a216662596662196661c96661c16632196631b9663101669281657a216562596562196561c96561c16502196502116501b96501996500f96500d965004965004165aae1613301601b016003016001a15daae15c92815c02095c01a95c7a215b62a95b61c15baae15a92815a62495a61c15a4ad15a1a495a013159018958aae1579281579301563301561b0156030156aae1547ab15462b15461c15431b9543199547aa153aae15292b152aae1517a21517b014eaae14daae14c92814c7a714c7a214caae14b92814b32714b01a14a01314a02094901a9497b0148330948aae147aae145928145aae14492b14461c1443249447a214362494361c1434a114332a1431aa94302a143aae14292b14292814261c1423279423259421a4942aae13e4b013d33013d1b013daae13992813902713801f13801913801313802793702193701f93701b937019937013937aae13692813662a9364aa93632a9369289359281359281347a21344aa9344aa13432a93432a1341aa134aae1339281337ad13362713361c133aae13292b1324a4932324932aae1319281317ab13102d1310271319289309281307a79307a213002793002193001b93092812eaae12d92812d62712d61c12d93012b1a492b7b012a9281297a21299301276309276249277b01267b09254a71259281237a212362a92361c123aae1229281227a212261c1221a712218a122aae11e63011d1b011d03011dab011b1aa91b01411aaae11992811901a9190149197b09180301187aa9167ad11462d11431a91431a114aae1129281127a21127a211162a91161c111496111aae110aae10f92890f92810f62490f61c10f49990f49610f32d10f1a490f62410e61e90e1a490e1a410e02410e7a510d32710d92810c7a210c61c10c4ad10c01f10c00d10c01210b00d10b01290aaae1099281099301084b01083301081b0108030108ab0107aae10662b10661c1067aa105aae10492b10493010392a1036309033301030301037aa10131e101ab11004a6100aae0fe92b0fe6248fe61c0feaae0fd7a20fd61c0fd18a0fd00d0fcc340fa7b00fa1b08faaae0f9aae0f89280f87a70f87a20f87b00f73300f70300f77aa0f562a0f532a0f59288f49280f47a78f47a20f4aae0f29280f27ab0f2aae0f19280f161c0f11a70f118a0f19288f09280f07a78f07a20f04a78f04a58f04a18f04968f04960f01a78f01a58f01a18f01958f01938f018a8f018a0f09288ef9280ef7a78ef7a20ef4a78ef4a58ef4a18ef4968ef4960ef0140ee00d0ee01a8ed0148edc340ec1b08ecaae0ebaae0e99280e97b08e80300e831a0e77aa8e66330e562d0e5aae0e39280e37a20e3aae0e29280e27a20e262d8e26278e261f8e261c0e24a70e2aae0e192b0e161c0e14ad8e14960e162c8e07a20df6248df61c0df4998df4960df3210df1aa8dfaae0de9280de7a20de61c0de3270deaae0dd6268ddaae0dc92b0dc9280dc61c0dc4a08dc4960dc1a48dcaae0da9280da61c0da4a70da02b0da00d0da6300d7aae0d66300d53300d51b00d50300d562a0d3aae0d19280d1aae0d09280d07a20d06270d061c0d0aae0cf9280cf7a20cf62b0cf6270cf61c0cf02d0ce0250ce01a8ce0140ce00d0ce01a8cd0148cdc340ccaae0cb1b00ca0300ca3200c91aa8c80140c7aae0c69280c60208c60148c69280c57a20c562a8c56218c561c0c502a0c5aae8c4aae0c46248c461c0c4aae8c3aae0c39280c37a78c37a20c362d0c36270c34a70c3aae8c2aae0c292b0c261c0c24ad0c21a48c2aae8c1aae0c192d8c19280c17ab0c14ad0c14a70c119e8c119e0c101e0c17a20c062a8c061c0c04a10c03210c01aa8c0aae0bf92b0bf9280bf6248bf6208bf61c0bf4ad0bf1a48bf0188bd0088bdaae0bb6300ba3300ba1b00baaae0b69280b60088b61b00b5aae0af9280af7a20afaae0ae9280ae7a20ae61c0ae4a70aeaae0ad9280ad7a20ad61c0ad4ad0ad4a70adaae0ac9280ac7a20ac62d0ac6270ac4ad0ac4a70ac7a20ab62a8ab61c0ab4960ab1aa8ab02a0abaae0aa92b0aa6248aa61c0aa4960aa1a48aa0270a901f0a90130a90278a80218a801f8a801b8a80198a80138a80098a8aae0a79280a762a8a732a8a79288a69280a69280a57a20a54aa0a532a8a532a0a51aa0a5aae0a49280a47ad0a46270a461c0a4aae0a392b0a33248a3aae0a29280a27ab0a202d0a20270a29288a19280a17a78a17a20a10278a10218a101b8a10098a19280a07a20a062a8a061c0a01aa0a0aae09f92809f7a209f62d09f4a709faae09e92b09e62489e61c09eaae09d92809d7ab09daae09c92809c7a209c62709c4ad09c4a709caae09b92809b7a209b92889a92809a7a789a7a209a62789a62589a62189a61c89a61c09a9280997a209962a89961c09949609932a8991aa099aae09892b09862489861c098496098324898aae0979280977ab09749609731e897aae0969280967a209662b09661f09649f096aae0926300914b009103009132a08f1aa08f00e08eaae08d92808d00e88d19a08baae08a92808a7a208aab00871aa0876240863240861a4086024086194085627084194084aae0829280827a208261c082aae08092808062488061c08049608031008032607e31a07b9280797a207961c07949987949607902707901f07900c87901907800e07800e8774b08763300761b0076aae075aae07392807319a072aae070928070aae06f92806f7a206f7b086e7b006e61e86e33006e1b006e7a486d4ad06d19506d19486d19406dab106c7aa86c7aa06c61e86c32a06c1aa06c93106b7a486b63106b4b306b4ad06baae86aaae06a92d86a92806a7ab86a7a206a62b06a62706a4ad86a4a786a49606a63106962d0694b30694ad069194069624068aae0679280677a206761e86761c067020867aae0669280667a206661e86661c06649e86649986649606632706632086631006618f066c340654b086549e86532a0650300657a206462486461c06449606431986431006402a064624863332063aae0629280627a206261c0624960621a706218a062aae06149e861aae06092b06092806061c06049606031386031006062485f1b205f7a485e63105e61e05e4a505e4a405e49f05e33105e1b305e1b105e1ad05e19f05e01805e31a05d7a485c62485c31b05c01905caae05b92805b61e85b61c05b49e85b49605b32b05b02b05b02705b01905a330058aae0574b00563300560300564aa854aae0529280527b085132404e02404e63104daae04b92804b7a204b00e04a00e849aae0476300463300460300461a004532a04400e043aae04292804200e84219a04119a040aae03f92803f7a203faae03e92803e7a203eaae03d92803d7a203d61c03daae03c92803c7a203c61e83c61c03c49903c49603c31483c31003c7a203a62a83a61c03a49603a31003aaae0399280397a203961c03931f0391a7039aae03792b03792803762483761c03749603731303731003719903731e036aae0359280357a203561c0351a7035aae0349280347a203461c03431f03402b03401f03402703301f03301303302783202183201f832019832015832013832aae03192803162a83132a83192883092803092802f7a202f4aa02f32a82f32a02f1aa02faae02e92802e7ad02e62702e61c02eaae02d92b02d32482daae02c92802c7ab02c02d02c02702c92882b92802b7a782b7a202b02782b02182b01582baae02a92802a7a202a4a702aaae0299280297a20294ad0294a70299288289280287a78287a202862782862582862182861c82861c0289280277a202762a82761c027496027aae0269280267a202661c0264ad026327026310026aae02592b02562482561c025496025aae0249280247ab02449e02449602419e024aae0239280237a202361c0234ab0234a702332d02332b023327023310023aae0229280227a20224ab0224a70224a102232d02232702200e022aae0219280217a202161c0214ab02149f02149902102d0210270219288209280207a78207a202062782062582062182061c82061c0204a582049982049602002782002182001b82002781f02701f02181f01f01f01b81f01581f01301f00d01f02781e02181e01f81e01b81e01981e01581e01381e00d81eaae01d92801d62b81d62a81d4ab81d32b81d32a81d1ab81d1aa81d92881c92801c92801b7a201b4aa01b32a81b32a01b1aa81b1aa01b02a01baae81aaae01a92d81a92801a7ad01a62781a62701a61c81a61c01a49b81a49981a31b81a31981a19981aaae819aae01992b0193248191a4819aae818aae01892d8189280187ab01802d0180270189288179280177a78177a201702781702181701b8170158179280167a201662a81662581662181661c81661c01632a81632a01602a016aae815aae01592d8159280157ad8157ab8157a78157a28157a201562d0154a7015aae814aae01492b01462d81462b81462481461c81461c014324814aae813aae01392d8139280137ab01331e813aae812aae01292d8129280127ab8127a20126270124ad0124a7012aae811aae01192d8119280117ad8117ab8117a78117a28117a20119288109280107a78107a201062781062581062181061c81061c01092800f7a200f62a80f62580f62180f61c80f61c00f4a580f4a180f49b80f49980f49680f49600f1aa80faae80eaae00e92d80e92800e7ad80e7ab80e7a780e7a280e7a200e62d80e62b80e62780e62180e61f80e61c80e61c00e4ad00e32780e32700e32180e31b80e31000eaae80daae00d92b00d62d80d62b80d62480d61c80d61c00d4ad80d4ab80d49b80d49980d49680d49600d1a480daae80caae00c92d80c92800c7ab00c4ad80c4ab80c4a780c49e00c49680c49600c19e80c19e00c01e00caae80baae00b92d80b92800b7ab80b7a200b62d80b62b80b62780b61f80b61c80b61c00b4ab00b4a700b32d80b32d00b32b00b32780b32700b31b80b31000baae80aaae00a92d80a92800a7ad80a7ab80a7a780a7a280a7a200a62b00a61f00aaae809aae00992d8099280097ad8097ab8097a78097a28097a200962d0096270094ab0094a70094a100932d009327009aae808aae00892d8089280087ad8087ab8087a78087a28087a200862d80862b80862780862180861f80861c80861c0084ab00849f00849900802d0080270089288079280077a78077a200762780762580762180761c80761c0074a78074a58074a180749b80749980749680749600702780702180701b807015807aae806aae00692d8069280067ad8067ab8067a78067a28067a200662b80661f80661c0064ad8064ab8064a78064a180649f8064998064968064960061a78061a70061a180619f80619980619580619380618a80618a006aae805aae00592d8059280057ab8057a200562b80561f80561e80561c0054ad8054ab8054a780549f80549e80549980549680549600532b0051ad8051ad0051ab8051ab0051a78051a700519980519580519380518a80518a005aae804aae00492d8049280047ad8047ab8047a78047a28047a20044ad8044ab8044a78044a180449f804496804496004aae803aae00392d8039280037ad8037ab8037a78037a28037a200362b80361f80361c00349900349600331f0031ad8031ad0031ab0031a78031a70031a180319f00318a0039288029280027a78027a200262780262580262180261c80261c0024a580249980249600232780232580232180231b8023198023138023108023100029288019280017a78017a200162780162580162180161c80161c0014a78014a58014a180149b80149980149680149600132780132580132180131b8013198013158013138013108013100011a580119980119380118d80118a00103f800 i
def f7Tags := dagTraceTags f7Mask 97 (dagTagBases f7Stock 0x7bb1ffe73dff37d87e0c183015060de30c274397c49912240d5be09f7df27eb9f0fcf9f3f09cc8437ce3499e641dbb70fceb7647da934a4f235ffdbb128acd211bf50fcc2ebef323f7e747d0811ac5e041dc36f2db 0x7fb11a7bffd015d07c081020002600c200074117001810201d64c19b3d764ea0e0dcb972f03dc0637ce5488e3015ab50bde3d44f50835ece225df9b30283752119d10fcc2e9e7221f2af67f0031ac5a041dc16b25a 97) 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 1866 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 1866 f7States f7Moves f7Links 0 token s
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
theorem f7Blk_288 : treeBlock 288 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_320 : treeBlock 320 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_352 : treeBlock 352 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_384 : treeBlock 384 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_416 : treeBlock 416 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_448 : treeBlock 448 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_480 : treeBlock 480 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_512 : treeBlock 512 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_544 : treeBlock 544 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_576 : treeBlock 576 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_608 : treeBlock 608 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_640 : treeBlock 640 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_672 : treeBlock 672 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_704 : treeBlock 704 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_736 : treeBlock 736 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_768 : treeBlock 768 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_800 : treeBlock 800 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_832 : treeBlock 832 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_864 : treeBlock 864 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_896 : treeBlock 896 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_928 : treeBlock 928 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_960 : treeBlock 960 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_992 : treeBlock 992 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1024 : treeBlock 1024 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1056 : treeBlock 1056 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1088 : treeBlock 1088 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1120 : treeBlock 1120 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1152 : treeBlock 1152 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1184 : treeBlock 1184 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1216 : treeBlock 1216 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1248 : treeBlock 1248 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1280 : treeBlock 1280 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1312 : treeBlock 1312 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1344 : treeBlock 1344 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1376 : treeBlock 1376 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1408 : treeBlock 1408 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1440 : treeBlock 1440 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1472 : treeBlock 1472 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1504 : treeBlock 1504 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1536 : treeBlock 1536 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1568 : treeBlock 1568 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1600 : treeBlock 1600 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1632 : treeBlock 1632 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1664 : treeBlock 1664 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1696 : treeBlock 1696 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1728 : treeBlock 1728 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1760 : treeBlock 1760 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1792 : treeBlock 1792 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1824 : treeBlock 1824 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1856 : treeBlock 1856 10 f7Check = true := by decide +kernel
theorem f7Mrg_0_0 : treeBlock 0 64 f7Check = true := @treeBlock_merge 0 32 32 f7Check f7Blk_0 f7Blk_32
theorem f7Mrg_0_64 : treeBlock 64 64 f7Check = true := @treeBlock_merge 64 32 32 f7Check f7Blk_64 f7Blk_96
theorem f7Mrg_0_128 : treeBlock 128 64 f7Check = true := @treeBlock_merge 128 32 32 f7Check f7Blk_128 f7Blk_160
theorem f7Mrg_0_192 : treeBlock 192 64 f7Check = true := @treeBlock_merge 192 32 32 f7Check f7Blk_192 f7Blk_224
theorem f7Mrg_0_256 : treeBlock 256 64 f7Check = true := @treeBlock_merge 256 32 32 f7Check f7Blk_256 f7Blk_288
theorem f7Mrg_0_320 : treeBlock 320 64 f7Check = true := @treeBlock_merge 320 32 32 f7Check f7Blk_320 f7Blk_352
theorem f7Mrg_0_384 : treeBlock 384 64 f7Check = true := @treeBlock_merge 384 32 32 f7Check f7Blk_384 f7Blk_416
theorem f7Mrg_0_448 : treeBlock 448 64 f7Check = true := @treeBlock_merge 448 32 32 f7Check f7Blk_448 f7Blk_480
theorem f7Mrg_0_512 : treeBlock 512 64 f7Check = true := @treeBlock_merge 512 32 32 f7Check f7Blk_512 f7Blk_544
theorem f7Mrg_0_576 : treeBlock 576 64 f7Check = true := @treeBlock_merge 576 32 32 f7Check f7Blk_576 f7Blk_608
theorem f7Mrg_0_640 : treeBlock 640 64 f7Check = true := @treeBlock_merge 640 32 32 f7Check f7Blk_640 f7Blk_672
theorem f7Mrg_0_704 : treeBlock 704 64 f7Check = true := @treeBlock_merge 704 32 32 f7Check f7Blk_704 f7Blk_736
theorem f7Mrg_0_768 : treeBlock 768 64 f7Check = true := @treeBlock_merge 768 32 32 f7Check f7Blk_768 f7Blk_800
theorem f7Mrg_0_832 : treeBlock 832 64 f7Check = true := @treeBlock_merge 832 32 32 f7Check f7Blk_832 f7Blk_864
theorem f7Mrg_0_896 : treeBlock 896 64 f7Check = true := @treeBlock_merge 896 32 32 f7Check f7Blk_896 f7Blk_928
theorem f7Mrg_0_960 : treeBlock 960 64 f7Check = true := @treeBlock_merge 960 32 32 f7Check f7Blk_960 f7Blk_992
theorem f7Mrg_0_1024 : treeBlock 1024 64 f7Check = true := @treeBlock_merge 1024 32 32 f7Check f7Blk_1024 f7Blk_1056
theorem f7Mrg_0_1088 : treeBlock 1088 64 f7Check = true := @treeBlock_merge 1088 32 32 f7Check f7Blk_1088 f7Blk_1120
theorem f7Mrg_0_1152 : treeBlock 1152 64 f7Check = true := @treeBlock_merge 1152 32 32 f7Check f7Blk_1152 f7Blk_1184
theorem f7Mrg_0_1216 : treeBlock 1216 64 f7Check = true := @treeBlock_merge 1216 32 32 f7Check f7Blk_1216 f7Blk_1248
theorem f7Mrg_0_1280 : treeBlock 1280 64 f7Check = true := @treeBlock_merge 1280 32 32 f7Check f7Blk_1280 f7Blk_1312
theorem f7Mrg_0_1344 : treeBlock 1344 64 f7Check = true := @treeBlock_merge 1344 32 32 f7Check f7Blk_1344 f7Blk_1376
theorem f7Mrg_0_1408 : treeBlock 1408 64 f7Check = true := @treeBlock_merge 1408 32 32 f7Check f7Blk_1408 f7Blk_1440
theorem f7Mrg_0_1472 : treeBlock 1472 64 f7Check = true := @treeBlock_merge 1472 32 32 f7Check f7Blk_1472 f7Blk_1504
theorem f7Mrg_0_1536 : treeBlock 1536 64 f7Check = true := @treeBlock_merge 1536 32 32 f7Check f7Blk_1536 f7Blk_1568
theorem f7Mrg_0_1600 : treeBlock 1600 64 f7Check = true := @treeBlock_merge 1600 32 32 f7Check f7Blk_1600 f7Blk_1632
theorem f7Mrg_0_1664 : treeBlock 1664 64 f7Check = true := @treeBlock_merge 1664 32 32 f7Check f7Blk_1664 f7Blk_1696
theorem f7Mrg_0_1728 : treeBlock 1728 64 f7Check = true := @treeBlock_merge 1728 32 32 f7Check f7Blk_1728 f7Blk_1760
theorem f7Mrg_0_1792 : treeBlock 1792 64 f7Check = true := @treeBlock_merge 1792 32 32 f7Check f7Blk_1792 f7Blk_1824
theorem f7Mrg_1_0 : treeBlock 0 128 f7Check = true := @treeBlock_merge 0 64 64 f7Check f7Mrg_0_0 f7Mrg_0_64
theorem f7Mrg_1_128 : treeBlock 128 128 f7Check = true := @treeBlock_merge 128 64 64 f7Check f7Mrg_0_128 f7Mrg_0_192
theorem f7Mrg_1_256 : treeBlock 256 128 f7Check = true := @treeBlock_merge 256 64 64 f7Check f7Mrg_0_256 f7Mrg_0_320
theorem f7Mrg_1_384 : treeBlock 384 128 f7Check = true := @treeBlock_merge 384 64 64 f7Check f7Mrg_0_384 f7Mrg_0_448
theorem f7Mrg_1_512 : treeBlock 512 128 f7Check = true := @treeBlock_merge 512 64 64 f7Check f7Mrg_0_512 f7Mrg_0_576
theorem f7Mrg_1_640 : treeBlock 640 128 f7Check = true := @treeBlock_merge 640 64 64 f7Check f7Mrg_0_640 f7Mrg_0_704
theorem f7Mrg_1_768 : treeBlock 768 128 f7Check = true := @treeBlock_merge 768 64 64 f7Check f7Mrg_0_768 f7Mrg_0_832
theorem f7Mrg_1_896 : treeBlock 896 128 f7Check = true := @treeBlock_merge 896 64 64 f7Check f7Mrg_0_896 f7Mrg_0_960
theorem f7Mrg_1_1024 : treeBlock 1024 128 f7Check = true := @treeBlock_merge 1024 64 64 f7Check f7Mrg_0_1024 f7Mrg_0_1088
theorem f7Mrg_1_1152 : treeBlock 1152 128 f7Check = true := @treeBlock_merge 1152 64 64 f7Check f7Mrg_0_1152 f7Mrg_0_1216
theorem f7Mrg_1_1280 : treeBlock 1280 128 f7Check = true := @treeBlock_merge 1280 64 64 f7Check f7Mrg_0_1280 f7Mrg_0_1344
theorem f7Mrg_1_1408 : treeBlock 1408 128 f7Check = true := @treeBlock_merge 1408 64 64 f7Check f7Mrg_0_1408 f7Mrg_0_1472
theorem f7Mrg_1_1536 : treeBlock 1536 128 f7Check = true := @treeBlock_merge 1536 64 64 f7Check f7Mrg_0_1536 f7Mrg_0_1600
theorem f7Mrg_1_1664 : treeBlock 1664 128 f7Check = true := @treeBlock_merge 1664 64 64 f7Check f7Mrg_0_1664 f7Mrg_0_1728
theorem f7Mrg_1_1792 : treeBlock 1792 74 f7Check = true := @treeBlock_merge 1792 64 10 f7Check f7Mrg_0_1792 f7Blk_1856
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_2_256 : treeBlock 256 256 f7Check = true := @treeBlock_merge 256 128 128 f7Check f7Mrg_1_256 f7Mrg_1_384
theorem f7Mrg_2_512 : treeBlock 512 256 f7Check = true := @treeBlock_merge 512 128 128 f7Check f7Mrg_1_512 f7Mrg_1_640
theorem f7Mrg_2_768 : treeBlock 768 256 f7Check = true := @treeBlock_merge 768 128 128 f7Check f7Mrg_1_768 f7Mrg_1_896
theorem f7Mrg_2_1024 : treeBlock 1024 256 f7Check = true := @treeBlock_merge 1024 128 128 f7Check f7Mrg_1_1024 f7Mrg_1_1152
theorem f7Mrg_2_1280 : treeBlock 1280 256 f7Check = true := @treeBlock_merge 1280 128 128 f7Check f7Mrg_1_1280 f7Mrg_1_1408
theorem f7Mrg_2_1536 : treeBlock 1536 256 f7Check = true := @treeBlock_merge 1536 128 128 f7Check f7Mrg_1_1536 f7Mrg_1_1664
theorem f7Mrg_3_0 : treeBlock 0 512 f7Check = true := @treeBlock_merge 0 256 256 f7Check f7Mrg_2_0 f7Mrg_2_256
theorem f7Mrg_3_512 : treeBlock 512 512 f7Check = true := @treeBlock_merge 512 256 256 f7Check f7Mrg_2_512 f7Mrg_2_768
theorem f7Mrg_3_1024 : treeBlock 1024 512 f7Check = true := @treeBlock_merge 1024 256 256 f7Check f7Mrg_2_1024 f7Mrg_2_1280
theorem f7Mrg_3_1536 : treeBlock 1536 330 f7Check = true := @treeBlock_merge 1536 256 74 f7Check f7Mrg_2_1536 f7Mrg_1_1792
theorem f7Mrg_4_0 : treeBlock 0 1024 f7Check = true := @treeBlock_merge 0 512 512 f7Check f7Mrg_3_0 f7Mrg_3_512
theorem f7Mrg_4_1024 : treeBlock 1024 842 f7Check = true := @treeBlock_merge 1024 512 330 f7Check f7Mrg_3_1024 f7Mrg_3_1536
theorem f7Mrg_5_0 : treeBlock 0 1866 f7Check = true := @treeBlock_merge 0 1024 842 f7Check f7Mrg_4_0 f7Mrg_4_1024
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 1866 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d8Lower) d5Lower) d4Lower) d3Lower) d2Lower) c11Lower) c10Lower) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 12 := by
  apply lowerDag (width := 128) _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Mrg_5_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [f7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def raw7 : List (BitVec (2 ^ 7)) :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000]

def goal7 : BitVec (2 ^ 7) := 0xfffffffff888a080fccc0000f8000000

def target7 : (Fin 7 → Bool) → Bool :=
  fun x => (340282366918627755254307871624754364416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.and, [0, 1]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.and, [9, 2]⟩,
  ⟨.or, [10, 4]⟩,
  ⟨.or, [9, 5]⟩,
  ⟨.and, [1, 12]⟩,
  ⟨.and, [8, 3]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.and, [15, 11]⟩,
  ⟨.and, [5, 6]⟩,
  ⟨.or, [16, 17]⟩
], 18⟩

theorem hRaw7 : hcsCheckPow (fun r => (raw7.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem tableIndex_eq_bits : ∀ {k : Nat} (x : Fin k → Bool),
    PEqualNP.MetaComplexity.tableIndex x = hcsBitsNat x
  | 0, x => by simp [PEqualNP.MetaComplexity.tableIndex, hcsBitsNat]
  | k + 1, x => by
    simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ, hcsBitsNat, Fin.val_zero,
      Nat.pow_zero, Fin.val_succ, Nat.pow_succ]
    have ih := tableIndex_eq_bits (fun i : Fin k => x i.succ)
    simp only [PEqualNP.MetaComplexity.tableIndex] at ih
    rw [← ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i.succ = true <;> simp [h, Nat.mul_comm]

theorem tableIndex_testBit (r : Nat) (hr : r < 128) :
    PEqualNP.MetaComplexity.tableIndex (fun j : Fin 7 => r.testBit j.val) = r := by
  rw [tableIndex_eq_bits]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact hcsBitsNat_testBit (fun j : Fin 7 => r.testBit j.val) ⟨i, hi⟩
  · have hpow : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : hcsBitsNat (fun j : Fin 7 => r.testBit j.val) < 2 ^ i :=
      Nat.lt_of_lt_of_le (hcsBitsNat_lt _) hpow
    have h2 : r < 2 ^ i :=
      Nat.lt_of_lt_of_le (show r < 2 ^ 7 from hr) hpow
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem hGoal7_at (r : Nat) (hr : r < 128) :
    (goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) = true := by
  rw [target7, tableIndex_testBit r hr]
  have h : (340282366918627755254307871624754364416 : ℕ) = goal7.toNat := by decide +kernel
  rw [h, BitVec.getLsbD, beq_self_eq_true]

theorem hcsCheckPow_of_forall {P : Nat → Bool} :
    ∀ (k s : Nat), (∀ r, s ≤ r → r < s + 2 ^ k → P r = true) → hcsCheckPow P k s = true
  | 0, s, h => h s (Nat.le_refl _) (by omega)
  | k + 1, s, h => by
    simp only [hcsCheckPow, Bool.and_eq_true]
    exact ⟨hcsCheckPow_of_forall k s (fun r h1 h2 => h r h1 (by rw [Nat.pow_succ]; omega)),
           hcsCheckPow_of_forall k (s + 2 ^ k) (fun r h1 h2 => h r (by omega) (by rw [Nat.pow_succ]; omega))⟩

theorem hGoal7 : hcsCheckPow (fun r => goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) 7 0 = true :=
  hcsCheckPow_of_forall 7 0 (fun r _ hr => hGoal7_at r hr)

theorem witness_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target7 12 :=
  ⟨witness, witness_fan, by decide +kernel, hcsWitnessEval (n := 7) raw7 goal7 witness target7 witness_fan hRaw7 hGoal7 (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem rootLower : Lower (fullMask (2 ^ 7)) (raw7.map BitVec.toNat) goal7.toNat 12 :=
  hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower

set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target7 t → 12 ≤ t :=
  fun t ht => hcsLower (n := 7) raw7 goal7 12 target7 hRaw7 hGoal7 rootLower t ht

end PEqualNP.Outside.V_meta_113141__k12_aux

theorem PEqualNP.Outside.V_meta_113141__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918627755254307871624754364416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918627755254307871624754364416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_113141__k12_aux.upper, PEqualNP.Outside.V_meta_113141__k12_aux.lower⟩
