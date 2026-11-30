import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110867__k11_aux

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
def d0Goal : Word := 0x11111000101000001100000000000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [43088, 290864, 553000, 815128, 1091604]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[108, 60, 84, 92, 56, 112, 116, 120, 124, 108, 60, 84, 28, 44, 48, 52, 76, 80, 88, 100, 104, 20, 40, 96], rfl⟩
def d0Sample : DagSample := (0x181c0a07026170586c261b08854321b0d06c0e170383c160f0683c2c17028540c0e05038180e0a054, 18)
def d0Links : DagLinks := dagLookupLinks 0x4081020408100781 0x3e1c1a4b0ac404326198a080c82010001f 7 3 12 4 1 5
def d0Data : Forest := fun i => decodeNode 1 13 0xc38c96588264d314819402203e i
def d0Tags := dagTraceTags d0Mask 18 (dagTagBases d0Stock 0x3fe31db73b93ff3bfb8fff1 0x1bc219331b037b39eb0fbd0 18) 6 d0Data
def d0States := dagTrace d0Mask d0Stock 6 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNode d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 8 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 6 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 8 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 8 d0Check = true := by decide +kernel
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 8 d0States d0Moves d0Links 0) d0Stock 6 = true := d0RootAll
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
def d1Goal : Word := 0x44444040404000004400000000000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [44114, 291890, 554026, 816154, 1092630]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[58, 62, 86, 94, 102, 110, 114, 122, 118, 126, 58, 62, 30, 46, 50, 54, 70, 78, 82, 90, 98, 106, 22, 38], rfl⟩
def d1Sample : DagSample := (0x6472171b89c6e27178d46e131988c6623158c4660f1783c3e170f86c3e2d1782c560d0e8543a190e8a456, 19)
def d1Links : DagLinks := dagLookupLinks 0x1309848622f2783c1e0f061b0180c058ac03401 0xf02438090f62438c90d63030cc0b0242ccd0ac38264b086271d880633614c98431a0cc50203204020001f 9 4 12 5 1 6
def d1Data : Forest := fun i => decodeNode 4 16 0x624c324c630733073343c38192c1627162013361326131a131410321008101f0 i
def d1Tags := dagTraceTags d1Mask 19 (dagTagBases d1Stock 0x7fe31eeb9d22ffde1f73fff1 0x1dc21cc98d00dede1d63bbd0 19) 6 d1Data
def d1States := dagTrace d1Mask d1Stock 6 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNode d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 16 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 6 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 16 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Blk_0 : treeBlock 0 16 d1Check = true := by decide +kernel
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 16 d1States d1Moves d1Links 0) d1Stock 6 = true := d1RootAll
theorem d1Known : Known d1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Lower : Lower d1Mask d1Stock d1Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ d1Autos _ _ _ d1Known _ d1Roots d1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d1Fact : Bound := (d1Mask, d1Stock, 7, d1Goal)

def d2Mask : Word := 0x50505050505050505050505050505050
def d2Goal : Word := 0x50505040505000005000000000000000
def d2Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [52324, 292916, 555052, 817180, 1091604]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[60, 62, 102, 108, 92, 94, 84, 86, 110, 116, 118, 124, 100, 30, 44, 46, 52, 54, 70, 76, 78, 28, 22, 38], rfl⟩
def d2Sample : DagSample := (0x161b04c660f178986c23158385c231988854321b02c560f0f85c3e1b0f828540e0f0583c1a0f0c866, 18)
def d2Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e17034582c058ac03401 0x700c30091a020c32459922b0e132588620399318c50a0644026180f080482010001f 9 4 12 4 1 6
def d2Data : Forest := fun i => decodeNode 4 16 0x18e010632453243c38192c16201326131410321026101e10121008101f0 i
def d2Tags := dagTraceTags d2Mask 18 (dagTagBases d2Stock 0x3ff11d2bbcb5feb4bb9a9e1 0x6e01c099c91bab4331a9e0 18) 6 d2Data
def d2States := dagTrace d2Mask d2Stock 6 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNode d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 15 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 6 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 15 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 15 d2Check = true := by decide +kernel
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 15 d2States d2Moves d2Links 0) d2Stock 6 = true := d2RootAll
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

def d3Mask : Word := 0x550055005500550055005500550055
def d3Goal : Word := 0x550040005000000000000000000000
def d3Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [52324, 305232, 567364, 838726, 1091604]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[102, 86, 84, 112, 114, 116, 118, 102, 86, 84, 112, 114, 70, 80, 82, 98, 100, 52, 54, 68, 20, 22, 38, 96], rfl⟩
def d3Sample : DagSample := (0x6070311c84c66291c8c070311982c56281c08c5629158285423198885428150c866, 15)
def d3Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d3Data : Forest := fun i => decodeNode 1 6 0x3e i
def d3Tags := dagTraceTags d3Mask 15 (dagTagBases d3Stock 0x7ffffd13b7d89bfbb69 0x2eefec0326c88aebb68 15) 5 d3Data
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

def d4Mask : Word := 0x55555555000000005555555500000000
def d4Goal : Word := 0x55555040000000005500000000000000
def d4Stock : List Word := [0x44444444000000004444444400000000, 0x50505050000000005050505000000000, 0x55005500000000005500550000000000, 0x55550000000000005555000000000000, 0x55555555000000000000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [52324, 314466, 553008, 815144, 1100838]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[102, 108, 60, 62, 56, 58, 110, 112, 114, 116, 118, 120, 100, 46, 48, 50, 52, 54, 98, 44, 104, 106, 38, 40], rfl⟩
def d4Sample : DagSample := (0xc86c181c05c3e1b0f85c6e160f0683c351b8586c150e8643a341b04c66140e0603831198c866, 17)
def d4Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d4Data : Forest := fun i => decodeNode 1 6 0x3e i
def d4Tags := dagTraceTags d4Mask 17 (dagTagBases d4Stock 0x1933376665ffb2fe6672d3 0x10223522216ea2fa2272d2 17) 5 d4Data
def d4States := dagTrace d4Mask d4Stock 5 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNode d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 1 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 5 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 1 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 1 d4Check = true := by decide +kernel
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 1 d4States d4Moves d4Links 0) d4Stock 5 = true := d4RootAll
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

def d5Mask : Word := 0x55555555555555550000000000000000
def d5Goal : Word := 0x55555040505000000000000000000000
def d5Stock : List Word := [0x44444444444444440000000000000000, 0x50505050505050500000000000000000, 0x55005500550055000000000000000000, 0x55550000555500000000000000000000, 0x55555555000000000000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [52324, 305232, 579684, 829508, 1100870]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[102, 108, 92, 94, 84, 86, 110, 112, 114, 120, 122, 116, 100, 76, 78, 80, 82, 88, 90, 98, 70, 104, 106, 68], rfl⟩
def d5Sample : DagSample := (0x321c0c466281c09c5e2d1789c6e26170b05c261b08c56291588c6622150c86c28150c866, 16)
def d5Links : DagLinks := dagLookupLinks 0x119 0x3c1f 3 1 5 2 1 3
def d5Data : Forest := fun i => decodeNode 1 6 0xe7e i
def d5Tags := dagTraceTags d5Mask 16 (dagTagBases d5Stock 0xe495bb6a1f845fff5c71 0xc00529221f8096dd5c70 16) 5 d5Data
def d5States := dagTrace d5Mask d5Stock 5 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNode d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 2 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 5 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 2 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 2 d5Check = true := by decide +kernel
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 2 d5States d5Moves d5Links 0) d5Stock 5 = true := d5RootAll
theorem d5Known : Known d5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Lower : Lower d5Mask d5Stock d5Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d5Autos _ _ _ d5Known _ d5Roots d5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d5Fact : Bound := (d5Mask, d5Stock, 6, d5Goal)

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555040505000005500000000000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [52324, 305232, 553008, 815144, 1077272, 1353748]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact]
def c0Chart : Option RowChart := some ⟨[102, 108, 60, 62, 84, 86, 92, 94, 56, 58, 110, 112, 100, 30, 44, 46, 48, 50, 52, 54, 70, 76, 78, 80], rfl⟩
def c0Sample : DagSample := (0x19198a070301c04c66221508c66321b06070311983c5e0f0f85c3e1b0f8b45e0e170383c160f0683c2c1702c560d0e8543a190e8a4560a1503038140e0603828150c866, 30)
def c0Links : DagLinks := dagLookupLinks 0xdc370dc370d8760d8360d8351d4350d4350d4341d0331c8720c4710c42d4a8e6490a22881d565190514c806c01 0x88cf1019e2063c44c5084ca1061e1ff44398706a4f8bc961d93d32c784cd20ffa21bc382d258498f8f314113483be9440d28e7a21bc3831264564b07b1f1af443387c624b0719f17f442d870564b06b1f140322787a4b0e08c9e909331f258398c86b100c31417e882b0fc4e1c0893f0f2661a4b42c960463206c5609880099f0003f 10 4 12 6 1 6
def c0Data : Forest := fun i => decodeNode 5 17 0x31448ca23878ff44531427d291e886c3837a2170f8b2585f441e1c0e4b060643c3d161c0a4f45266292c13190988046282f440e1f870e0327e19330c96864b02c64162b0b1004cf8207e0 i
def c0Tags := dagTraceTags c0Mask 30 (dagTagBases c0Stock 0xffc6318fdee739d697ffff809ffb9c9efff18e53f07c1 0x6e84210ece6318dc16f7bd801deb181e7bd08653f07c0 30) 8 c0Data
def c0States := dagTrace c0Mask c0Stock 8 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNode c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 35 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 8 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 35 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_0 : treeBlock 0 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_32 : treeBlock 32 3 c0Check = true := by decide +kernel
theorem c0Mrg_0_0 : treeBlock 0 35 c0Check = true := @treeBlock_merge 0 32 3 c0Check c0Blk_0 c0Blk_32
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 35 c0States c0Moves c0Links 0) c0Stock 8 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 9, c0Goal)

def d6Mask : Word := 0x22222222222222222222222222222222
def d6Goal : Word := 0x22222200202000002200000000000000
def d6Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [43601, 291377, 553513, 815641, 1092117]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[57, 61, 85, 93, 105, 109, 113, 117, 121, 125, 57, 61, 29, 41, 45, 49, 53, 77, 81, 89, 97, 101, 21, 69], rfl⟩
def d6Sample : DagSample := (0xa271169b49a6d26974ca6d149a4926922954c2690e9743a3d168f46a3d2c9742a550c8e45239188e4a255, 19)
def d6Links : DagLinks := dagLookupLinks 0x1309848622f2783c1e0f070b81c0b3582c03401 0xf01838060f62438c60b028364c0c3242c060ac38264b086331d880632614c5040320c0a8201a04020001f 9 4 12 5 1 6
def d6Data : Forest := fun i => decodeNode 4 16 0x624c318c930432440184c38192c16331620132613141032102a101a1008101f0 i
def d6Tags := dagTraceTags d6Mask 19 (dagTagBases d6Stock 0x7fe31eeb9d22ffdfbf73cbf1 0x5dc214c98d00dedd9d63cbd0 19) 6 d6Data
def d6States := dagTrace d6Mask d6Stock 6 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNode d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 16 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 6 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 16 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Blk_0 : treeBlock 0 16 d6Check = true := by decide +kernel
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 16 d6States d6Moves d6Links 0) d6Stock 6 = true := d6RootAll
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

def d7Mask : Word := 0x88888888888888888888888888888888
def d7Goal : Word := 0x88888880808000008800000000000000
def d7Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [44627, 292403, 554539, 816667, 1093143]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[59, 63, 87, 95, 103, 107, 115, 111, 119, 123, 127, 59, 99, 43, 47, 51, 55, 71, 79, 83, 91, 31, 39, 27], rfl⟩
def d7Sample : DagSample := (0xb63b1b99cb66b0f95c9e672795c5e6b0f8ec5e3b199cca673319cc6e3b159ac966b2797c4e672399c8e57319acc6670f97c3e3f178fc6e3f2d97c2e570d8ec563b198eca657, 31)
def d7Links : DagLinks := dagLookupLinks 0xe607207883c40e207103881c40e207103881c40e207103881c40e207103881c40e207103881c40e207103803c00e007003801c00e007003801c00e006f07781bc0da16d03681b40da06d03681b40da06d03681b40da06d03585907c21df0ae85587a61d2067873819c0471e2071008804305d90ec07603b01a0ed00660ab21406a005002801400a00500211c0c0001 0x5601056624550305533055930540103233c530104dc384392c3d632376202731452011210085163c5033c4f03c3c3303103c3b6304e01c4dc384292c3662030332263144c01d210084b93c4a33c4903c4831c47c3c46330450304401c43c384292c3a626356202f33225314210084193c4063c3f03c3e0103dc383c9323b92c3a620393142e032380122400837c383692c356202d3322331434026210083301c32c38319313092c2f6202e3262d3142c0112b0082ac3c296302833027c382692c256202432623314220322100820c391fc381e9371d9331c92d1b92c1a637196331862b17627166211562014337133331232b11327103260f31f0e31b0d3150c3140b0370a033090320802b070270601f0501b040130300f02009010080001f 13 6 12 7 1 8
def d7Data : Forest := fun i => decodeNode 7 19 0xc49564c178082f01042022818f0f99e1f03c3e038770e0e00e9c93c366786c0f0d98e1ac3c32660640c0c80e18c382d2585a4f0ab1e1503c2a0204b0e08c991192c22c4044c50880911c381b2583588068130d01c178702a4c454960a6201464c28c5050088a00815878258c0499809c3805258098801193023140406408020161c81c380326e064cc0c968192c02c6e058cc0b158162702c4205880099b813330265604c9c09930131f0263604c54098a0103702066040c80815810270203e0406c08098100f0201204020080f80 i
def d7Tags := dagTraceTags d7Mask 31 (dagTagBases d7Stock 0x3f3bfe31ebfedb9d2bf24ffe8e3c5f72e00f7f1 0x5619bc2142dc998de2d00deefe1c1d62fc4f3d0 31) 7 d7Data
def d7States := dagTrace d7Mask d7Stock 7 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNode d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 87 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 7 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 87 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_32 : treeBlock 32 32 d7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_64 : treeBlock 64 23 d7Check = true := by decide +kernel
theorem d7Mrg_0_0 : treeBlock 0 64 d7Check = true := @treeBlock_merge 0 32 32 d7Check d7Blk_0 d7Blk_32
theorem d7Mrg_1_0 : treeBlock 0 87 d7Check = true := @treeBlock_merge 0 64 23 d7Check d7Mrg_0_0 d7Blk_64
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 87 d7States d7Moves d7Links 0) d7Stock 7 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ d7Autos _ _ _ d7Known _ d7Roots d7Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d7Fact : Bound := (d7Mask, d7Stock, 8, d7Goal)

def d8Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d8Goal : Word := 0xa0a0a080a0a00000a000000000000000
def d8Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [52837, 293429, 555565, 817693, 1092117]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[61, 63, 103, 109, 93, 95, 85, 87, 111, 117, 119, 125, 101, 31, 45, 47, 53, 55, 71, 77, 79, 29, 23, 39], rfl⟩
def d8Sample : DagSample := (0x169b44e670f97c9a6d2395c3a5d2399c8a55329b42e570f8fc5e3f1b8fc2a550e8f45a3d1a8f4ca67, 18)
def d8Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e17034582c058ac03401 0x700c30091a020c32459922b0e132588620399318c50a0644026180f080482010001f 9 4 12 4 1 6
def d8Data : Forest := fun i => decodeNode 4 16 0x18e010632453243c38192c16201326131410321026101e10121008101f0 i
def d8Tags := dagTraceTags d8Mask 18 (dagTagBases d8Stock 0x3ff11d2bbcb5feb4bb9a9e1 0x6e01c099c91bab4331a9e0 18) 6 d8Data
def d8States := dagTrace d8Mask d8Stock 6 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNode d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 15 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 6 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 15 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 15 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 15 d8States d8Moves d8Links 0) d8Stock 6 = true := d8RootAll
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

def d9Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d9Goal : Word := 0xaa008000a000000000000000000000
def d9Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [52837, 305745, 567877, 839239, 1092117]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[103, 87, 85, 113, 115, 117, 119, 103, 87, 85, 113, 115, 71, 81, 83, 99, 101, 53, 55, 69, 21, 23, 39, 97], rfl⟩
def d9Sample : DagSample := (0x6271319cc4e67299ccc2713199c2e57289c48e572995c2a552399c8a5528954ca67, 15)
def d9Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d9Data : Forest := fun i => decodeNode 1 6 0x3e i
def d9Tags := dagTraceTags d9Mask 15 (dagTagBases d9Stock 0x7ffffd13b7d89bfbb69 0x2eefec0326c88aebb68 15) 5 d9Data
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

def d10Mask : Word := 0xaaaaaaaa00000000aaaaaaaa00000000
def d10Goal : Word := 0xaaaaaa8000000000aa00000000000000
def d10Stock : List Word := [0x88888888000000008888888800000000, 0xa0a0a0a000000000a0a0a0a000000000, 0xaa00aa0000000000aa00aa0000000000, 0xaaaa000000000000aaaa000000000000, 0xaaaaaaaa000000000000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [52837, 314979, 553521, 815657, 1101351]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[103, 59, 61, 63, 57, 105, 107, 109, 113, 115, 117, 111, 99, 101, 45, 47, 49, 51, 53, 55, 97, 41, 43, 39], rfl⟩
def d10Sample : DagSample := (0xc6711b99cc269169b45e3f1b8fc566b168f46a3d149a4563b198ec4e67148e462393199cca67, 17)
def d10Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d10Data : Forest := fun i => decodeNode 1 6 0x67e i
def d10Tags := dagTraceTags d10Mask 17 (dagTagBases d10Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d10Data
def d10States := dagTrace d10Mask d10Stock 5 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNode d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 2 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 5 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 2 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 2 d10Check = true := by decide +kernel
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 2 d10States d10Moves d10Links 0) d10Stock 5 = true := d10RootAll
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

def d11Mask : Word := 0xaaaaaaaaaaaaaaaa0000000000000000
def d11Goal : Word := 0xaaaaaa80a0a000000000000000000000
def d11Stock : List Word := [0x88888888888888880000000000000000, 0xa0a0a0a0a0a0a0a00000000000000000, 0xaa00aa00aa00aa000000000000000000, 0xaaaa0000aaaa00000000000000000000, 0xaaaaaaaa000000000000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [52837, 305745, 578145, 830021, 1101383]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[103, 87, 93, 95, 85, 105, 107, 109, 113, 115, 111, 117, 99, 101, 79, 81, 83, 89, 91, 97, 71, 77, 69, 73], rfl⟩
def d11Sample : DagSample := (0xca55319c4c667269b49e5f2d97c966b26974ca6d2c97492692395cc66b2995c8e6722954c26928954ca67, 19)
def d11Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d11Data : Forest := fun i => decodeNode 1 6 0x3e i
def d11Tags := dagTraceTags d11Mask 19 (dagTagBases d11Stock 0x39555cd5543fd12f75d970f1 0x70445044443ec02664cb70f0 19) 5 d11Data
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

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaa80a0a00000aa00000000000000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [52837, 305745, 553521, 815657, 1077785, 1354261]
def c1Cuts : List Bound := [d6Fact, d7Fact, d8Fact, d9Fact, d10Fact, d11Fact]
def c1Chart : Option RowChart := some ⟨[103, 59, 61, 63, 85, 87, 93, 95, 57, 105, 107, 109, 99, 101, 41, 43, 45, 47, 49, 51, 53, 55, 71, 77], rfl⟩
def c1Sample : DagSample := (0x18954926b149ac6e3b02954163b118ec3a552c9a49a69329d4ca711a9c4ca692c9549e5d269b4c671178ecb63b1b99cca551799c9e67269746271329b44e67309c48e55319a49269289c48e67309a48a552695452693199c3e5f0f8fc5e3f1b8fcb65f0e9743a3d168f46a3d2c9742e570d8ec563b198eca6570a9543239148e4623928954ca67, 60)
def c1Links : DagLinks := dagLookupLinks 0x3f8c0fe303f8c0fe303f8c0fe303f881fe203f880fe203f880fe203f880fe107f801fe003f800fe003f800fe003f800fe003f7c1fde07f702fdc03f700fdc03f700fdc03f700fdb07f681fda03f680fda03f680fda03f680fda03f680fda03f680fda03f680fda03f680fd907f601fd803f600fd803f600fd707f5c0fd607f541fd407f4c1fd207f441fd007f3c1fcf03f3c0fcf03f3c0fce07f380fce03f380fce03f341fcd03f340fcd03f301fcc03f2c1fc90bf1c2fc607f141fc407f100fc403f100fc403f100fc403f0c1fc303f0c0fc303f081fc107f001fbe0bef41fbc07ef00fbc03eec1fba07ee02fb60becc3fb303ecc0fb303ecc0fb303ecc0fb303ecc0fb207ec41fb007ebc1faf03ebc0faf03ebc0faf03eb81fae03eb80fae03eb80fad07eb01fac03eb00fac03eb00fac03eac1fab03eac0fab03eac0faa07ea02fa707e981fa507e901fa307e881fa107e840fa103e840fa103e840fa007e800fa003e800f9f07e781f9d07e6c2f9a07e641f9807e600f960be502f910fe401f8f07e3c0f8f03e3c0f8f03e381f8d07e340f8c07e2c1f8b03e281f8907e1c2f8607e141f8407e0c1f8207e080f8203e041f8103dfc2f7f03dfc0f7e07df80f7d07df01f7c03dec1f7b03de42f7903de40f7903de01f760bdd41f7407dd00f7307dcc0f7207dc80f700bdc00f7003dc00f6f07db81f6c0bdac1f6a07da41f6807d9c1f6703d9c0f6703d981f6507d901f6307d881f6107d801f6003d782f5e03d780f5e03d741f5d03d683f5a03d680f5a03d680f5a03d680f5a03d680f5a03d680f5a03d602f5803d600f5803d600f5707d581f540bd500f5403d500f5403d500f5403d443f5007d400f4f07d381f4c0bd2c1f4b03d2c0f4a07d280f4a03d280f4a03d241f4903d240f4903d240f4903d240f4807d200f4803d1c1f4607d180f4603d0c3f4207d080f4203d041f4103d001f4003cfc1f3d0bcf40f3d03cf40f3d03cf40f3d03cf40f3d03cf01f3c03cf00f3b07cec0f3b03ce81f3907ce40f3807ce00f3803ce00f3413cc82f3107cc01f2e0bcb80f2e03cb80f2e03cb80f2b0fcac0f2a07ca41f2807c943f230bc8c0f2303c8c0f2303c803f2003c800f2003c800f1f07c7c0f1f03c781f1d07c701f190fc601f1707c5c0f1703c581f1603c541f1503c501f1403c4c1f1303c4c0f1303c4c0f1207c402f0e0bc341f0d03c301f0c03c2c1f0a07c202f0707c181f0603c180f0507c101f0307c003eff07bf03efa0bbe41ef417bcc1ef207bc02eee0bbb41eed03bb01eeb07ba03ee60bb8c3ee10bb7c2edd0bb6c2ed90bb5c2ed607b502ed307b442ecf0bb342ecd03b340ecd03b244ec807b200ec60bb0c3ec303b0c0ec10baf05eba0bae80eba03ae02eb803ae00eb317acc0eb303acc0eb207ac41eb103ac40eb007abc1eaf03ab81eae03ab80ead07aac2eab03aac0eaa07aa80eaa03aa80eaa03aa41ea903aa40ea903aa40ea903aa40ea903aa40ea903a9c2ea50ba940ea20fa802e9e0ba741e9d03a740e9c07a700e9c03a6c1e9b03a642e9807a582e940ba482e9203a480e9203a441e9103a3c2e8f03a3c0e8f03a342e8d03a340e8d03a301e8c03a2c1e8b03a2c0e8a07a280e8907a201e8707a181e8603a102e8307a081e800b9fc1e7f039fc0e7e079f80e7e039f41e7c079ec1e7b039ec0e7a079e41e79039e01e77079d81e76039d41e74079d00e720b9c02e6e0b9b41e6c079b00e6c039b00e6c039b00e6b079a03e670799c0e650b98c2e610b9783e5b0f9681e59079601e57079581e530f9481e4f0f9303e490f91c2e450b9083e41078f83e3b0f8e81e3a038e41e39038e40e38078dc1e37038d03e34038c82e2e138b80e2b0f8a81e280b8904e220b8841e21038801e1b1786c0e1b0386c0e1b0386c0e1a078602e17078581e16038580e15078540e15038501e14038482e100b8400e100383c1e0f038303e0b078281e09078201e080381c1e07038142e030b8042e00077f43dfc077f00dfc037f00dfc037f00dfc037f00dfa0b7e02df8037d43df30b7c42df1037c40df0077bc1def037bc0dee077b80dee037b80dee037b80dee037b80ded077b40dec077b00dec037a43de80779c1de01f77c1ddc0f7682dd70f7542dd30b7481dd2037402dcd0f7340dcc0772c1dca077202dc50f7101dc4037100dc4037100dc3077042dc0076fc1dbe076f02db8136d04db0136c00db0036c00dae0b6ac3daa076984da5076940da4076882da1076783d9c0b6700d9b076642d970b65c0d97036581d950764c2d900f63c1d8f036381d8e036380d8e036380d8e036380d8b0f61c4d850b6140d830b60c0d810b5fc2d7e075e06d750f5d40d74075d00d710f5c40d70075bc1d6f035bc0d6f035b42d6b0b5a81d6a0359c3d67035981d62135880d5f0f5781d5c0b56c1d5b0356c0d5b0356c0d580f5543d51135401d50035400d4e0b5380d4c0b52c1d4b0352c0d4b035242d48075200d48035200d460b50c3d410b5040d40075000d3e0b4f80d3e034e84d3a034e02d37074dc0d36074d41d35034d40d35034d40d34074c82d300b4b82d2b0f4a81d2a034a41d29034a40d29034a40d28074a00d28034a00d28034a00d28034a00d28034a00d28034a00d28034a00d28034a00d28034a00d28034a00d27074981d230f48c0d22074880d200b47c1d1f0347c0d1f034703d1a0b4680d190745c2d16074580d15074540d14074500d14034500d130744c0d130344c0d110b4440d0d134340d0d034301d0c0342c1d0a074202d08034200d08034200d07074103d04034100d04034100d03074003d00033f82cfe033f80cfd073f40cfd033f40cfd033f01cfb073e42cf8073cc5cf3033cc0cf2073bc3cef033b42cea0f3a41ce60f3941ce5033901ce4033900ce4033882cdd1736c2cd6173541cd30b3403cd00333c1cce073380ccd073340ccd033301ccc033282cca033241cc9033201cc7073142cc4073100cc30730c0cc30330c0cc30330c0cc30330c0cc10b3040cbe0f2f02cba0b2e80cba032e80cba032e02cb8032e00cb8032e00cb8032dc1cb7032d81cb6032d80cb30f2c81cb2032c41cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb1032c40cb0072bc1cae072b02caa0b2a02ca50f28c2ca2072880ca2032802c9f0727c0c9f032781c9e032780c9c0b2700c9b0726c0c990b2640c98072600c97072581c940b24c1c92072345c8d032340c8d0322c2c8b0322c0c8b0321c4c87032142c81132040c81032040c7f0b1f42c7a0f1e41c79031e40c79031e40c79031e01c78031e00c78031d43c730b1cc0c73031c42c6f0b1a07c67071942c5e1f1780c5b0f1603c4a3b1280c480b1182c45071083c41070fc2c381f0d82c35070d40c2f1b0b42c2a0f0a02c270709c0c26070980c26030980c26030980c26030980c26030884c21070783c1d070740c1d030740c1b0b0642c190305c2c170304c4c110b0383c0e030302c0a0b0280c080b0104c010effc2bfd0aff40bfc06fe43bf60efd41bf502fd40bf502fd40bf502fd01bf402fd00bf306fcc0bf10afa87be70ef981be212f784bdd06f701bd812f486bce12f302bcc02f282bc906f1c2bbe26ef80bbd06edc6baf22e752b9d02e740b9d02e740b9d02e701b9b06e642b9806e582b9602e541b9406e482b9106e401b8e0ae341b8c06e300b890ee201b8802e182b8602e141b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8502e140b8406e082b800adec5b7b02dec0b7a06ddc3b7702dd42b730adcc0b7302dcc0b710adc01b6f06dbc0b6f02db81b6c0ada82b6906da01b6802d904b6402d882b6202d841b6102d801b5d0ed6c2b590ad640b570ad503b5402d500b5402d500b5306d385b4c0ad300b4a0ad280b4612d084b3f0ecf81b3e02cf80b3d06cf01b3c02cec1b3a06ce41b3806ce00b3802ce00b3802ce00b3802cdc1b3312cc81b2e12cb80b2e02cb41b2c06cac1b2712c981b2506c901b2306c881b1e12c702b1a0ac38cb0e02c380b0b0ec242b0902c201b0706c1c0b0312c003b0002c000b0002bf82afc0abf00afb06bd46af502bd40af502bd40af502bd40af502bd40af406bc43af006bc00af002bb04aea0aba02ae802ba00ae706b942ae112b7c2add0ab701ada0ab641ad806b600ad802b543ad406b443ad102b3c2ace06b380ace02b341ac912b1c2ac702b142ac502b140ac502b140ac502b101ac402afc5abf02af42aba0eae80ab906ad83ab212abc3aaf02abc0aae06ab02aab06aac0aaa06aa02aa802aa00aa802aa00aa802aa00aa706a885aa106a7c2a952aa540a9112a2c6a8a06a145a820ea002a7b169e81a770e9d42a74069c82a69269983a640a94d1a530294c0a510a9440a4f0a93c0a4f0292c4a471291c0a450a9083a42029041a3c168f00a3c028ec1a3b028ec0a3b028ec0a3a068e41a370a8d42a35028d40a35028d01a30128b82a2e028b41a2a0e8a41a29028a40a290289c2a270289c0a27028942a211286c6a190a8601a160a8502a120a8480a0e128380a09168240a08068200a050e8140a050280059ff067f429fd027f019fa0a7e809fa027e809fa027e809f9067d059f20a7c809f00a7bc19ef027b819ea1279849e40a78c19e30278c09e20678419e10278409df0a77c09dc0e76829da0275c39d50a74839cf0e73429ca0e72809ca0272419c80672009c80271049c40270829b82a6dc19b7026cc49b3026bc49ab126ac09a90a6a409a51268449a102674499c06670099a0a65849940a6500994026347985225f8797e025f8097c0a5d86972125b0696c02590895c2256c195a06560295802560095316548194d16528394906510594306504293e0e4e4592c364a829280a494391c2646439180645c190d2a3f8f8fc0a3d868f40a3d008f4023b478df3a32d48c80e31828bb2e2e818b2222c418ab1a29468a40628828a202284189e0e250a8824a20028791e1b4c8671a180785f06150b8540214438462e11808440a100483f060f0383b060e818380a0dc18340e0c4382d120b4082c060b008290e09838240a08c18200e080082002080081f0607c081f0207428152204838100a03438052201018040200c18030200c08030200c07fc1dfdc57ed29fa447e709f64e7c941f1447c015efc17bc0dee827ae31eb807ad05eac27ab01e9857a505e94079d21e74079b09e64279805e60079705e5c079701e54278c25e2c178909e18378409e10077d1ddd487720dda4976415d3d574625cfc773919cd4473501ca8b72125c60970e29c18870601c04570005c0006fe09bc4d6ec15bb006eb05ba426e60db9806e601b8c36db21b6036d609b5026d401b4826cf0db3426cd01b2c26c909b0c66c00dafc16bf01afc06b625ad806b601ad416b501ac836b105ac406b101ac406b005ac006ae09a9886a30da8816a009a6086950da5406920da48069201a20a68801a1c167e259f8067e019dc7676059c4566f099b8166b0d9a036670599426611197446591195c26560595416550194836500991c96460590066391d8c09618618408608217f0c5f90d7b4c5ec05788a5dc1976825cf2d6f525b1316a875a90567ca59919654458d215fce573315c8156e11598855059540055001538254e01534154d01534054d01530154c01530054c0152435490152015441150c15400d4f4353c054dc5535094cc252f114b4252a0d4a4151f2947c051e0546455190146015141144c15130144c051205448051105440150e0942065060941415020d3f454fb093e814f8093dc14f7013c074ee093b804ee013b414e52139404e50139404de1d35c74cf2132464c0252d4b4b20d2b454ac0529474a111284049b1923cc4881d20c5482051ec7476151990465051844460051647444550c1442e09094941e1d05c74101d02c54061501413fe1cfd883f210fac73df30f6073d314f4813cb1cf1c43b548ed403b308ec813ab1ce4d838340e04237920dd8336e20da0635f24d5c83501cd34334814d18234018cd8a33210cc8032b1cc7cc31720c40730f04c2072f450b8532d044aed52ab40a51728a289a612525c8ed722264819c1f544759f1bc6867dd189585e8f16e305712146584b1a1165841900ec68341c0b374285208960204806a5c14590386407d9001780001 0x3e38041f24020f900107c90083e40041f24c48f903187c70083e39891f18660f680307b30183e318c1ed0048f8a0107c50083e00041ecc048f880107c40083e18031f00020f8401a7bd00e3e18c71f08038f869307a90083e124c1f04020f820287c00083de8091f00020f809307bc00d3df8049eec048f7e9307be00c3df0c61ef4c60f783307bd4983dd8c91ef1260f766247b10083dc8041ee8020f740107ba4983d500c1ee4020f729307af0083da0091ee0c60f6e0187b84983d98091ec8048f6a0187b40123d98091ec8048f680307b73123cf8041ecc060f640267b60093db1891ed4630f6a6247b43183d98cc1ed1260f643247b34983d91891ec4020f600107b00143d78041ebd260f4a3187a618c3d70071eb8c60f5c9307ad1983d698c1e84020f580107ac0083d624c1eac648f4a6307ab3123d50cc1ea0030f4e0187aa0123d524c1ea4020f506307a84983d38cc1e9cc60f400187a218c3d28c91e94c60f4c6247a51983d20cc1e94c60f486247a318e3d198c1e88c60f3c01879d00c3d08041e85260f4062479f00e3cf9891e78630f3a31879e3183ce9891e6d278f3263079419839100f1cf9278f3802479b0183cd98f1e68c60f2433c73c49e3c880f1e64048e780347983203cc24f1e61878f2e33c79749e3cb0091d14060f2a01c79500d3c800f1ce5278f1a03c7940123c600f1ce4050f2693c74301e3c980c9c4c01ce8403078719e3878031c38018e9c01c75149e3c898f1e34678e4402474a31e3c80cf1e48c50f2463479101a3a880a1e3c638f2002874a00e3c08031d58078e8203c7881953c780c9e38034f1cc3c7690083c58c79e34054f1801e78a18e3bf8031d54078e8003c78a1953c580c9e24034f14c3c78961e3c40c71e21878f0e63478418f3bd8061e18650ef401878661e3bc8031ddc018f063287853123c2a4f1e11278f0663c78461e3c1b0f1db0038ed801c6fc0143bd8cc1e08050ed601c78261e3c08c71dbc050f0001c78161e3b48041e01878ef432677f18f3ba00a9df803cefa01c77f61e3bf30f1df5260ef001a6e301a3b70071db4038ec601077c00e3bda4f1de8c78ec201c77b61e3b00071de9878ef231c77800e3bb8c71d78038ee401c75d0083bb8cd1dd8038eea93c77419e3bab0f1dcc660ee8c3c7734983b900a1dc4c78ede33c77161e371a4f1dc1260edec3c7690083b724f1db4048ed663176a198bb40cc1d84034ed801c6fc18e3ae0061dad878ece3307600123b530f1da4020ed0930767312bb100a1d7c034ecc01276549e3b224c1d8c648ec4018761498bb01899d7c64cebc02975d0143ae0071d70018eb601875a00e3ac8045c28048eb093075701238ea4c1d50078eac31c7480143ab30f1d1c020eaa31e7500153aa0079d55878ea601075461e3a98041d18038ea400c75101e3a800f1d34048e9e03275149e3a80cf1d45878e9e33075061e3a7a4c1d38038e9a33070401e3a6a4c9bf4064e9801c74b00c3a500f1d24064de603274801e3a300f1d28c78e9033c74a61e3a4a4c1d21878e8e01074649e3a298c1d15260e8802473b0143a1a4f1d0d878e8463c74249839b80a1cc8048e6c03474118e38c80a1d05878e3001074018f39a80a9cd0068e80c3c73200639e18f1ce4678e4402473f01239f24f1cc0048e7cc3c73d19e39ea4f1cbc048e7893c73601e3970091cf1878e703307210123968091cac048e5802472b01239d0ca1ced260e7463c72a00c39480c1ce5278e6a03c72801239cb0f1ce0c60e4002473849939a00c9c9c048e6e31872501239ba4c1c90030e6c63c73519e3910091cc8048e6cc3c7341983908091cd5878e686307200123998071cc8048e6400c73100e39718c1ca0660e4403c73049e3978cf1cb9264e5232572719239080c9cb5278e5863c72b01e3950ca1ca5260dba0107284993939891c80064e4c0127254983920c61c90c50e4601c722498b909899c8064ce3e02971e008b8ea4c1c6c078e3402471c01338d00c9c64078e3233c71b49e38d0091c65878e3001071700e38b24f1c55260de03186f00143778071bc0650e2801c71431e389a4f1c48038e26c3c71100e3890d01c34078e2034071249838898f1c40660dd402870f18e37080a1c3d878dc001070e18f37d80a9c3403ce1cc3c70c008386b0f1c30020df20286f701436d0071b64050e1663c70b31a37f8cf1c10048e0a01870a01237918c5c24c4ae1062470718d37e00c9c18034df400e70519438224c5bf464ce0601170249e37c8061c09878e0233c6f800c380a4f1bdc030dda3287000123750ca1bfd278df603c6ff61e37f0ca1bf4048df633c6fc19437db0f1be0c80df43286f949e37c18c1bdc678db26286e919837b24c1b7c030dc803c6de01837a98a1bd1278dce3186ec1a03768ca1b8c078de60246f21953730c69bc404cdb801a6eb19b3728c69b88064db601a6ea19436d0091bb864cde031e6ef00d37718f1bb4c78dd86306eb3123750cf1b84078dd263c6e949e3740c71b9cc50dcc93c6e549836c8061b90c78dc233c6e461e371a4f1b89260dc2c3c6e000836f18c1b7cc50dbc9306dd00e36e24f1b6d260db23186da31e36c98a1b09290d003486d501835fbd21b35878db033c6d601e36630f1b60c78daec3c6d631e33f8d21b50060d829486d531e36a18d1675290bc293c6b931e34e8cf19f8090da60245c831e3500cf19f4090d189346af6243692521b44690da06246d049a2dd80f1b3c060d3663c6cf31836700a1af9e90d9a63c6cc19e36598d1b28c52d9231e6c80192ad0039b20c64d8e02a6c600f36280a1b15890d886486c301436018a19f0690c020486c232434d18f1b04060d70c486c162034c9921674050d62c386c031a33d8d21aacc60b7403c5b901835f3121afcc90d529486be62435e9921af9e90d7863c6bb19e35ebd21ae8678d78c486bb62435d1921ae1890cf43486b901a2f080a19e4690bfc0486b801f35a8ca1acc650d6e64c6b73143590ca1ad9890d6a6406b67a435a1931ad5890d6893c6b31a43590d31ac5890d62f486b001535780a1abd890d5c9486a61a435700a1aa5e90d5a33c6ac314355a4c96dc064ab000e6aa1942ab8061aa5290d52f486a819e3542521a9cc50d4e6486a60143528ca1a90030d483266a30153510079a84038cf03486771a42da80f19d8690bfa0486751a433a0d21a80050b9001c69e31a34f98a96d0064aaa00e6731a42fd8121a78c90cda64866c31e34d25219ac690cd434869949eb4b99059a4678d3a02a69c00f2d980f1a3c63cd360325520073340d217e8090d34c42698314b4c80f9a61e90d2662666719f2fc80f9998690cca63c6954a42d900f1a5927ad2893c69219e34b80c954401cd2cf4869031a34ab0f5a51878d2662a5b10192a80039a49878d22c486641a4348bd2198c690bf00485b001e3481921988c78d1a63c68f6243471921a35878d1862468a32432d8d217d4090cb434868731234599216bc060d169325ae0192a60039a29890cb234868a7a432c0d21a25290cac348689320343a4d1a20c68caa3485f40242d680f1a1de90d0c32454a00c2a40061830c78a8c0186851942a20061a15e90a8600c60b3193420ca9504030d08f4854000629f00614f4030d0400c68331a3419891a08650d020285d81983048c99a0404ccf894866d4a433624f1a00c90cd663c67531e33f98d19e927ace863d66931e33f00a99f403cbe203e64000733cb1219f1880cd064867b31433bb1219e0c90cf6c3d65b49ead600c98f801ccf2c485ef02433319216a8090c9c33167a01f31e80399e5e90cca93c67849a33b19019dcc68ceec486764a43388c717b4090ce031c5a802433aa50996526cc9032967218eb378c719d007cc7600e6736243393d218e8018ce2c3e67061eb37b0f195c654bd803e5a701933700699a127acc031e5ea01e33324f597c63cb4c03c66d61cb3630e19ad26ecca92c66a31bb3218ad988c40ca032b64d193b308c7d97863cc8231466901931c00399a1e90cce6286667a42d280f1995878cc8f4866362432e8c71989878cc2f4863700633030f997d87acbcc3c65d1952f480f9690064cb801a65a62432c992179c090cb063e65b31b32a989991c63ab4603e63400732d3d21688078cb2f4865862432b8c71820650c6601865632032ab12195127aca693c65231e3228c79951e90ca6c3c64418f3188031949878ca2c48650324328bd2193cc78ca0f4864f61e3273121935290c9432862f00c3273d218b8030c9af4864c194316806192c650c5801864218f315803192c680c5401864a61eaf280f9684064c6000e6494a43241921914698c92f4864319432318d1820c50c90f4864762430418c1918c48c8ac4864449e32198f1908680c8263c64161e30f0ca152c020c7a93d63b31eb1c18f18bc64cc5202a62500f30e8071870650c8002863f00830d8ca18f8c50c1432451b01430d00718f5e90c5c33063c01430c80718606509f601c63b7a431d0c71888050c7201c63861e3168c998dc63cc4e02a63600f31a80718d1890c6633062301a3108071880050c6401c6313183088041840038c6032860f014317b0f58b9264c5a63262c19ab158cd18a863ac4c02861f00f3070071834638c52c3d51b49f31424c989c664c4632962600c312b0f53ecc7cc486326233153110cc9884654c4032661f01330f30e1875262c3892d61b49630d18cd864c4ec30620617199b0b0c9d85464cc2831f61318db090c51844054c2001f60f00db070069834010a7801853b00c30619214e8030a7201860719429c00614dc030a6a00c60b32429980614c8018a6001860c624305a521831e90c16f4860a18c30480a1760020c1032860819f2f180f981d290c029485cb0142e500717c467cc0c01e5f019f2e5807981401cc0800d6030063010c617f9890c02c405fa32430000d1724038bea93d5ff0152ff31217bc690bfcf485ee01f2fe99017f5290bf80345ed1a42e200a17ed890bd603e5fa49eaf50cf177c054bee01e5fa7a42fc98a17e1890bec0105f761f2f400f97d8020bce3485c300e2fa98d97d0c4cbe8c485f200e2f998c97c8654bcc03e5c200e2f7a4f57b4c7abd463c5dd0152e080797c4050be00105ef7a42f700a17b5e90bd831c5be0142f580717a9878bd231e5db0152f4007979d890b7e0345bd00e2f30071794650b7801c5e40082f1004178c650bc403e5d61982f0a4f177c678bba0485d50122ea0cc178587cbc03315de1982ee00f974c648ba40305e061e2efb0f9779260bb603e5d10122ed00c1740048b9e0305ce1922ec0cc177587abb89325db1992df8ca576864abb203e5d819f2eb80f9759870baa9335d44962e99881748666ba23265d018fae78c6d738628b9a0335260192e60021720c78b8833c5c10242e580a1728038b923285c731e2e430f971d262ad663e5c001f2e324c16fc07cb8a0245c461f2df00f970d27cb7a03e5c200e2e0b0f5700c64b7e62a5be1992de8ca96f0022b6663c5bb3192cd00a95b403cb3002a5ba498adca4c16dcc4cb5833e5ab01f2dc00916a8690b2e0345950152d718d164c068b686325b73152db00a959803cb2402a56500f2dab0f1640050b5203e5a81a42b200a163c080b689485b2320ad30cf1638054b66c485b031aad28cf9630068b64c3c5b14a42d824f168c690b5e6425ad3132d10cf962c054b5e9305ae3242d6b0f1628050ac401c5aa49ead418f5698c78b1202a56100f2d618a16ac050b54f485a531e2c380d16a4038b50f485a718e2af00a1699878b4a9315a418f2c300a968d890b44c3c55f01a2c200a1684650b4001055d00e2cf004167c67cb3c03e57e1982cea52165cc78b1c33c5890242be80915f0660b060305810122ceb0f5664c82b2c63259119eac68cc9670652b1003e59b0132bf80955c0048b34c4859949e2cc0d215ec048b2ec3e59649f2c78cc5630660b0e03e57a0122bc8c91655890b289485933242c901215e0048b22c485901942bb80c163d278aec03058e61f2c6a4f9630c60b0c03e5750122c100c162d878b143185740122c518a15cc060ae43245801982bf80c162587ab1093e5873192c30cc957c652b02026585012ab8009161003ab0693e582192ac080f960067cafe03e57e61c2bea4cd5f1258af663757a3132bc98815e066eaee333576193aba8c995d063eae631b57218a2b880cd5c0064ade01356e0042b20cf1584090adac4856c3242b598c95a8c54ac633256001f2b4a4f95a1278abe03e5670122b32521594090ac8c3e56331f2af00f9588038ac2c3d56031f2af98a9578664aba01154b19e29700a1458038a9433e55c00f2a48cf956c07caa463c55a31929e0c99494054a2a01e53b19329180a944c038ab062654819f2ac80a951c07ca8c34853a19829c8c9941c038a9863453819829080d1418038aaa6325583152ab8c99558054a1201e50500e29000a942003ca6e32454501f29b0099510690a040285554a42a98071550c7caa634254201f29a0099544c82a8233c53319328f80a953c03caa4c4855161e2a82521534038a9ec3e54e31f2a68d094fc07ca6202653e1a42a6192140c050a0002853019227e80d152c020a8c93d54431eaa098f14700549f801e54a0142a48041520c50a8e0285467a42a28071511e90a8631c4f80142a10071505878a8031e51a01529f80794f98909f20344f701429e8ca13d8038a7493c53331e29e31214ecc90a3002853a61f27a80794e5890a709484f100e29b98d14d8038a6a31c4f001429a00714cd87ca6431e53100f29818913c8068a6093451701a27780a13b803ca5e02852b4a429718d147c678a3804852d19429600914ad87aa4864151e1992950ca94a4652a5032851b01f2938099498048a3201a51d198292b121491278a4634851800c2912521484c90a0632852002428fb0f947927ca3a93051a01f27e98d145c048a38c3d51b49f28d0cc93e4652a3293e5183212790ca545c632a2063c50e3182810cf13f0090a2c01c51562428a1921448c90a00330513194277009143cc789ea03051249ea8718c9444c54a023324ff19327d80f93d004ca20c3e50f498a8718f9434c54a083424fe19327d00f93cc04ca1893e50b49e28524c140c6849fa31a4f901f2790069425290a1004850749e28318f5414c78a0832650318f278806940987ca0263e4f801f278009940127c9fe63e4fe31927e98a93dc07c9de0264fc61ea7d98f93e8c649f262a4f819927b8c993b804c9ec0114f549927a18f93ccc649e462a4f11a12780cc93bc64c9dc03e407312a0318c93b529088a93c4d67a224530e111127c7de92c29019f20298c53b12589d66273ee31018c0c5088c01c91292c31718a111003888403091092c4043139f698813a86289d200e4424a4220a520ef8ca888093c3c13251de99213052a89d064843f31e1de0d5138406096af494cf61f261252939cc7c88663241a3149e00d2939867c9ca33c2fc02527200f8a3806444000e45231e1dd8d5138d27a77e34a4e231a1dd0d513800789809494a749ea70a4d5144c7a87a63c4e03189dc8d2137c0549bc01e43c624146992136c6687706483b71a526ea5293712648f464e45d32521d98f1064c6c8046323b61a517d812887c01c9b6f444c84a1a4b24b52192589b46434d931fa1d98c5360c569ae6273f03101eb8cfced467c62c3142fa01f10f0038ed12905f06484857a21f5b0e0c552584386264d419aa6b00a5354c9076663c4d47a224230e0f7d25876463e31431017b8cf886c634992f444af4a0a5124f52c526a8a864143a31f22818f50e4c789a663233819e94600f8a2c0789a4032219007268b0e534187097e93d4cf49ba5124cd25525a92692c4ce31ba6698cd330c6482a62b4003139fa1884fa4c4099633333319398e0c6cc4c628994032218007264bd5131d2a89900284c64a4262992131d87298cc384ae49ba5324cd25125a92492c3371999990c9cc4862851403221700710b006131587092292c4383191ff989cfa0c4098831428901926180392f526894ac484c262021b99212f0c507623542f502a252312130588489e6494363241fe98c530007c9769344bf7a424830e0ff0c6097c9323b01a517a01291658948e493245b32522718f9038c547fc6263af1a51798128a2007c42a00e4bd7a225e30fd2ed87082e93f4ba499a5ca4c92e125881c62b479313a38989923cc4291c6203d619f9d70cf8c446285e403e28701910a00392b52909566484b04a6a58a5051b8c9a96e6413ad1a41d58cf0bc409096cf444b54a1a51a4c52352589686434143159fd989cf98c4096633e31018a25900f884801c962f544b07a4257b1512b8ca895863c4aa19e256bd112b128691892c3ac19f1878c50bc007c42200e21000c255bd112a928691692c46c321a0998acfe8c4e7ca6203ab19f2548c50bbc07c95000e4333241d48d50a1409094ac4a4a46242512504ea86947aa3493a81a41988cc52686545dc04a4a701f1078039289ea894c6544a57a52523d20e9c6945da04a4a37a42513d51284ca89303284a031424f806127805493a01849c3122341938fe4c4c74c34a49c49a24d996125c668934f4a49962524c193925c63292c0344957aa24831212512a8926c484924a42489921241eb091e93448e49a246bd2123127891663c3a31a51d12520bacc9090af4443261f1f1b0e0c3525850863e20d3132408c6522805291294848832424381210c527874264843061e14198f121806890af443e261c1d024f8c312585d463e20c3132400c6521006a90664848249e240bd1120187085e9323e14961cf98f8c2cc408fe02a47b7a2235a4f51a526285c63c28201e23f30e11f52668cc92c42e31920798a8fccc4066032730a18a23e00c882c01c8f6f5447862a23219511e80508eec48463324236b1091a987c8cec3846949f22618f902cc6c82263540a31a23c98a9048c5281a62832f19894080f882801c8f0c3947761c23b24dd1d52668e892d47349622998dd12cc648e462b4713151f91880cd86668e032730918a14000c882401c8def5446e7a4236a5511b06788d6f5446a62a234a5511a0c508c435446762a2333121184c908ca04832e31910400611918728c6c38462499a30a4b1128c6482062b3f13102300c9cf2063e8be31427f01922f0038e786a88ba03445c01422da4d115cc808b263439d1aa1748151168c688b2c4a45861f22ba528e7069465a3252e802513f00f881c01c8ac94139b1a422abd511518a873434a4534aa1cc0d509f009089ec494524a1204a4d8e646947a83493971a4173812914407c40a00e43b01a2283d51120c6889f25444e49a22698d111cc804f604842e624226252512d29088c62a44a1a413d00c881001c892c4a4484a7223a4f9118c9c72c34a2e602513c80f880c01c884f483933241720d210f1e88864c3842349621018a8c1cc404f033e20118d222810511003a86693d44349aa169934e446904ee03c4427a2220b0e510187086e93f43649ea1fa4dd0c525885864143e31ba1718d50a0c5684462039219f1e90cf4e4067865632741f18f1830c50b8c07c87a03220000721e3d110c18707d492c38f31f20f18a8c14c405c433e1ff18d21d80a90e9892872c48426314a1c0d2107463c4ec0321fe00721bbd290d9e9086a6294343141c70d28b84094866f4a42531a9c68d289d4078864f4443161f21830e108525871863e41c3151821880b8067c4e83321fd18d21780350b989085ac3d42c61e215a5250a929084862a4291a413980c87f001c850f4a427625213253909527c84864e38b1a516f81289c807c3f600e4237a221130f8fa987084292c38a31f1819880b7867c4e23321fa18d1f800c9081e8883ec3e41e61c20ea50d07125883663e2dd01f13800c90618a882cc4841a4a02049920e1c6a883202840e31a1c28d51061e9281063e41731b20918d5034c687f06263861a51e80d24e106905b604a2da02413780f87e001c82cf4a40c3271fb9898e0c6944dc03c4157aa1fb18c1038c508292543f53122098d210498a88229544101aa207b12103929281a94840c4992059925028c904da0321f7007204bd2902189470434a3cf3250fb006101c08080c03440562a2020d50ff58a88066403801aa20100d1004050800f543ff1aa1fb2500ff92687faf493fc49b1bf8d28b640944d803e1f50071fdc950fd52687f43483f949a1fc3128fdd87c7ec94a3f54a11bf0d28ca464a5b004a26b01f0fa0038fd1ea87e6c483f24a41f89920fc00786f864a37b4a416b1920fade887c6c3830149613498f87c8c4c7c033e3dc18c9f780a4fb92907da6483ec0241bd19209a0c787be33c3eb7a21f130e0de527c60092c2d531f0f89898f6c6327d40113e96241f41920f9c0907ccf483e531e1f200f0f8de887c4c3837849f17fa4b0b50c7c4ce6321f03131ef0cc8f686327c20193d918c1f03d10f7d8707bc92c37731f17f1880b4c67c4cc3321ef18d1ee8034f71e887b6c383da4961bb18f8bf4c407b23323d80150f70c90f558927a89493d24a419418c87b40303d83243d701a0f58c90f592686466301ea00c1eac950c9cc783d20181e81921e58cd079c0307a92543ca19a1e98ca07980307a4f483263191e88ca87940307a0f543cf31e1e48ca079003079c3281e300c0f10c9078403079a3341e00121e3006077c03078a00c3cc4991e59928f28c7c7926363251991e40c98b480944ca03e3c70130ef0c60c90c6478c3323c51951e200d8f0c0547840283b47a21d130e0e4d27c6f692c3193101320cf8d38634782c383b14a49d524f4f0126a73c64939931e9c918f0efcc6a5a20483b87a21df30e4ef587075293f3a849e9de24dce8525873063f39131f1cb98f4e40c787766373ba3199c398ace00c4e6f46203751a09b70cacda464e6c031f35318a13180f8ee406469a00e3b87a41c7a4f0b406944c433c34c18d1db80d8ed805476a0283b47a21d030e0de52586a46202cf19f1a58c68ecc0827640293b17a49d3b0f8e74c9271c63e37f3189d818a8ebcc5275c62836c19a9918c9498407c69400e3ad7a41d618f0eac678754f4a3a97a49d43d20e9d89471a63e3a63149b40cc4e946527483282ce02513000f8d2401c74602a3a27a21d0b0f4e818707189323784961a89880b3467c4be33234818d1cf8034e79e9273ac4939c31b1ae8ca497807c68e00e39b7a41cd24f4e65e94730f493977a41c124d8e58c6c6b832939518e9ca0c70b300944ba03e3460071c9bd10e4987c722c3d39061e1c7b0e0e3927e71a93338c4961c598ace28c406d632b3671939c48c7ce2063c6a03142cb01f12e00c8d1401c70ef493866251c2b124e11890706c3e38231f1bf1898e046626b631d2ca02512d80f8d1001c700f4937f6251bf24d8df463a59204a25a01f1a18038df00646f6f4437a61e9bcb0e0de125869e6202c819f12c8cc8d086346ee0323760069bab120dd127a6e693c37231e1ad0c78d040186cc63237119b1b80ca8dbc6286dcf4936d61f1b62528dacc7c58e04a25801f1b500c8d0001c6d2f4936861f1b3a4f8d98c7c6b262a3651a09b20d00d8c6546c4329361194163012895c07c67e01a33e00c1b03d24d7d27c6bc93235d3251ae18f8d6cc6c6b4342359199162812895807c6b002633d0071ab8cd8cf06306ac0363550191aa00a8c65e886a6c3d35261c1a8a4b0d40c6469e6202c419f12a8cc8d39e8869ac3d34c61c9a5b0e0d2927e6929333484961a398fcd18c6668a6323443159a1989cd08c4068233634019599f8c9ccf864c67a31f33c18a19d80a8ce803c67201c3387aa19ba550cd98a866a3143353251618d28cd00543ba324331624195a520ca0ca83b80181db192199bd50cc92a83b40183317a519399287640303b03243307aa197b150cb8ca863e3281d700c196a5007580306583281d500c195bd28c98c9465432a1d400c194a4c074c030652c4031e19a0e90060744648650f4932761f19324f8c94c5464634a31d1951918c68b080944a803e32400d0e80060c8cc9464432a321194160812873c03039c0183204a518f9938c78c6463a34a1cd18c18e3d50c6c66c63634a2be32418d0040c55e8861ac3830749f180a4b0944c7c6320113184a418b9920c18c7860a93c25031e18b00a0c55e88618c3830049615e98f8c50052626c4831232418898a0c41e9061e63c30e014186bd10c318706089322ff49615e18f893cc6461601930a624184a520c2003860ef4430661f182b0e0c112586066202bb19f1270cc8c0803c602f4430061c17fa4b0ae8c7c49a6322fe01917e8064be1e885d6c382e449f16b24b0af8c405723362a519517aa524bb927a5f89352e731e97198f0b4469057002a2a400f17124f0b40c9454632a2fb01517d00a0be40205f0f442ea61c16aa4b0b3cc7c57a6202b719b1510ca8bdc0525ec0112f57a4976b0f8ba4c925c263e2d931897a18a8bccc525e46282c119295a00d0a8403c5e2f482f031e1778cf0bb9e945dac4a2ce1a517600a0a8003c5663342eb7a217530e0b812645a892c2cd31f15e1880a7c6545d2c492e831b15900d8a680505cef4a2e631b1660d28ac406c5320282e500e1723d10b8d87c5c4c382e149f97024b0b7cc565bc6202cb19f16e8c78aec62856002a2dc00f16db128b698905b06262ca1a514e80d0ab805453001c2d962516c24d8b2469455a0362d700e14b8ca0b59e885aac382d449616418f8ae8c4055832a2d301916118c8b046645a432a2ab01b14b00a8b4587a5a0c392cf61c16724ccb352585986332cb31916518acb24c4e5906202c71959630c9cb1463e5883142aa01514a8078b0c62858464a2c11a514a00a8b0002057e0102be7a215eb0e0af12585766322ba3101530ca8a4863c572f442b861f95bb0e0ad926456a92c2b431f1599880ac867e5623332b019914e8ca4abc64e55c31f2ad18d9560c50aac07e55403e2a90131540094a9c04854c0082a57a215230fca8d872544c382a149f95024cca7d25853c63229d31514e189ca6cc4053433e29919914c0ca8a5c62852c03f29501f14a009ca4c0325240082643241488040a35e88508c3827849f134a4b0944c404983362351951480074a3c02250a93d28e49a93e18f49dcc784c634824b01511a0078a35e88506c3826849613118f8940c404943362331951463124a2d8905146482763191448d2091805446401e26c31894418a4a1cc504c234a286014142bd289ecc7a4ea63c2601a512280d0910668508f4428361c13a24c899d2584be63e24f3101188ca8a098905029492804a413d18c89b4c544fe34824301511600789f8c6c4bc34a24201b13e80709f1e944f6c3d27a4a713c98d897469448203622b01413c3d109dd87c4ec94327549893a24b09ccc864e462b27131012e0cf89c063c49c314240015137b1289b98784da64e26b31312d8d288b806847c02a26c625135a4d896869447a03626a00e1150ca09a5e884d0c3826749612c98f8934c4047832a26601912a18c89946544760362290151323d1098d87a4c4c3826149f93024cc97d2584bc63f25d31992e18c896cc564b462725931012c0cac95c64e4ac31f25518a11d00a88a003c4a864a2530081290040945e884a0c3824f49612718c8934c4046c32a22618f1263d1092d87e494c3824949f92424f891d25848c643245319122188090c68648433f2411999200cc88b865247e32723e18f91e8c6c8f062847603f23a01f11c80988e004a46e02423600411abd108d187e466c382324a1918a4b08c0c7e45e63e22e31511698808b068645633222a18a11480fc8a007c44e0192260040f71920894020438f4420d61c100a4f87c92583ba6321cc19b0de0ca88900224469482223241108d2083d27a44093520531e90018f07b46903b83261cb0150dd80787fd2783d864a1ba19510f80a887805043a01021c7a210630e07c52583d663e1db3190e50cd86e465443602921a00890cb12486189042e6481fe31910b0d2076864c38a02a1b800f0fa98c4854c524286281ea1a50e78c9084c05036e01e2127a410898f084067841ef4a1e91a50ec8cc083805036c01e1d83180e20cd0835e88418c381fd4990f824b07a0c7c36a32a20b62410525248252904086321f73151040d2075c64c38602a1ae00f0d6807081cc6c3ce34a1d61991030070815e9440894e20331b0f30d2875466435802820200e100bd1080187c3fec381fe4a18fea4b07f0c863f662b1fa3100f28cf875064c38402a1f900f0fc31287dcc9c3e86261e41a50fb0cc074c64c3620341c10150fab1287d126c3c634a1d21990e000d86ac0503e601c1aa1940f93d107c58703e092c1e231f0e898986fc6543de0321ee7a20f6b0f47b18723d6c381ea49f8f4a4cc7a12583ce63f1e63198f298c8790c563c66271e23100f08cac78064e39e3261df18f8ef0c506f805435201e1dd7a20ee30fc76d8703b49431d94990ec24b075cc863ac63f1d53198ea18c874cc563a46271d13100e80d0c73c67c39c31f1cd18a0de80a86a003c398f441cb61f8e530e072527e39093e1c74990e324b0714c863886201c31a18e10cc86c465238231f1c018d8df8c506f807c37a01a1bc7a20ddb0fc6e9872372c381b84a18dba4fc6d926636a92c1b431f8d998f86c8c6436262a1b03138d798806b868635a3421ac1990d58c986a862835203e1a80130ce3d24639e88302c4915361c09ca52448127c2029330e849606b1924308c900fc6200691a40280cf80dc63434e0361a60150c9bd14635e882eec4317061f8b0b0e454987026294312a49f88fa4f844926e2009330f3496873a4b029cc7e13263308431383e988013c67c06c31a1a50218d200dc68c05634401d1a14a48d0252054525833e6480ff313873188067869233a34807c18a01a80386724a0324f4419b61c8cd30e06012962fe94916f49f8b724f466526e3309351684988a824b04e0c9625263f11e31f09418f4474c7832e63719631a8ca98cc444c561fc6270e53100608d2835469218034809e19884c0c9c1ec6280d004a04e01f0ca00c80d001c3272501927a50c3313c5b587a2c0c3914f61c0a1a53c4dd29624e93d11c49e08824dc3f52661c892c0d432585f9928298c7a0f46200671a50268cf00cc6343220361900150c780a0639e8a31af441856218bf30fc57d87229cc381424a189b24fc43d26e1f89330f2496871a4b034cc7e17c63e097319841989c1e4c400cc33e03218d0c6010c62c06e31402b1890148c4312461d89030cc3918561c0bea4f45d126e2d893315e4968aea4b0610c9025e63712631988d98c8428c561f66270f1310871188060c6923043480a519984b0c9c2086360f031404c01901880386064a0300f4b17f7a48bf3d105f589a2d6c3e15c61c8adb0e05a127c2f892c13532589298fc468c7c2126370fa31987c98c45ecc562f462a1793148bc18a0384c401a434b0bd1a50448c941dc6280ca04a04b01f01800385de4a02ecf4a1757a40ba253c5a92622b492c13f3278b998f0420c561f06270e031005e0d285c867a2e233c07618a03201280bc01c2e125016f7a58b73d285b5e882d8c4f16b6250b531045658702d294f1684a50b3a4b459925827c64f13432589218fc464c7c20e6370f73198b298ac590c522c66270df3100688d2c2ec69412a3311621950440c941d46280c604a04a01f01700385864a02c0f4515f7a20af313c57589c2b8c4b15b6250ad310856587c27a94f11849f08324d43d92661ea9310de49605d1928250c620e86200621a50248cf80b46342b004a15701f0ab00a85540342a800d1537a28a93d105458862a0c3f14f61c8a730e04f128626693f12d49b891a4cc45d2641e092d0dd49606818fc2e4c7c148633081313839988018467c09033202c18d0a6810c53007e29603714a0198a480ac52004e28e01b1460068a2b124511890286c3914261c0a0a52450129027e93713e49989ea4b44f125825863712231908298ac410c541de62013b1a489d0d2028c66612632707218a02380c80ac01c2732501387a589bbd144d9e8826ac4b13461f899b0e04c8c6c19e34b0b81a50490ccc1c46280c004a04601f01500384c64a0260f4a12f4a789724f44b525825864f0ee31005b8d284ac67a0e031405f02501480384aa4a0252f4b1287a5093bd1049989e24ac4b12461f891b0e048929c20693612131b0670d2c2d869412233306f18a02f012811407c05000e1207a288fbd1047987e23ac3e11c61c08da50c46927e23293311849688ba4b0458c8622a62b1143100668cfc2d467c1443330901938898c781b86280ba03e044019013803844a4a0222f4b1107a2887bd1043989621ac4a10c61f085b0e042929e21294b1084a1883a4fc41925820a64f10432708198f83d0c4c1da6200cc1a585a0d2840866211e32706d18a02e012810c07c04c00e10192888049403fde9e1fcf4b0fd7a287e3d103ed89e1f4c4b0f962507c310c3dd87e1ecc390f561c07a24d832c69616634a0a119f8470ccc1b06280b604a04201f01280383ce4a01e4f440f162787830e03bd29c1dc9420ed49b05919281acc400b434a04119f0120c683b00941d603e0ea01907480683a1e8a1cef440e6621872b0fc3918721c6c380e24a1870a4fc38126e1be9330de49686ea4b0328c7e16263e0a0319846989c1a8c400b233e0401990118c6837007e1b60330da01906c809c3600361ae00d0d692806abd24351e8a1a6f440d2625868b0fc34187019e94b0ce49f866a4f833126e1969330ca49604f98f8230c6410062609e19f0648cdc32066c18e3330891990630cac31465418831405802501f80f808803018600e0c27a2060b0fc30187a17ec390be61c05ea4fc2f126e1769330ba49685ca4b02e0c7e16e6370b631985a98c82d0c561666270b231085898802c066e15e3330ae1958568c9c2b063e15631b0aa18a8548c5015c07c07c0320a8007053c940299e8814ac4f0a461c051a53c28927c1429330a049604f992822cc6413c34a09d19b0440cc827065413631405602501e80f826801c1332500987a584bbd1025989e12ac3e09461c049a53c24929612293f09049f047a4dc23926611a92c08c32504598f822869e11234a08819f0438cac21865410a31405502501e00f80840301092500837a2041313c20587010064a07f19b02a01280ec07c0fcf4507d7a203e310c1ed87e0f4c3907961c03c250c1dd27e0ec93707549983a24b41cd2580e464307131f83818dc1bcc660dc63206d315836189c1acc420d462005319f01d0cc81a5e880d0c3f06761c83330e019527e0c893706349983124b41852580c063f05f31b82f18cc174c640b862b05b31382d1884164c400b033f05719f02b0ccc15464e0a831b05318a02900a814403c0a0f4504f7a202730fc13587009894304b49f82524cc12525a09092c04732182318fc114c66088632043315821189c104c4208062003f19f81f0cf80f466607832703b18d81d0c500e405407001e0377a281b3d100d5886068c3f03361c81930e00c528606093f02f49b81724cc0b525a05892c02b32181518fc0a4c6e05063302731901318ac094c4e0486210233100110cf808464c04002a01f00f00f3d14075e88038c4301b61f80d30e406587003094301749f80b24dc05526602892d013496009190c044c7e02063700f31980718c8034c5601862700b310805188002467e01033e0071998030c9c01463600831400301f00100c800401c00003f 18 6 13 11 1 8
def c1Data : Forest := fun i => decodeNode 11 24 0x3127b218c7b23127aa31879300879000878c49877a49877901477749876a49876718c76349876149876031276049875449874849873b31272b31272731272549872249872131272100872101471f49871949871231871149870d3127084986fe0086fe4986f93186f83126f13186eb3126eb3186e93186e84986e13126e03126de3186da3126da0126c831e6c23186c10126ba61e6b549e6b40126b100d6a201269e01969531a67c01a67b01467501967061e66f01566a00f66a01965f61e65e61e65d61e65831a65661e64d49e64761e64561e64461e63d61e63b61e63a61e63861e63749863600e63161e62f61e62e18e62e00e62e19a62b00e62b61e62961e62849862801462761e62549862461e62349e62201262200e61d61e61a61e617008617498616312e1600961649e61549861519261200c612498e0f31360f19360f014e0f01460f00660a00c60700e606008e0449860001260061e5ed61e5ea61e5e90085e90065e561e5dd61e5dc4985dc00e5d84995d200e5ce00c5cc61e5c14985c061e5bf0085bf49e5be4985b80125b761e5b24985af61e5a861e5a501259d61e59a49e59961e59749859131e59161e58e49958d49858b61e58861e58731858700e58600658100e58049e57c19e57c49957b49e57931e57901e57919457849857749957631257600957649857531457400e572498d71313571193571014d71008d7149856b01356949e56001256061e55f00855f00e55c49e55a49855a31e55461e55149854e31e54e19854e61e54461e54161e54000854031a52c01252a312d2931252918d52900d529194528498d27008d2761e52549e52401252361e51f19451f01251f19451c61e51b19451a49e51931851919e51949851231450f49e50e01250d19550c01350c18f50600d50631e50531e50431850431250419e50449e50018e5003144ff49e4fe4984fe61e4fb49e4fa4984fa61e4f90084f93144f54984f400e4f449e4f34984f331e4f23144f031e4e761e4e531e4e531e4e231a4e10124e04a44db1a44db49a4d83184d30144d231e4d019e4d031a4ce314ccd18f4cd3194cb0154cb00f4cb6244c93244c90144c83244c26204c131a4bd3244b67a44b07a44af6244ad6244ab3244ab01a4a801f4a531449c7a449a62449949e4991a44991a64987a449101547d62447b01447919e4773144764994721944717a446e4a446d32446901446519446119345f01545f00f45f00e45f01445231544c32444701543e00f43e01943a62143701f4377a443601942d7a442c61ec2b61e42b31542b61e42a7a442832442562441e32441e61e41c31241a49940b7a44093203fe31a3f97a43f61923d97a43d47a43d23123ca1943c70133c33243bd31a3bb0153ba00f3ba6203b261ebaf01f3a97a43a849a39e62439d4a439d4a139801f3986243977a439661f39561eb9561e39500d39561cb9161c39149bb9131bb910193917a438f31438f7a438e61e38d7a438c62438c61e38b7a438a61f38961eb8961e38919538900d38931b3857a43847a438362438318e38332038162437f7a437561e37461e3737a436e7a436c61e36c7a43697a43681943681a036361eb627a43607a435d62435c31235c62435b49e35b31e35b1a035a61e35101434d00834d31434b7a434a01434a7a434718e34700e34761e34618f34600f34600e34662434519834500e34431834219434061eb3f49933f31933f19ab3f19a33f18eb3f61eb3c49933c19933c00c33c61eb3b31933b31533b19933b19533b19333b01333b61c33a498b3a496b3a49633a319b3a313b3a31033a199b3a193b3a19333a18fb3a18db3a18a33a01533a00fb3a00db3a00d33a00433a7a43287a432718c32501432519f3224a432000f2fb0072fa006afa0062fa18c2f76202f601a2f40152f37a42ee4a42e901a2e96242e77a42e23142e26242e061f2dd0082dd31b2db6242d93192d81952d80142d10082d17a42cf0142cf7a42cd18e2cd00e2cd61e2cc18f2cc00f2cc6242cb00e2ca1942c70082c41942c201f2c161f2b761e2b261f2b14982b161eaab4992ab1992ab192aaa01f2aa19f2a901f2a961c2a8499aa84962a83102a8199aa81932a818faa818daa818a2a8019aa80042a80142a400e2a41942a261f29f498a9f49829e01229e61f29a49f29900e29761ea96319296315296199296195296008a9631928c498a8849828801228731528101528161e27f4a427b62427761e2744a427449e27349826e32426e61e26c3142620142627a426100e25f7a425e18e25e61e25d498a5d18f25d62425c61e25c19425800825819f25401f25461ea49194a4901324962424749e2471a424761f24649f2466242444a424432424402424462424319424349e24261f24149f24131824161e23f31423e61ea3b49f23b31923b19923b012a3b00ea3b49f23a192a3a01f23a19f23901f23961c238499a3849623831ba3831323831023819ba38199a38193a3819323818fa3818da3818a238019a38019238009a3800423862423332423331923031523049f22f49e22f01222f4a422d02422d61f22c31f22c00e22a61ea2931f229315229199229008a2900f21f01f21e31921901521531520a19320a01520a4a420531f2031a12036241ff61e1fd4a41fd61f1fa31f1fa1a11fa3241f80081ef0141ed0081ed3141eb0141eb7a41ea00e1e87a41e718e1e700e1e761e1e618f1e600f1e66241e51941e16241db3241db61f1da6241d84a41d831a1d700e1d718e1d600e1d661f1d518f1d500f1d549a1d30141cf31a1cc1941ca0121ca61e9c91951c91949c91941c90131c90121c96241c649e1c61a41c64a41c43241c40241c461f1c349f1c34981c361e9bf49f1bf1991bf49f1be3211be18c9be00e1bb6241b93241b91941b849e9b43151b461f1b34989b331f1b33151b349f1b249e1b24981b24a41af0241af49e1ae31e9ae31e1ae1931ae18f1ae61f1ad31f1ad49f1ac31f1ac3191ac3151ac61e9aa31f1aa3191aa3151aa1991aa1931aa0089aa4991a931f1a93191a93151a91a11a91991a91931a901f1a94a41a64961a13139a118a19e00719e32419a31f19919f19919e19901f19949e99731a19649a99531899501519500f1954a51914991917a219032199031f99031599031399001498e32418d7a218a31918901918961c98861c18849b98831b9883199883191881999880191887aa18701418761c98561c18561c18318a18300718362018162118001f1807a417e49917b7a217961f97961c1794999794991794961793209777a21764a197632197619f17601f1767aa1757a417562a17532a1757a21744a19747a21724a197218a17200717201f16f32a16d7a516c7a416c7a416b7aa16a32a16a31416900c16801516700c16749a16432c1647a516362516332716318c96301a1617aa15f4aa15f62415e4a415e32415e7ac15d49a15d49a15c7a415b49e15b31e15b0149534a415232415202415201a1507a214f01a94f32414e49e14c7a214761c14701514761c1454999450191457aa14401414431514261c94161c14149b9414999414969414961413159413151411939417aa1407a41404aa14019e1407aa13f62a13f4aa13f31413f62a13e62413d02413d61c93b61c13b49993b49613b19393b18a13b00713b01a13801413849a13631a13562513361f1334a51334a09317aa13062a1304aa12d4a112901f1297aa12792a12649a12631a1264a49234a41231a41236251224a712249f12232712202092000e92049a91f7a211e61c91e61c11e49b91e31b91e01911e7a211d01511d62491c62411c1a411c7a511b7a411b31491b31411b7a511a7a211861f11861c11800691862411761e91761e1174a49174a41171a41177a51166251164a711649f1163271167a211561f1154961157a211461f11461c1144a191449611431f1144a01120141117a490e31b10e7a510d7aa10b92a1091a410962a1064aa1061aa1066241054a49054a41054991053249053241057a510462510402010201a10262a1001aa1003200ff01a0fe0140fe7aa0fc1aa0fc49a0fb7a48fa49b0fa92a0f91a40f949a0f86250f561f0f54a50f54a10f57aa0f26240f04a40f03240f001e0ef0148e84a40e73240e70240e77a20e40088e46240e33240e30240e37a40e131e0e101e0e17a20de61c0de00c8de7a20db61c0db4960db0068db7a20d861c0d84960d81990d80150d801a0d549a0d392a0d292a0cf1940cf7a40ce1950ce7aa0cd31e0cd1940cc19a0c84990c63250c631f0c631b0c61930c60130c61990c41950c401b0c40150c40140c461c0c249a8c231a8c261c8c161c0c149b8c131b8c13198c10190c17a40c001b0c00150c00140c07a20bf0208bf0148bf7a48be3150be3148be3140be7a40bd31e0bd19e0bd7a50bc7a48bc7a40bc6250bc3148bc1948bc1940bc0150bb7a20ba61e8ba61c0ba0068ba7a48b96248b931b0b97a40b849e8b87a50b77a48b77a40b731b0b718e8b718e0b77a20b661f0b661e8b661e0b661c0b649f8b64998b64960b63158b63100b618f8b618f0b67a48b56250b56248b56240b561f0b531f0b51988b57a48b46250b449b0b418e8b40190b37a20b261e8b261c0b24960b20190b20068b26240b149e8b149e0b131e0b119b0b01950b018a0b07a48af61f0af4a50af31f0af0190af7a48ae61f0ae49f0ae31f0ae1a08ae1a00ae1950ae1948ae1940ae7a48ad49f0ad4990ad3250ad31f0ad31b0ad1a10ad1990ad0130ad19b0ac01b0ab0190ab0150ab61e8aa61c0aa4960aa3190aa3100aa7a20a961e8a961c8a961c0a949f8a94998a94960a931f8a93198a93190a93158a93138a93100a919b0a91958a91938a91930a918f8a918a0a90150a900f0a900e0a97aa0a64aa0a662a0a432509c01509c7aa0974aa0977a50967aa09462a09432a0944a00931940927a509119509162008f7a488d61f08d49f08d31508d00d08d32508a19508a19408a4a50873270873190871a50877aa0831a508000807f00887e4a407d32407d01407b7a207a01487a6240793240793140787a407731e0770140767a207461c07400c8746240734a407300e0707a206f61f06f61c06f49606f31006f00f06f7a206b61c06b49606b01906b00c86b49a8690150680140680080687a20670148670088677a48663150663148663140667a406531e06519e0657a50646250640140647a206261c06262486131b0617a505f31b05f00e05f7a205e61f05e61c05e49f85e49605e31585e31005e18f05e00f05e62505d62405d62505c49b05c00e05c7a205a61c05a49605a01905a19505961e85861c85861c05849985849605831985831905831585831385831005819585819385818f85818a05818a0573250561a50560080560080557a205461c0544960543190543100547a205361f85361c05349905349605331f05331005319f85319985319905319385318f85318d85318a05301f85301f0530130530128530120530040537a205261f85261c85261c05249f85249985249605231905231505231385231005219f05219905219505218a05201f85201f05201385200c85200405200805100e85000885049a84f7a204e62484d62404d32404d1a404d31484c31404c01404c7a504b7a204961c0496240484a48484a40481a404831b04700e0477a504661e8464a704631b0467a204561f0454a184549884549604532184531584531004518f04562504461e04432704462504349b04300e0437a204161c0414960410190411950407a203f61e83f61c03f49f83f49983f49603f31f83f31983f31903f31583f31383f31003f19583f19383f18f83f18a03f32503d00803d00803c7a203b61c03b49603b31903b31003b7a203a61f83a61c03a49f83a49f03a49603a32183a31903a31003a1a183a19f83a19983a19903a19383a18f83a18d83a18a03a01f83a01f03a01303a01283a01203a00403a7a203961f83961c0394a183949603931f83931f0393150393100391a183919903918a03901f83901f03900c8390040390080380088374a40363240361a403649a8350150340140340080347a20330148330088336248326240323240321a40323148313140310140317a403031e03019e0307a502f01402f7a202d61c02d62402c4a482c4a402c1a402c31b02b00e02b7a50294a702931b02900e0297a202861f02861c0284a182849602832182831582831002800f02862502732702719802762502649b02600e0267a202461c0244960240190247a202361e82361c82361c02349f82349982349602331f82331982331902331582331382331002319582319382318f82318a0237a202261f82261c0224a182249902249602232182231f8223198223190223158223138223100221a182219f02218f82218a0227a202161f82161c02149f82149f0214990214960213218213100211a182119902118f82118d82118a02101f02100d0217a202061f82061c82061c0204a182049f82049982049602031f82031f0203190203150203138203100201a18201a102019902019302018a02001f02001302001b01f01501f02181e01b81e01581e00e81e4a481d4a401d32401d1a481d1a401d92801c61c81c61c01c49b81c49a81c31b81c31a81c31981c01901c92801b7a501b01b01b01501b01401b7a281a7a201a02181a01b81a01581a01481a62481962401961c81961c0193240191a48191a40199280187a58187a48187a20186268184960183158183150183148183140189280177a50177a40174a781731e01719e81719e0179280167a58167a50167a20166278166250166208164a78164a50164968164960163158163148163138161950169280157a28157a201562781562701562581562501562101561f01502501501f01501501500d0150068157a28147a201462181461f81461c81461c01402181401f81401b81401981401581401381400d81400681462481362401361c81361c0134a48134a401349b8134998134968134960131a48131a40139280127a58127a28127a201262581261f81261c01231b0129280117a50114a781149e81149601132781119e8119280107a58107a50107a201062781062581061f81061c0104a701031b0107a280f7a200f61f80f61f00f61c00f4a180f49f80f49980f49680f49600f32180f31580f31000f18f00f92800e7a580e7a280e7a200e62580e62500e61f00e61c00e4a780e4a580e4a180e49f80e49600e32780e32700e31f00e19880e92880d92800d7a780d7a580d7a280d7a200d62780d62580d62500d62180d61f80d61c80d61c00d49b00d92800c7a200c62780c61c00c4a700c4a100c49b00c02500c01f00c01900c00d00c7a280b7a200b62180b61f80b61c80b61c00b4a180b49f80b49b80b49980b49680b49600b01f80b01980b01900b01380b00d80b00680b92800a7a480a7a280a7a200a62580a61f80a61c00a4a580a49f80a49f00a49b80a49980a49600a19b80a19b00a19980a19580a19500a18a00a00700a7a200961f80961e80961c80961c00949f80949b80949980949680949600931f80931b80931980931900931580931380931080931000919b80919980919580919380918f80918d80918a80918a0090070099280087a200862780861c0084a780849f0084998084960083250081a500819b00819500818a0080070089280077a58077a200762780761f00761c0074a78074a580749f80749f00749b80749980749600732500731f0071a78071a500719f00719580719500718a0079280067a200662780661c00632500619b0067a28057a200562180561f80561c80561c0054a180549f80549b80549980549680549600532180531f80531b8053198053190053158053138053108053100057a200461f80461c80461c00449f80449b80449980449680449600431f80431b80431980431900431580431380431080431000419f80419f00419980419380418d80418a00401500400f0047a28037a200361f80361c0034a180349f80349980349680349600332180331f80331980331900331580331380331080331000319f80319f00319980319380318d80318a00301500300f0037a28027a200262180261f80261c80261c0024a180249f80249b80249980249680249600232180231f80231b80231980231900231580231380231080231000219f00219300201500200f0027a28017a200162180161f80161c80161c0014a180149f80149b80149980149680149600132180131f80131b80131980131900131580131380131080131000119f80119f00119980119380118d80118a00101f00101900100700101f800 i
def c1Tags := dagTraceTags c1Mask 60 (dagTagBases c1Stock 0xe9ffcfffff18c6376fcfb7be6e739d9f3b74cc99ffffe76c5b0a325ffb9c89238fb45bffc6376003b1043f07c1 0x40f7d5affa10843b23c6e7a266318d918a184081bdef665c3b3810ddeb18197dafb459ef42116017b1643f07c0 60) 9 c1Data
def c1States := dagTrace c1Mask c1Stock 9 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNode c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 1994 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 9 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 1994 c1States c1Moves c1Links 0 token s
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
theorem c1Blk_1984 : treeBlock 1984 10 c1Check = true := by decide +kernel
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
theorem c1Mrg_1_1920 : treeBlock 1920 74 c1Check = true := @treeBlock_merge 1920 64 10 c1Check c1Mrg_0_1920 c1Blk_1984
theorem c1Mrg_2_0 : treeBlock 0 256 c1Check = true := @treeBlock_merge 0 128 128 c1Check c1Mrg_1_0 c1Mrg_1_128
theorem c1Mrg_2_256 : treeBlock 256 256 c1Check = true := @treeBlock_merge 256 128 128 c1Check c1Mrg_1_256 c1Mrg_1_384
theorem c1Mrg_2_512 : treeBlock 512 256 c1Check = true := @treeBlock_merge 512 128 128 c1Check c1Mrg_1_512 c1Mrg_1_640
theorem c1Mrg_2_768 : treeBlock 768 256 c1Check = true := @treeBlock_merge 768 128 128 c1Check c1Mrg_1_768 c1Mrg_1_896
theorem c1Mrg_2_1024 : treeBlock 1024 256 c1Check = true := @treeBlock_merge 1024 128 128 c1Check c1Mrg_1_1024 c1Mrg_1_1152
theorem c1Mrg_2_1280 : treeBlock 1280 256 c1Check = true := @treeBlock_merge 1280 128 128 c1Check c1Mrg_1_1280 c1Mrg_1_1408
theorem c1Mrg_2_1536 : treeBlock 1536 256 c1Check = true := @treeBlock_merge 1536 128 128 c1Check c1Mrg_1_1536 c1Mrg_1_1664
theorem c1Mrg_2_1792 : treeBlock 1792 202 c1Check = true := @treeBlock_merge 1792 128 74 c1Check c1Mrg_1_1792 c1Mrg_1_1920
theorem c1Mrg_3_0 : treeBlock 0 512 c1Check = true := @treeBlock_merge 0 256 256 c1Check c1Mrg_2_0 c1Mrg_2_256
theorem c1Mrg_3_512 : treeBlock 512 512 c1Check = true := @treeBlock_merge 512 256 256 c1Check c1Mrg_2_512 c1Mrg_2_768
theorem c1Mrg_3_1024 : treeBlock 1024 512 c1Check = true := @treeBlock_merge 1024 256 256 c1Check c1Mrg_2_1024 c1Mrg_2_1280
theorem c1Mrg_3_1536 : treeBlock 1536 458 c1Check = true := @treeBlock_merge 1536 256 202 c1Check c1Mrg_2_1536 c1Mrg_2_1792
theorem c1Mrg_4_0 : treeBlock 0 1024 c1Check = true := @treeBlock_merge 0 512 512 c1Check c1Mrg_3_0 c1Mrg_3_512
theorem c1Mrg_4_1024 : treeBlock 1024 970 c1Check = true := @treeBlock_merge 1024 512 458 c1Check c1Mrg_3_1024 c1Mrg_3_1536
theorem c1Mrg_5_0 : treeBlock 0 1994 c1Check = true := @treeBlock_merge 0 1024 970 c1Check c1Mrg_4_0 c1Mrg_4_1024
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 1994 c1States c1Moves c1Links 0) c1Stock 9 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d11Lower) d10Lower) d9Lower) d8Lower) d7Lower) d6Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Mrg_5_0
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

def d12Mask : Word := 0x3030303030303030303030303030303
def d12Goal : Word := 0x3030200000000000300000000000000
def d12Stock : List Word := [0x2020202020202020202020202020202, 0x3000300030003000300030003000300, 0x3030000030300000303000003030000, 0x3030303000000000303030300000000, 0x3030303030303030000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [53864, 290864, 553000, 815128, 1102377]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[105, 57, 56, 112, 113, 120, 121, 105, 57, 56, 112, 113, 41, 48, 49, 97, 104, 40, 73, 80, 81, 88, 89, 96], rfl⟩
def d12Sample : DagSample := (0xa070309c46271249a4c070309a460700c8e45239188e452690c0e05038180e0d069, 15)
def d12Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d12Data : Forest := fun i => decodeNode 1 6 0x3e i
def d12Tags := dagTraceTags d12Mask 15 (dagTagBases d12Stock 0x7f11ffffd7b857fbaf1 0x6e016eef46a846ebaf0 15) 5 d12Data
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

def d13Mask : Word := 0x33003300330033003300330033003300
def d13Goal : Word := 0x33003200300000003300000000000000
def d13Stock : List Word := [0x22002200220022002200220022002200, 0x30003000300030003000300030003000, 0x33000000330000003300000033000000, 0x33003300000000003300330000000000, 0x33003300330033000000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [53864, 309336, 553000, 815128, 1095708]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[92, 93, 105, 108, 56, 57, 60, 61, 109, 120, 121, 124, 104, 29, 41, 44, 45, 76, 77, 88, 89, 28, 25, 40], rfl⟩
def d13Sample : DagSample := (0x26970986c249a4985c161b03a3d168f452690e0f0583c341b03a5d0c8e452392c974385c0c0e050382c170d069, 20)
def d13Links : DagLinks := dagLookupLinks 0x80401e2f0783c1e0e17034582c058ac03401 0x7012340c1a660c01059982b0e132588620399918c50a0644026180f080482010001f 9 4 12 4 1 6
def d13Data : Forest := fun i => decodeNode 4 16 0x24d330601053303c38192c16201332131410321026101e10121008101f0 i
def d13Tags := dagTraceTags d13Mask 20 (dagTagBases d13Stock 0xf93336fecd96dfedef32271e1 0xf02230b645049baded10a71e0 20) 6 d13Data
def d13States := dagTrace d13Mask d13Stock 6 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNode d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 15 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 6 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 15 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Blk_0 : treeBlock 0 15 d13Check = true := by decide +kernel
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 15 d13States d13Moves d13Links 0) d13Stock 6 = true := d13RootAll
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

def d14Mask : Word := 0x33333333000000003333333300000000
def d14Goal : Word := 0x33333200000000003300000000000000
def d14Stock : List Word := [0x22222222000000002222222200000000, 0x30303030000000003030303000000000, 0x33003300000000003300330000000000, 0x33330000000000003333000000000000, 0x33333333000000000000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [53864, 317544, 553008, 815144, 1102377]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[105, 108, 60, 61, 56, 57, 109, 112, 113, 116, 117, 120, 104, 44, 45, 48, 49, 52, 53, 97, 100, 101, 41, 40], rfl⟩
def d14Sample : DagSample := (0x341c0c269181c05a3d1a8f45a6d160f0683c161b05239188e45269140e06038341b0d069, 16)
def d14Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def d14Data : Forest := fun i => decodeNode 1 6 0x87e i
def d14Tags := dagTraceTags d14Mask 16 (dagTagBases d14Stock 0xe493bb6c5fff1f825c71 0xc003292496db1f805c70 16) 5 d14Data
def d14States := dagTrace d14Mask d14Stock 5 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNode d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 2 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 5 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 2 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 2 d14Check = true := by decide +kernel
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 2 d14States d14Moves d14Links 0) d14Stock 5 = true := d14RootAll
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

def d15Mask : Word := 0x33333333333333330000000000000000
def d15Goal : Word := 0x33333200303000000000000000000000
def d15Stock : List Word := [0x22222222222222220000000000000000, 0x30303030303030300000000000000000, 0x33003300330033000000000000000000, 0x33330000333300000000000000000000, 0x33333333000000000000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [53864, 305232, 578145, 829508, 1102409]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[105, 108, 92, 93, 84, 85, 109, 112, 113, 120, 117, 116, 104, 77, 80, 81, 88, 89, 97, 100, 101, 76, 68, 69], rfl⟩
def d15Sample : DagSample := (0xd06c281c09a5d2c9749a6d26170ca6d2c170986c22954c86c28954926922150c26928150d069, 17)
def d15Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d15Data : Forest := fun i => decodeNode 1 6 0x3e i
def d15Tags := dagTraceTags d15Mask 17 (dagTagBases d15Stock 0x1955575555fd56ffd474b5 0x1044551115ec44bb9074b4 17) 5 d15Data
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

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333200303000003300000000000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [53864, 305232, 553008, 815144, 1077272, 1353748]
def c2Cuts : List Bound := [d0Fact, d6Fact, d12Fact, d13Fact, d14Fact, d15Fact]
def c2Chart : Option RowChart := some ⟨[105, 108, 60, 61, 84, 85, 92, 93, 56, 57, 109, 112, 104, 29, 41, 44, 45, 48, 49, 52, 53, 76, 77, 80], rfl⟩
def c2Sample : DagSample := (0x181c0c0702215092692c9a4a070309a45269341b03a5d0e8f45a3d1a8f4b25d0e170383c160f0683c2c1702a550c8e45239188e4a2550a1503038140e0603828150d069, 30)
def c2Links : DagLinks := dagLookupLinks 0x1142284508a1142284508830c609410803002004007e2f49d93b0760e85d0391720e05c0380700e01c0344608b1149a36460794b41152203140d801 0x29c4853890a7d213b1e26330486789f0f1431427c3e4c650918f1299424c3c47e88770e0dc9f1062045292864f4d31e1534847e88730e0a31f0f62045e92830f8cb1f21f4a41894618f099a51f32a3c65077d10e61c1793224c7c39880dfa21ac3e3327e624c4bc96166202267c34c50ae1e94c38272664a4b08b1910f441f8703a4b06b190c03e17e882b0fc4e1c0893f0f2661a4b42c96046320667c08cac098a0003f 11 4 12 6 1 6
def c2Data : Forest := fun i => decodeNode 6 18 0xf48858a1ac3e64ca19328530f12f442bd249f4a23128832a20ca08f441b0e06f44170f8593f164c4592c158805c3d130e04933124b0463213d102c380a4b02632080f82f44070fc1c38064fc1933064b4192c058c8133e04cac1314040fc0 i
def c2Tags := dagTraceTags c2Mask 30 (dagTagBases c2Stock 0xffc6318f7ee739de47ffff86fffb9d20fff1886df07c1 0x7e84210f0e6318d8c6f7bd867deb19207bd0806df07c0 30) 8 c2Data
def c2States := dagTrace c2Mask c2Stock 8 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNode c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 42 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 8 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 42 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_0 : treeBlock 0 32 c2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_32 : treeBlock 32 10 c2Check = true := by decide +kernel
theorem c2Mrg_0_0 : treeBlock 0 42 c2Check = true := @treeBlock_merge 0 32 10 c2Check c2Blk_0 c2Blk_32
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 42 c2States c2Moves c2Links 0) c2Stock 8 = true := c2RootAll
theorem c2Known : Known c2Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d15Lower) d14Lower) d13Lower) d12Lower) d6Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ c2Autos _ _ _ c2Known _ c2Roots c2Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c2Fact : Bound := (c2Mask, c2Stock, 9, c2Goal)

def d16Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def d16Goal : Word := 0xc0c0800000000000c00000000000000
def d16Stock : List Word := [0x8080808080808080808080808080808, 0xc000c000c000c000c000c000c000c00, 0xc0c00000c0c00000c0c00000c0c0000, 0xc0c0c0c000000000c0c0c0c00000000, 0xc0c0c0c0c0c0c0c0000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [54890, 291890, 554026, 816154, 1103403]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[107, 59, 58, 114, 115, 122, 123, 107, 59, 58, 114, 115, 43, 50, 51, 99, 106, 42, 75, 82, 83, 90, 91, 98], rfl⟩
def d16Sample : DagSample := (0xa472319cc6673259acc472319ac64720d8ec563b198ec566b0d0e8543a190e8d46b, 15)
def d16Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d16Data : Forest := fun i => decodeNode 1 6 0x3e i
def d16Tags := dagTraceTags d16Mask 15 (dagTagBases d16Stock 0x7f11ffffd7b857fbaf1 0x6e016eef46a846ebaf0 15) 5 d16Data
def d16States := dagTrace d16Mask d16Stock 5 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNode d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 1 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 5 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 1 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_0 : treeBlock 0 1 d16Check = true := by decide +kernel
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 1 d16States d16Moves d16Links 0) d16Stock 5 = true := d16RootAll
theorem d16Known : Known d16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Lower : Lower d16Mask d16Stock d16Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ d16Autos _ _ _ d16Known _ d16Roots d16Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d16Fact : Bound := (d16Mask, d16Stock, 6, d16Goal)

def d17Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def d17Goal : Word := 0xcc00c800c0000000cc00000000000000
def d17Stock : List Word := [0x88008800880088008800880088008800, 0xc000c000c000c000c000c000c000c000, 0xcc000000cc000000cc000000cc000000, 0xcc00cc0000000000cc00cc0000000000, 0xcc00cc00cc00cc000000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [54890, 310362, 554026, 816154, 1096734]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[94, 95, 107, 110, 58, 59, 62, 63, 111, 122, 123, 126, 106, 31, 43, 46, 47, 78, 79, 90, 91, 30, 27, 42], rfl⟩
def d17Sample : DagSample := (0x279789c6e259ac9c5e171b83e3f178fc566b0f0f85c3e351b83e5f0d8ec563b2d97c3c5e0d0e8543a2d178d46b, 20)
def d17Links : DagLinks := dagLookupLinks 0x80401e2f0783c1e0e17034582c058ac03401 0x7012340c1a660c01059982b0e132588620399918c50a0644026180f080482010001f 9 4 12 4 1 6
def d17Data : Forest := fun i => decodeNode 4 16 0x24d330601053303c38192c16201332131410321026101e10121008101f0 i
def d17Tags := dagTraceTags d17Mask 20 (dagTagBases d17Stock 0xf93336fecd96dfedef32271e1 0xf02230b645049baded10a71e0 20) 6 d17Data
def d17States := dagTrace d17Mask d17Stock 6 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNode d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 15 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 6 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 15 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Blk_0 : treeBlock 0 15 d17Check = true := by decide +kernel
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 15 d17States d17Moves d17Links 0) d17Stock 6 = true := d17RootAll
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

def d18Mask : Word := 0xcccccccc00000000cccccccc00000000
def d18Goal : Word := 0xccccc8c000000000cc00000000000000
def d18Stock : List Word := [0x88888888000000008888888800000000, 0xc0c0c0c000000000c0c0c0c000000000, 0xcc00cc0000000000cc00cc0000000000, 0xcccc000000000000cccc000000000000, 0xcccccccc000000000000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [54890, 314466, 554034, 816170, 1100838]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[107, 59, 62, 63, 102, 103, 58, 110, 114, 115, 111, 118, 99, 106, 47, 50, 51, 54, 55, 98, 43, 46, 39, 42], rfl⟩
def d18Sample : DagSample := (0x6c66319c8c66b171b85e3f1b8fc566b170f86c3e351b84e67158ec663b3199c4c66150e8643a31198d46b, 19)
def d18Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d18Data : Forest := fun i => decodeNode 1 6 0x3e i
def d18Tags := dagTraceTags d18Mask 19 (dagTagBases d18Stock 0x793334d9987fb367799171e1 0x302238488836a267688371e0 19) 5 d18Data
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

def d19Mask : Word := 0xcccccccccccccccc0000000000000000
def d19Goal : Word := 0xccccc8c0c0c000000000000000000000
def d19Stock : List Word := [0x88888888888888880000000000000000, 0xc0c0c0c0c0c0c0c00000000000000000, 0xcc00cc00cc00cc000000000000000000, 0xcccc0000cccc00000000000000000000, 0xcccccccc000000000000000000000000]
def d19Witnesses := unpackWitnesses d19Stock [54890, 306258, 579171, 830534, 1100870]
def d19Cuts : List Bound := []
def d19Chart : Option RowChart := some ⟨[107, 87, 94, 95, 102, 103, 86, 110, 114, 115, 122, 111, 99, 106, 78, 79, 82, 83, 90, 91, 98, 70, 71, 75], rfl⟩
def d19Sample : DagSample := (0xc6722d9acc466271b89e5f2d97c966b27178b45e2399c8e572995c8c6623158c66b29158d46b, 17)
def d19Links : DagLinks := dagLookupLinks 0x119 0x381f 3 1 5 2 1 3
def d19Data : Forest := fun i => decodeNode 1 6 0xc7e i
def d19Tags := dagTraceTags d19Mask 17 (dagTagBases d19Stock 0x1e4958db52fc14f7f49ce5 0x1400544912fc0465b19ce4 17) 5 d19Data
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

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccc8c0c0c00000cc00000000000000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [54890, 306258, 554034, 816170, 1078298, 1354774]
def c3Cuts : List Bound := [d1Fact, d7Fact, d16Fact, d17Fact, d18Fact, d19Fact]
def c3Chart : Option RowChart := some ⟨[107, 59, 62, 63, 86, 87, 94, 95, 102, 103, 58, 110, 99, 106, 43, 46, 47, 50, 51, 54, 55, 70, 71, 78], rfl⟩
def c3Sample : DagSample := (0x3e5f0f8fc5e3f1b8fcb65f0f1783c3e170f86c3e2d1782e570d8ec563b198eca6570b158343a150e8643a29158d46b, 21)
def c3Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c3Data : Forest := fun i => decodeNode 1 2 0x0 i
def c3Tags := dagTraceTags c3Mask 21 (dagTagBases c3Stock 0x2318c6e739dfffff7fee77ff8c5f07c1 0x210866318ddef7b77ac67de841f07c0 21) 8 c3Data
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
theorem c3Known : Known c3Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d19Lower) d18Lower) d17Lower) d16Lower) d7Lower) d1Lower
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c3Fact : Bound := (c3Mask, c3Stock, 9, c3Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def c4Goal : Word := 0xf0f0a00000000000f00000000000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [53864, 553008, 815144, 1077272, 1364521]
def c4Cuts : List Bound := []
def c4Chart : Option RowChart := some ⟨[105, 107, 58, 59, 56, 57, 112, 113, 114, 115, 120, 122, 41, 43, 48, 49, 50, 51, 97, 99, 104, 106, 40, 24], rfl⟩
def c4Sample : DagSample := (0x249a4a070309c0c269189c4363b158ec663b181c0343a150e8643a159ac3239148e46239351ac52690c0e05038180e0d069, 22)
def c4Links : DagLinks := dagLookupLinks 0x9 0x3d 2 1 6 1 1 3
def c4Data : Forest := fun i => decodeNode 1 7 0x7a i
def c4Tags := dagTraceTags c4Mask 22 (dagTagBases c4Stock 0xf888c7fffff6ff73a5dfff0778827c3f1 0xf00084eeef74dd52a19bbd077882fc3d0 22) 5 c4Data
def c4States := dagTrace c4Mask c4Stock 5 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNode c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 1 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 5 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 1 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_0 : treeBlock 0 1 c4Check = true := by decide +kernel
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 1 c4States c4Moves c4Links 0) c4Stock 5 = true := c4RootAll
theorem c4Known : Known c4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c4Fact : Bound := (c4Mask, c4Stock, 6, c4Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0c0f0f00000f000000000000000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [314468, 555060, 817196, 1079324, 1353748]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[60, 61, 62, 63, 102, 103, 108, 109, 92, 93, 94, 95, 100, 101, 30, 31, 44, 45, 46, 47, 52, 53, 54, 55], rfl⟩
def c5Sample : DagSample := (0x261983c541b1985c66261503c5c171b0986c231506c3c161b08c6622150c86c0b95c3e3f178fc6e3f0b1583c3e170f86c3e0a9543a3d168f46a3d3299c28540e0f0583c1a0f0c866, 32)
def c5Links : DagLinks := dagLookupLinks 0x9209209209209209209209209209209209209018e18c18a18a08a08a08a08a08628608608418408218208018008008007e17837807807617607607417407026e16e06646415e35c15a15815805614e44644224013083002c2054002 0x3b0106a020d004198083a01972030e0041b80e330106cc60d58c1a19833030646388c0918c9e3033c5e018ba4f16b1e2c03c34020ac04128181901c5402090090d8141801c520388c0994009270114c02094c9521922303244024858c8d80ea06303e66478c98e9929c3243663c680d8c8131801a2e67c58c78ae1c1493327258498dc8b10906201e66e38ccc69938c3261663e28c6c498a080330e06418098280f040130602408020081f8003e 12 5 12 6 1 7
def c5Data : Forest := fun i => decodeNode 6 18 0x10c006670189c042401c898c1c6306ccc1b0306cc71893c4ccf1300c4a4f1063c400f100103c040e01c2404880112004083251cc9070321c0487632198c0533210c98432510c90431e100d8402610068433e08c782c38064cc192c058dc162105880133704ccc132704c98131f04c6c1314040cc103204098101e0404c101204020103f000f80 i
def c5Tags := dagTraceTags c5Mask 32 (dagTagBases c5Stock 0xffbe2231b375ddef4ccbffde0765ddceb013fc210003c3e0 0x899c00213264cce76443775adf21998c76d3fc000003c3e0 32) 6 c5Data
def c5States := dagTrace c5Mask c5Stock 6 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNode c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 60 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 6 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 60 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 32 c5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_32 : treeBlock 32 28 c5Check = true := by decide +kernel
theorem c5Mrg_0_0 : treeBlock 0 60 c5Check = true := @treeBlock_merge 0 32 28 c5Check c5Blk_0 c5Blk_32
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 60 c5States c5Moves c5Links 0) c5Stock 6 = true := c5RootAll
theorem c5Known : Known c5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c5Autos _ _ _ c5Known _ c5Roots c5Mrg_0_0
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
def c6Goal : Word := 0xff00c000f000000000000000000000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [314468, 567376, 829508, 1100870, 1353748]
def c6Cuts : List Bound := []
def c6Chart : Option RowChart := some ⟨[102, 103, 86, 87, 84, 85, 112, 113, 114, 115, 116, 117, 70, 71, 80, 81, 82, 83, 98, 99, 100, 101, 52, 53], rfl⟩
def c6Sample : DagSample := (0x1b1986870311c0c4660b95ca2712395ca6570b158a07023158a4560a9548e6722954a2553299c285423198885428150c866, 22)
def c6Links : DagLinks := dagLookupLinks 0x9 0x3e 2 1 6 1 1 3
def c6Data : Forest := fun i => decodeNode 1 7 0x7c i
def c6Tags := dagTraceTags c6Mask 22 (dagTagBases c6Stock 0xffffffd11296ffb5a6efff9bb4a43c3e0 0x3777bfc0021cdd94b2abbdbbb4203c3e0 22) 5 c6Data
def c6States := dagTrace c6Mask c6Stock 5 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNode c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 1 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 5 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 1 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Blk_0 : treeBlock 0 1 c6Check = true := by decide +kernel
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 1 c6States c6Moves c6Links 0) c6Stock 5 = true := c6RootAll
theorem c6Known : Known c6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ c6Autos _ _ _ c6Known _ c6Roots c6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c6Fact : Bound := (c6Mask, c6Stock, 6, c6Goal)

def c7Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def c7Goal : Word := 0xff00fa00f0000000ff00000000000000
def c7Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [53864, 571480, 815144, 1077272, 1357852]
def c7Cuts : List Bound := []
def c7Chart : Option RowChart := some ⟨[92, 93, 94, 95, 105, 107, 108, 110, 56, 57, 58, 59, 104, 106, 30, 31, 41, 43, 44, 45, 46, 47, 76, 77], rfl⟩
def c7Sample : DagSample := (0xb038340e0b26926970586c149a4986c26170d06c0f97c363b158ecb65f0f178343a150e8b45e0e9743239148e4b25d351ac385c0c0e050382c170d069, 27)
def c7Links : DagLinks := dagLookupLinks 0x190c86432190c0e030171b85c2e161a8d42834098c864111884405e02 0x17024598f15c3c5190130304ccc1201044cc10c383e4dce933364b0c6332d8aca6272588083321cc50603214098401e0c0482008040fc003d 9 4 12 5 1 6
def c7Data : Forest := fun i => decodeNode 5 17 0x249b1e430f18c80b330380818cc0987019370c99864b02c66162b0b138588026641314081904098203c10120804040fc007a0 i
def c7Tags := dagTraceTags c7Mask 27 (dagTagBases c7Stock 0xff3339f7599add17ffbc379994801fe10123c3e1 0x3ce2231a6488a5a06eeb4368884001fe101a3c3c0 27) 6 c7Data
def c7States := dagTrace c7Mask c7Stock 6 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNode c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 24 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 6 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 24 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_0 : treeBlock 0 24 c7Check = true := by decide +kernel
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 24 c7States c7Moves c7Links 0) c7Stock 6 = true := c7RootAll
theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ c7Autos _ _ _ c7Known _ c7Roots c7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c7Fact : Bound := (c7Mask, c7Stock, 7, c7Goal)

def c8Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c8Goal : Word := 0xfac0000000000000000000000000
def c8Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [53864, 314468, 576610, 840289, 1100870, 1362982]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[102, 103, 105, 107, 108, 109, 110, 111, 102, 103, 105, 107, 99, 100, 101, 104, 106, 45, 46, 47, 70, 71, 73, 75], rfl⟩
def c8Sample : DagSample := (0x159ac966b329b4d46e149a49269321b0d06c1399c8e67319acc6673299cd46b131988c66309a4c46632198d069, 20)
def c8Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c8Data : Forest := fun i => decodeNode 1 2 0x0 i
def c8Tags := dagTraceTags c8Mask 20 (dagTagBases c8Stock 0xffffffffffff24933db6d0ff6ecfc9 0x777dfbbbefdd04122cb2d0f74ecf88 20) 5 c8Data
def c8States := dagTrace c8Mask c8Stock 5 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNode c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 0 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 5 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 0 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
theorem c8Blk_0 : treeBlock 0 0 c8Check = true := rfl
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 0 c8States c8Moves c8Links 0) c8Stock 5 = true := c8RootAll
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

def c9Mask : Word := 0xffffffff00000000ffffffff00000000
def c9Goal : Word := 0xfffffac000000000ff00000000000000
def c9Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def c9Witnesses := unpackWitnesses c9Stock [53864, 314468, 576610, 815152, 1077288, 1362982]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[102, 103, 105, 107, 108, 61, 62, 63, 56, 57, 58, 59, 99, 100, 101, 104, 106, 47, 48, 49, 50, 51, 52, 53], rfl⟩
def c9Sample : DagSample := (0xd0661b0f8c870311c0d46c178f46e3d309c0c669181c0c070168f4c86c159ac563b198ecd46e149a4543a190e8d06c1399c5239188e4c6673299cd46b131985038180e0c46632198d069, 33)
def c9Links : DagLinks := dagLookupLinks 0xc206103081840c206103081840c10e007001800c006003001800bf0df82fc17e0bf05f06f437a0bc0dd86ec1760bb05d82ec1741b90dc82e41701b70db82dc16e0b705b82dc16a2b40d986c83621b105806b855a1ad05606ac3541a90d38a9c14c1a50d2068c33c59d0ce066c33229714a8a503261920c8863c51a28c0c6022c3122871428a0c5060820c085f48f817c03d85e06ec2750b989c82e026f0b781bc0d456a03501a04ce167031917c8b835c02c8d586ac052229014428ea4609d30e806c432218849d44c11b58d80074001 0x7e0107e01c790107d0187d3247c010780107c01c780187b00c7a00c7b9307a324780107901c78018773247000c763287501c7500c5801c5901c6d3186f00c74324660187332473324710245601c733326c0326802a6501a72012713247001c530346d31c6f01c6e3285101c6d324500105531c6c3246b01c6b00c6a31c690286933068018533346701c663285f01c653245e0106101c64010630346201c6100c5c010603325f0325e01e5d00e5c01c5400c5bc3c5a6305300c5931c5200c5100c59324580245100c57324560245500c543325332a5231a510325001e4f3282c0244e03c3d3243a318220284d01c4232a4c31a300264b01e4a33c3c3182404049330480302101c3b3244731c4601c4532a3a31a2f0262001e446304393e4233e41326403253f3243703e330363e0262e01a1f0121c0283d63e3c6363b6263a33e3932a3603e320362d0261d01e2601d1b01c380123732a3631a2c0263501e34631243353301e3200e310283063e2f33e2e32a2d31a2c03e2b0362a01e2901d2801c27011263182563e24636236262233e2132a2003e1f02a1e01a1d00e1c00d1b00c1af4419c381893f179371692c1563f1463e13637126361162b106270f6200e33e0d3360c32b0b32a0a31b0931a083140703e0603605027040260301f0201e010080003f 13 5 12 7 1 7
def c9Data : Forest := fun i => decodeNode 7 19 0x39d8c93480e60930a864950072900c51324a0651340326192463328002500c91f80e3e01c78650ecc91d1923800c6c638d4cc1a00c3401c62650c0c9178082e0345a038b40315999290325203ca4039480e28c3c4ac6094c911012223244004880030f9991c32a38634700c8e00f1c3283207860070b18d1501e2a67850cc090181231c2203844ca87b180d93e1867c30c9861928c3241804c318f8531b0a6261467c28ca850090a32a106342007843188701e0e01c1c0a0331f0533e0a65414c68281f050360a03c14074280e050110a630118f81b1b036260667c0cca8181f0302a060340c03818068300c07e88070e00c9f8193703258058fc0b1f0163702c6c058ac0b13816200267c04cd809958132a0263604c68098a0103e0206c0409c08130101f0203c04020081f80 i
def c9Tags := dagTraceTags c9Mask 33 (dagTagBases c9Stock 0x2e7b333ceeee666184e9ffb2ce70c4669b001ed3cc0d2e8fc1 0x2e6a2238e848222088c16ea28b30c022897a1ed2c80f2e8f80 33) 7 c9Data
def c9States := dagTrace c9Mask c9Stock 7 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNode c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 127 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 7 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 127 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 32 c9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_32 : treeBlock 32 32 c9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_64 : treeBlock 64 32 c9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_96 : treeBlock 96 31 c9Check = true := by decide +kernel
theorem c9Mrg_0_0 : treeBlock 0 64 c9Check = true := @treeBlock_merge 0 32 32 c9Check c9Blk_0 c9Blk_32
theorem c9Mrg_0_64 : treeBlock 64 63 c9Check = true := @treeBlock_merge 64 32 31 c9Check c9Blk_64 c9Blk_96
theorem c9Mrg_1_0 : treeBlock 0 127 c9Check = true := @treeBlock_merge 0 64 63 c9Check c9Mrg_0_0 c9Mrg_0_64
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 127 c9States c9Moves c9Links 0) c9Stock 7 = true := c9RootAll
theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c9Autos _ _ _ c9Known _ c9Roots c9Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c9Fact : Bound := (c9Mask, c9Stock, 8, c9Goal)

def c10Mask : Word := 0xffffffffffffffff0000000000000000
def c10Goal : Word := 0xfffffac0f0f000000000000000000000
def c10Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c10Witnesses := unpackWitnesses c10Stock [53864, 314468, 567376, 840289, 1091652, 1363014]
def c10Cuts : List Bound := []
def c10Chart : Option RowChart := some ⟨[102, 103, 105, 107, 108, 93, 94, 95, 84, 85, 86, 87, 99, 100, 101, 104, 106, 79, 80, 81, 82, 83, 88, 89], rfl⟩
def c10Sample : DagSample := (0x341c0c47027974c2702c974c666281c09a5d301c0d06c259ac8e57329b4a657249a48c56321b0a4562399c8a55319aca2553299cd46b231988854309a4a05432198d069, 30)
def c10Links : DagLinks := dagLookupLinks 0xbc0bc0bc0bc0ba1b81b80b80b61b60b41b40b40b21b01ae1ac1ac0ac0aa1a81a61a41a02a009e19c19a19819239018c28828617e47a27817617416e36c16826806806045845805805805805805615414a54244203a43a0324285280033001 0x1e8083d01c78020f0071d0083b01076038e8c61d00e3a31864030e4061c9943801c62030bc0618012373286cc64d40c948092f0186a650cc071a3123300c64650c58c9818caf0325a024bcca1700e2d02858c48b189163192b0325401cad89153122902846668a0ca0e0181a0244e65484c6930131801e2a03c94cc5249f2363e4464a7c0f8d80c2193e40650780f8a00f1f32a3c63468098e80f1c93e36650680f8c80f1893e2ec7c59890a81f1400e27e884b0e08c9f9093e1f26c3a4b06b1f8c63716c4028cf8499b0832a0e63418c50281f040360604c0807808040003f 12 5 12 6 1 7
def c10Data : Forest := fun i => decodeNode 6 18 0x1ce4073401cbcc62a3289c0727328898ca13287d891e00c78ca1d63270c65c3286c071b028698c9762459891502854ca1232a4409913312a4f8963e24c94993e20ca0832a18c68601e1a4f84328100f8401e124f8363e0d890303e0c0383f44070e0193f064f81936064b0163f058dc162004cf8133604ca8131a04c50103e040d81026040781008040fc0 i
def c10Tags := dagTraceTags c10Mask 30 (dagTagBases c10Stock 0xd6eaabafee55514296a8924b577db604356b88a4f8fc9 0xd4c88b2c2811104a96201048466cb264356980f4f8f88 30) 7 c10Data
def c10States := dagTrace c10Mask c10Stock 7 c10Data
def c10MoveCert : List (DagMoveRecord 128) := []
def c10Moves := dagMoves c10MoveCert
theorem c10Autos : DagMovesOK c10Mask c10Goal 128 c10Moves := dagMovesOfCheck (by decide +kernel)
def c10Check := dagCheckNode c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) 62 c10States c10Moves c10Links c10Sample c10Tags
def c10RootAt (token : Nat) : Bool :=
  let s := rootState c10Stock 7 token
  !dagAllowedRoot c10Witnesses s.2.1 || dagLocal c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) s ||
  dagRef 62 c10States c10Moves c10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootAll : treeBlock 0 64 c10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Blk_0 : treeBlock 0 32 c10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Blk_32 : treeBlock 32 30 c10Check = true := by decide +kernel
theorem c10Mrg_0_0 : treeBlock 0 62 c10Check = true := @treeBlock_merge 0 32 30 c10Check c10Blk_0 c10Blk_32
theorem c10Roots : dagCheckRoots c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) c10Witnesses (dagRef 62 c10States c10Moves c10Links 0) c10Stock 7 = true := c10RootAll
theorem c10Known : Known c10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower c10Mask c10Stock c10Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ c10Autos _ _ _ c10Known _ c10Roots c10Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c10Fact : Bound := (c10Mask, c10Stock, 8, c10Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xfffffac0f0f00000ff00000000000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [53864, 314468, 567376, 815152, 1077288, 1339416, 1615892]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact, c10Fact]
def f7Chart : Option RowChart := some ⟨[102, 103, 105, 107, 108, 61, 62, 63, 84, 85, 86, 87, 99, 100, 101, 104, 106, 43, 44, 45, 46, 47, 48, 49], rfl⟩
def f7Sample : DagSample := (0xb95c363b158ec663b2995c2c560d0e8543a190e8a4560a9543239148e4623928954ca67351ac28540c0e05038180e0a05432198d069, 24)
def f7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def f7Data : Forest := fun i => decodeNode 1 2 0x0 i
def f7Tags := dagTraceTags f7Mask 24 (dagTagBases f7Stock 0x8c63c7739dbbfffe7c739cb98c6346ffc182f83f81 0x84387318d9bdef66c6318b1842142ffc080f83f00 24) 10 f7Data
def f7States := dagTrace f7Mask f7Stock 10 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 0 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 10 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 0 f7States f7Moves f7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel
theorem f7Blk_0 : treeBlock 0 0 f7Check = true := rfl
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 0 f7States f7Moves f7Links 0) f7Stock 10 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c10Lower) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 11 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def f7Fn (x : Fin 7 → Bool) : Bool :=
  (340282260512854588864309895684247519232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def f7Raw : List (BitVec 128) :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000]

def f7Target : BitVec 128 := 0xfffffac0f0f00000ff00000000000000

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
theorem f7ExactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 f7Fn t) : 11 ≤ t := by
  have lower : Lower (fullMask 128) (f7Raw.map BitVec.toNat) f7Target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) f7Raw f7Target 11 f7Fn f7Raw_ok f7Goal_ok lower t h

open PEqualNP.CircuitLowerBounds

def c11 : Circuit :=
  { gates := [
      { op := .and, inputs := [0, 6] },
      { op := .or,  inputs := [7, 4] },
      { op := .and, inputs := [2, 6] },
      { op := .and, inputs := [1, 9] },
      { op := .or,  inputs := [10, 3] },
      { op := .and, inputs := [11, 5] },
      { op := .and, inputs := [4, 6] },
      { op := .or,  inputs := [12, 13] },
      { op := .and, inputs := [8, 5] },
      { op := .or,  inputs := [9, 15] },
      { op := .and, inputs := [16, 14] }
    ],
    output := 17 }

theorem c11_fan : PEqualNP.MetaComplexity.FanInTwo c11 := by
  simp [c11, PEqualNP.MetaComplexity.FanInTwo]

theorem c11_eval_vec : (c11.gates.foldl hcsStep f7Raw).getD c11.output 0 = f7Target := by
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

theorem eval_c11 (x : Fin 7 → Bool) : c11.eval (List.ofFn x) = f7Fn x := by
  let idx := PEqualNP.MetaComplexity.tableIndex x
  have hlt : idx < 128 := tableIndex_7_lt x
  have hbank : f7Raw.map (fun v => v.getLsbD idx) = List.ofFn x := by
    have h1 : (f7Raw.map (fun v => v.getLsbD idx) == List.ofFn fun j : Fin 7 => idx.testBit j.val) = true :=
      hcsCheckPow_spec f7Raw_ok (Nat.zero_le idx) (show idx < 0 + 2 ^ 7 by omega)
    rw [beq_iff_eq.mp h1]
    congr 1
    funext j
    exact tableIndex_7_bit x j
  have hbits := hcsFoldBits f7Raw ⟨idx, hlt⟩ c11.gates c11_fan
  change (c11.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn x)).getD c11.output false = f7Fn x
  rw [← hbank, ← hbits, ← hcsGetDBit, c11_eval_vec]
  rfl

end PEqualNP.Outside.V_meta_110867__k11_aux

open PEqualNP.Outside.V_meta_110867__k11_aux in
theorem PEqualNP.Outside.V_meta_110867__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512854588864309895684247519232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282260512854588864309895684247519232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨⟨c11, by simp [c11, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel, eval_c11⟩, f7ExactLower⟩
