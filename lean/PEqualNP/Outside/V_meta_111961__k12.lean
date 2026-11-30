import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111961__k12_aux

abbrev Word := Nat
abbrev Bound := Nat × List Word × Nat × Word
abbrev RowChart := { rows : List Nat // rows.length = 24 }
abbrev DagSample := Nat × Nat
abbrev DagLinks := Nat → Nat → Option (Nat × Nat)
abbrev Forest := Nat → Nat × Nat
abbrev DagMoveRecord (width : Nat) := (List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) n

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  forceNat (unpack packed width index) fun entry =>
    forceNat (entry &&& ((1 <<< parentWidth) - 1)) fun par =>
      forceNat (entry >>> parentWidth) fun tok => (par, tok)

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

end PEqualNP.Outside.V_meta_111961__k12_aux
namespace PEqualNP.Outside.V_meta_111961__k12_aux.PackedRect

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

end PEqualNP.Outside.V_meta_111961__k12_aux.PackedRect
namespace PEqualNP.Outside.V_meta_111961__k12_aux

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
  forceNat (unpack index indexWidth parent) fun entry =>
  forceNat (entry &&& ((1 <<< sizeBits) - 1)) fun size =>
  forceNat (entry >>> sizeBits) fun offset =>
  forceNat (tokenBits + destinationBits + autoBits) fun width =>
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        forceNat ((lo+hi)/2) fun mid =>
        forceNat (unpack data width mid) fun code =>
        forceNat (code &&& ((1 <<< tokenBits) - 1)) fun key =>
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

def SampleOK (mask goal : Nat) (sample : Nat × Nat) : Prop :=
  ∀ m < sample.2,
    let code := unpack sample.1 18 m
    goal.testBit (code &&& 511) = true ∧
    mask.testBit (code >>> 9) = true ∧
    goal.testBit (code >>> 9) = false

def sampleCheck (mask goal : Nat) (sample : Nat × Nat) : Bool :=
  treeBlock 0 sample.2 fun m =>
    let code := unpack sample.1 18 m
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n

theorem sampleOfCheck {mask goal : Nat} {sample : Nat × Nat}
    (ok : sampleCheck mask goal sample = true) : SampleOK mask goal sample := by
  intro m hm
  have h := treeBlock_at ok (Nat.zero_le m) (by simpa using hm)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def TagOK (sample : Nat × Nat) (w : Nat) (tag : Nat × Nat) : Prop :=
  Masked (fullMask sample.2) tag.1 ∧
  Masked (fullMask sample.2) tag.2 ∧
  ∀ m < sample.2,
    let code := unpack sample.1 18 m
    tag.1.testBit m = w.testBit (code &&& 511) ∧
    tag.2.testBit m = w.testBit (code >>> 9)

def tagCheckEntry (sample : Nat × Nat) (e : Nat × (Nat × Nat)) : Bool :=
  let full := fullMask sample.2
  (e.2.1 &&& full == e.2.1) && (e.2.2 &&& full == e.2.2) &&
  treeBlock 0 sample.2 fun m =>
    let code := unpack sample.1 18 m
    (e.2.1.testBit m == e.1.testBit (code &&& 511)) &&
    (e.2.2.testBit m == e.1.testBit (code >>> 9))

def tagBasesCheck (sample : Nat × Nat) (root : List (Nat × (Nat × Nat))) : Bool :=
  root.all (tagCheckEntry sample)

theorem tagBasesOfCheck {sample : Nat × Nat} {root : List (Nat × (Nat × Nat))}
    (ok : tagBasesCheck sample root = true) :
    ∀ e ∈ root, TagOK sample e.1 e.2 := by
  intro e he
  have h1 := List.all_eq_true.mp ok e he
  simp only [tagCheckEntry, Bool.and_eq_true, beq_iff_eq] at h1
  refine ⟨h1.1.1, h1.1.2, fun m hm => ?_⟩
  have h2 := treeBlock_at h1.2 (Nat.zero_le m) (by simpa using hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

theorem maskedBitFalse {width x m : Nat} (hm : Masked (fullMask width) x) (hge : ¬ m < width) :
    x.testBit m = false := by
  have eq := congrArg (fun n => n.testBit m) hm
  simpa [fullMask, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hge] using eq.symm

theorem maskedGateWord {mask op x y : Nat} (hx : Masked mask x) (hy : Masked mask y) :
    Masked mask (dagGateWord mask op x y) := by
  unfold dagGateWord Masked
  split
  · apply Nat.eq_of_testBit_eq; intro i
    have ex := congrArg (fun n => n.testBit i) hx
    have ey := congrArg (fun n => n.testBit i) hy
    simp only [Nat.testBit_and] at ex ey ⊢
    cases hm : mask.testBit i <;> simp [hm] at ex ey ⊢ <;> simp [ex, ey]
  · split
    · apply Nat.eq_of_testBit_eq; intro i
      have ex := congrArg (fun n => n.testBit i) hx
      have ey := congrArg (fun n => n.testBit i) hy
      simp only [Nat.testBit_and, Nat.testBit_or] at ex ey ⊢
      cases hm : mask.testBit i <;> simp [hm] at ex ey ⊢ <;> simp [ex, ey]
    · apply Nat.eq_of_testBit_eq; intro i
      have ex := congrArg (fun n => n.testBit i) hx
      simp only [Nat.testBit_and, Nat.testBit_xor] at ex ⊢
      cases hm : mask.testBit i <;> simp [hm] at ex ⊢ <;> simp [ex]

theorem tagOK_zero (sample : Nat × Nat) : TagOK sample 0 (0, 0) :=
  ⟨by simp [Masked], by simp [Masked], fun _ _ => by simp⟩

theorem tagOK_gate {mask goal op x y : Nat} {sample : Nat × Nat} {sx sy : Nat × Nat}
    (goalMask : Masked mask goal) (sok : SampleOK mask goal sample)
    (hx : TagOK sample x sx) (hy : TagOK sample y sy) :
    TagOK sample (dagGateWord mask op x y)
      (dagGateWord (fullMask sample.2) op sx.1 sy.1,
       dagGateWord (fullMask sample.2) op sx.2 sy.2) := by
  refine ⟨maskedGateWord hx.1 hy.1, maskedGateWord hx.2.1 hy.2.1, fun m hm => ?_⟩
  obtain ⟨hp, mn, _⟩ := sok m hm
  have mp : mask.testBit ((unpack sample.1 18 m) &&& 511) = true := positiveInMask goalMask hp
  have fm : (fullMask sample.2).testBit m = true := by
    simp [fullMask, Nat.testBit_two_pow_sub_one, hm]
  obtain ⟨hx1, hx2⟩ := hx.2.2 m hm
  obtain ⟨hy1, hy2⟩ := hy.2.2 m hm
  unfold dagGateWord
  split
  · simp [Nat.testBit_and, hx1, hx2, hy1, hy2]
  · split
    · simp [Nat.testBit_or, hx1, hx2, hy1, hy2]
    · simp [Nat.testBit_xor, mp, mn, fm, hx1, hx2]

theorem tagRootMem {root : List (Nat × (Nat × Nat))} {tok : Nat} {e : Nat × (Nat × Nat)}
    (h : e ∈ dagTagRoot root tok) : e ∈ root := by
  induction root generalizing tok with
  | nil => simp [dagTagRoot] at h
  | cons x xs ih =>
    change e ∈ (if tok &&& 1 == 0 then dagTagRoot xs (tok >>> 1) else x :: dagTagRoot xs (tok >>> 1)) at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht)

theorem tagKeepMem {keep : Bool} {w : Nat} {bank : List (Nat × (Nat × Nat))} {e : Nat × (Nat × Nat)}
    (h : e ∈ dagTagKeep keep w bank) : e ∈ bank := by
  cases keep
  · induction bank with
    | nil => simp [dagTagKeep] at h
    | cons x xs ih =>
      change e ∈ (if Nat.beq x.1 w then xs else x :: dagTagKeep false w xs) at h
      split at h
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ht)
  · exact h

theorem tagInsertMem {tag : Nat × (Nat × Nat)} {bank : List (Nat × (Nat × Nat))} {e : Nat × (Nat × Nat)}
    (h : e ∈ dagTagInsert tag bank) : e = tag ∨ e ∈ bank := by
  induction bank with
  | nil =>
    simp [dagTagInsert] at h
    exact Or.inl h
  | cons x xs ih =>
    change e ∈ (if Nat.ble tag.1 x.1 then tag :: x :: xs else x :: dagTagInsert tag xs) at h
    split at h
    · rcases List.mem_cons.mp h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr ht
    · rcases List.mem_cons.mp h with rfl | ht
      · exact Or.inr List.mem_cons_self
      · rcases ih ht with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem tagGetDOK {sample : Nat × Nat} {bank : List (Nat × (Nat × Nat))}
    (all : ∀ e ∈ bank, TagOK sample e.1 e.2) (i : Nat) :
    TagOK sample (bank.getD i (0, 0, 0)).1 (bank.getD i (0, 0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact tagOK_zero sample
  | some e => exact all e (List.mem_of_getElem? h)

theorem tagStepOK {mask goal token : Nat} {sample : Nat × Nat} {bank : List (Nat × (Nat × Nat))}
    (goalMask : Masked mask goal) (sok : SampleOK mask goal sample)
    (all : ∀ e ∈ bank, TagOK sample e.1 e.2) :
    ∀ e ∈ dagTagStep mask (fullMask sample.2) token bank, TagOK sample e.1 e.2 := by
  intro e he
  unfold dagTagStep at he
  rcases tagInsertMem he with rfl | hm
  · exact tagOK_gate goalMask sok (tagGetDOK all _) (tagGetDOK all _)
  · exact all e (tagKeepMem (tagKeepMem hm))

def dagTraceTagged (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat)
    (forest : Nat → Nat × Nat) (i : Nat) : List (Nat × (Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i

theorem dagTraceTaggedOK {mask goal fuel : Nat} {sample : Nat × Nat}
    {root : List (Nat × (Nat × Nat))} {forest : Nat → Nat × Nat}
    (goalMask : Masked mask goal) (sok : SampleOK mask goal sample)
    (rootOK : ∀ e ∈ root, TagOK sample e.1 e.2) (i : Nat) :
    ∀ e ∈ dagTraceTagged mask sample.2 root fuel forest i, TagOK sample e.1 e.2 := by
  unfold dagTraceTagged
  generalize fuel + 1 = steps
  induction steps generalizing i with
  | zero => intro e he; simp at he
  | succ steps ih =>
    intro e he
    dsimp only at he
    split at he
    · exact rootOK e (tagRootMem he)
    · exact tagStepOK goalMask sok (ih _) e he

def tagHitCount (directed : Bool) (full m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | t :: ts => (if (dagSignalContrast directed full t).testBit m then 1 else 0) + tagHitCount directed full m ts

theorem dagCountStepBits (acc : Nat × Nat × Nat) (col m : Nat) :
    (dagCountStep acc col).1.testBit m = (acc.1.testBit m || col.testBit m) ∧
    (dagCountStep acc col).2.1.testBit m = (acc.2.1.testBit m || (acc.1.testBit m && col.testBit m)) ∧
    (dagCountStep acc col).2.2.testBit m = (acc.2.2.testBit m || (acc.2.1.testBit m && col.testBit m)) := by
  simp [dagCountStep, Nat.testBit_or, Nat.testBit_and]

theorem dagCountSignsSpec (directed : Bool) (full m : Nat) (tags : List (Nat × Nat)) :
    let acc := tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0, 0, 0)
    (acc.1.testBit m = true ↔ 1 ≤ tagHitCount directed full m tags) ∧
    (acc.2.1.testBit m = true ↔ 2 ≤ tagHitCount directed full m tags) ∧
    (acc.2.2.testBit m = true ↔ 3 ≤ tagHitCount directed full m tags) := by
  induction tags with
  | nil => simp [tagHitCount]
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only [List.foldr_cons, tagHitCount]
    obtain ⟨b1, b2, b3⟩ := dagCountStepBits
      (ts.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0, 0, 0))
      (dagSignalContrast directed full t) m
    cases hc : (dagSignalContrast directed full t).testBit m <;>
      simp [b1, b2, b3, hc, h1, h2, h3] <;> omega

theorem tagHitCount_ge_one {directed : Bool} {full m : Nat} {tags : List (Nat × Nat)} {j : Nat}
    (hj : j < tags.length) (h : (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m = true) :
    1 ≤ tagHitCount directed full m tags := by
  induction tags generalizing j with
  | nil => simp at hj
  | cons t ts ih =>
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at h
      simp [tagHitCount, h]
    | succ j =>
      simp only [List.getD_cons_succ] at h
      have := ih (by simpa using hj) h
      simp only [tagHitCount]; omega

theorem tagHitCount_ge_two {directed : Bool} {full m : Nat} {tags : List (Nat × Nat)} {i j : Nat}
    (hi : i < tags.length) (hj : j < tags.length) (hne : i ≠ j)
    (h1 : (dagSignalContrast directed full (tags.getD i (0, 0))).testBit m = true)
    (h2 : (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m = true) :
    2 ≤ tagHitCount directed full m tags := by
  induction tags generalizing i j with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j =>
        simp only [List.getD_cons_zero] at h1
        simp only [List.getD_cons_succ] at h2
        have := tagHitCount_ge_one (by simpa using hj) h2
        simp only [tagHitCount, h1, ite_true]; omega
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_succ] at h1
        simp only [List.getD_cons_zero] at h2
        have := tagHitCount_ge_one (by simpa using hi) h1
        simp only [tagHitCount, h2, ite_true]; omega
      | succ j =>
        simp only [List.getD_cons_succ] at h1 h2
        have := ih (by simpa using hi) (by simpa using hj) (by omega) h1 h2
        simp only [tagHitCount]; omega

theorem tagHitCount_ge_three {directed : Bool} {full m : Nat} {tags : List (Nat × Nat)} {i j k : Nat}
    (hi : i < tags.length) (hj : j < tags.length) (hk : k < tags.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : (dagSignalContrast directed full (tags.getD i (0, 0))).testBit m = true)
    (h2 : (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m = true)
    (h3 : (dagSignalContrast directed full (tags.getD k (0, 0))).testBit m = true) :
    3 ≤ tagHitCount directed full m tags := by
  induction tags generalizing i j k with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        cases k with
        | zero => exact absurd rfl hik
        | succ k =>
          simp only [List.getD_cons_zero] at h1
          simp only [List.getD_cons_succ] at h2 h3
          have := tagHitCount_ge_two (by simpa using hj) (by simpa using hk) (by omega) h2 h3
          simp only [tagHitCount, h1, ite_true]; omega
    | succ i =>
      cases j with
      | zero =>
        cases k with
        | zero => exact absurd rfl hjk
        | succ k =>
          simp only [List.getD_cons_zero] at h2
          simp only [List.getD_cons_succ] at h1 h3
          have := tagHitCount_ge_two (by simpa using hi) (by simpa using hk) (by omega) h1 h3
          simp only [tagHitCount, h2, ite_true]; omega
      | succ j =>
        cases k with
        | zero =>
          simp only [List.getD_cons_zero] at h3
          simp only [List.getD_cons_succ] at h1 h2
          have := tagHitCount_ge_two (by simpa using hi) (by simpa using hj) (by omega) h1 h2
          simp only [tagHitCount, h3, ite_true]; omega
        | succ k =>
          simp only [List.getD_cons_succ] at h1 h2 h3
          have := ih (by simpa using hi) (by simpa using hj) (by simpa using hk) (by omega) (by omega) (by omega) h1 h2 h3
          simp only [tagHitCount]; omega

theorem tagRestZero {directed : Bool} {full m a b op keep : Nat} {tags : List (Nat × Nat)}
    (ha : a < tags.length) (hb : b < tags.length) (hab : op ≠ 2 → a ≠ b)
    (hrest :
      let acc := tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0, 0, 0)
      let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full (tags.getD a (0, 0))
      let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full (tags.getD b (0, 0))
      (acc.2.2 ||| (acc.2.1 ^^^ (acc.2.1 &&& dx &&& dy)) ||| (acc.1 ^^^ (acc.1 &&& (dx ||| dy)))).testBit m = false) :
    ∀ j < tags.length,
      (j ≠ a ∨ keep.testBit 0 = true) →
      (j ≠ b ∨ (op == 2 || keep.testBit 1) = true) →
      (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m = false := by
  intro j hj hja hjb
  by_contra htrue
  have hjt : (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m = true := by
    cases h : (dagSignalContrast directed full (tags.getD j (0, 0))).testBit m <;> simp_all
  dsimp only at hrest
  obtain ⟨s1, s2, s3⟩ := dagCountSignsSpec directed full m tags
  cases hk0 : keep.testBit 0 <;> cases hk1 : (op == 2 || keep.testBit 1)
  · simp only [hk0, hk1, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      Bool.or_eq_false_iff] at hrest
    obtain ⟨⟨h3f, h2f⟩, h1f⟩ := hrest
    have hne_ja : j ≠ a := by rcases hja with h | h; exact h; rw [hk0] at h; exact Bool.noConfusion h
    have hne_jb : j ≠ b := by rcases hjb with h | h; exact h; rw [hk1] at h; exact Bool.noConfusion h
    have hop2 : op ≠ 2 := by intro heq; simp [heq] at hk1
    cases hat : (dagSignalContrast directed full (tags.getD a (0, 0))).testBit m <;>
      cases hbt : (dagSignalContrast directed full (tags.getD b (0, 0))).testBit m
    · have h1 := s1.mpr (tagHitCount_ge_one hj hjt); rw [h1, hat, hbt] at h1f; exact absurd h1f (by decide)
    · have h2 := s2.mpr (tagHitCount_ge_two hb hj hne_jb.symm hbt hjt); rw [h2, hat, hbt] at h2f; exact absurd h2f (by decide)
    · have h2 := s2.mpr (tagHitCount_ge_two ha hj hne_ja.symm hat hjt); rw [h2, hat, hbt] at h2f; exact absurd h2f (by decide)
    · have h3 := s3.mpr (tagHitCount_ge_three ha hb hj (hab hop2) hne_ja.symm hne_jb.symm hat hbt hjt); simp [h3] at h3f
  · simp only [hk0, hk1, Bool.false_eq_true, ite_false, ite_true, Nat.zero_testBit, Nat.testBit_or,
      Nat.testBit_xor, Nat.testBit_and, Bool.or_eq_false_iff] at hrest
    obtain ⟨⟨_, h2f⟩, h1f⟩ := hrest
    have hne_ja : j ≠ a := by rcases hja with h | h; exact h; rw [hk0] at h; exact Bool.noConfusion h
    cases hat : (dagSignalContrast directed full (tags.getD a (0, 0))).testBit m
    · have h1 := s1.mpr (tagHitCount_ge_one hj hjt); rw [h1, hat] at h1f; exact absurd h1f (by decide)
    · have h2 := s2.mpr (tagHitCount_ge_two ha hj hne_ja.symm hat hjt); rw [h2, hat] at h2f; exact absurd h2f (by decide)
  · simp only [hk0, hk1, Bool.false_eq_true, ite_false, ite_true, Nat.zero_testBit, Nat.testBit_or,
      Nat.testBit_xor, Nat.testBit_and, Bool.or_eq_false_iff] at hrest
    obtain ⟨⟨_, h2f⟩, h1f⟩ := hrest
    have hne_jb : j ≠ b := by rcases hjb with h | h; exact h; rw [hk1] at h; exact Bool.noConfusion h
    cases hbt : (dagSignalContrast directed full (tags.getD b (0, 0))).testBit m
    · have h1 := s1.mpr (tagHitCount_ge_one hj hjt); rw [h1, hbt] at h1f; exact absurd h1f (by decide)
    · have h2 := s2.mpr (tagHitCount_ge_two hb hj hne_jb.symm hbt hjt); rw [h2, hbt] at h2f; exact absurd h2f (by decide)
  · simp only [hk0, hk1, ite_true, Nat.zero_testBit, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      Bool.or_eq_false_iff] at hrest
    have h1 := s1.mpr (tagHitCount_ge_one hj hjt); rw [h1] at hrest; exact absurd hrest.2 (by decide)

theorem tagContrastFalseWord {sample : Nat × Nat} {directed : Bool} {w m : Nat} {tag : Nat × Nat}
    (hm : m < sample.2) (tok : TagOK sample w tag)
    (h : (dagSignalContrast directed (fullMask sample.2) tag).testBit m = false) :
    let code := unpack sample.1 18 m
    let p := code &&& 511
    let n := code >>> 9
    (if directed then !w.testBit p || w.testBit n else w.testBit p == w.testBit n) = true := by
  obtain ⟨_, _, hbits⟩ := tok
  obtain ⟨hp, hn⟩ := hbits m hm
  have fm : (fullMask sample.2).testBit m = true := by simp [fullMask, Nat.testBit_two_pow_sub_one, hm]
  unfold dagSignalContrast at h
  cases directed
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, hp, hn] at h
    cases wp : w.testBit (unpack sample.1 18 m &&& 511) <;>
      cases wn : w.testBit (unpack sample.1 18 m >>> 9) <;> simp_all
  · simp only [ite_true, Nat.testBit_and, Nat.testBit_xor, fm, hp, hn] at h
    cases wp : w.testBit (unpack sample.1 18 m &&& 511) <;>
      cases wn : w.testBit (unpack sample.1 18 m >>> 9) <;> simp_all

theorem tagContrastHighZero {width m : Nat} {directed : Bool} {t : Nat × Nat}
    (h1 : Masked (fullMask width) t.1) (h2 : Masked (fullMask width) t.2) (hge : ¬ m < width) :
    (dagSignalContrast directed (fullMask width) t).testBit m = false := by
  have b1 := maskedBitFalse h1 hge
  have b2 := maskedBitFalse h2 hge
  have fm0 : (fullMask width).testBit m = false := by simp [fullMask, Nat.testBit_two_pow_sub_one, hge]
  unfold dagSignalContrast
  cases directed <;> simp [Nat.testBit_and, Nat.testBit_xor, b1, b2, fm0]

theorem tagHitCountZeroHigh {width m : Nat} {directed : Bool} {tags : List (Nat × Nat)}
    (hall : ∀ t ∈ tags, Masked (fullMask width) t.1 ∧ Masked (fullMask width) t.2) (hge : ¬ m < width) :
    tagHitCount directed (fullMask width) m tags = 0 := by
  induction tags with
  | nil => rfl
  | cons t ts ih =>
    have h0 := tagContrastHighZero (directed := directed) (hall t List.mem_cons_self).1 (hall t List.mem_cons_self).2 hge
    simp [tagHitCount, h0, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]

theorem tagEarlyOpen {mask goal a b op keep : Nat} {state child : Nat × List Nat × List (Nat × Nat × Nat)}
    {sample : Nat × Nat} {tags : List (Nat × Nat)}
    (goalMask : Masked mask goal) (sok : SampleOK mask goal sample)
    (tlen : tags.length = state.2.1.length)
    (tokAll : ∀ j < state.2.1.length, TagOK sample (state.2.1.getD j 0) (tags.getD j (0, 0)))
    (ha : a < state.2.1.length) (hb : b < state.2.1.length) (hab : op ≠ 2 → a ≠ b)
    (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (eval : dagDirectChild mask state a b op keep (state.2.1.getD a 0) (state.2.1.getD b 0)
      (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = some child) :
    let full := fullMask sample.2
    let directed := dagSizeFloor state.2.1.length op keep == (state.1 - 1) + 1
    let acc := tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0, 0, 0)
    let xs := tags.getD a (0, 0)
    let ys := tags.getD b (0, 0)
    let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full xs
    let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full ys
    let rest := acc.2.2 ||| (acc.2.1 ^^^ (acc.2.1 &&& dx &&& dy)) ||| (acc.1 ^^^ (acc.1 &&& (dx ||| dy)))
    let outSig := (dagGateWord full op xs.1 ys.1, dagGateWord full op xs.2 ys.2)
    Nat.beq ((rest ||| dagSignalContrast directed full outSig) ^^^ full) 0 = true := by
  intro full directed acc xs ys dx dy rest outSig
  by_contra hne
  have hnz : ((rest ||| dagSignalContrast directed full outSig) ^^^ full) ≠ 0 := by
    intro hz; exact hne (Nat.beq_eq.mpr hz)
  have hex : ∃ m, ((rest ||| dagSignalContrast directed full outSig) ^^^ full).testBit m = true := by
    by_contra hall
    apply hnz
    apply Nat.eq_of_testBit_eq
    intro m
    simp only [Nat.zero_testBit]
    cases h : ((rest ||| dagSignalContrast directed full outSig) ^^^ full).testBit m
    · rfl
    · exact absurd ⟨m, h⟩ hall
  obtain ⟨m, hm_bit⟩ := hex
  have tmaskAll : ∀ t ∈ tags, Masked (fullMask sample.2) t.1 ∧ Masked (fullMask sample.2) t.2 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hjl : j < state.2.1.length := tlen ▸ hj
    have htok := tokAll j hjl
    have hget : tags.getD j (0, 0) = tags[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hget] at htok
    exact ⟨htok.1, htok.2.1⟩
  have hlt : m < sample.2 := by
    by_contra hge
    have fm0 : full.testBit m = false := by simp [full, fullMask, Nat.testBit_two_pow_sub_one, hge]
    have hc0 := tagHitCountZeroHigh (directed := directed) tmaskAll hge
    obtain ⟨s1, s2, s3⟩ := dagCountSignsSpec directed full m tags
    have a1 : acc.1.testBit m = false := by cases h : acc.1.testBit m; rfl; have hle := s1.mp h; rw [hc0] at hle; omega
    have a2 : acc.2.1.testBit m = false := by cases h : acc.2.1.testBit m; rfl; have hle := s2.mp h; rw [hc0] at hle; omega
    have a3 : acc.2.2.testBit m = false := by cases h : acc.2.2.testBit m; rfl; have hle := s3.mp h; rw [hc0] at hle; omega
    have hrest0 : rest.testBit m = false := by simp [rest, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, a1, a2, a3]
    have htokOut := tagOK_gate (op := op) goalMask sok (tokAll a ha) (tokAll b hb)
    have hout0 : (dagSignalContrast directed full outSig).testBit m = false :=
      tagContrastHighZero htokOut.1 htokOut.2.1 hge
    simp [Nat.testBit_xor, Nat.testBit_or, hrest0, hout0, fm0] at hm_bit
  have fm1 : full.testBit m = true := by simp [full, fullMask, Nat.testBit_two_pow_sub_one, hlt]
  simp only [Nat.testBit_xor, Nat.testBit_or, fm1, Bool.xor_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hm_bit
  obtain ⟨hrest0, hout0⟩ := hm_bit
  have hall_kept := tagRestZero (directed := directed) (full := full) (m := m) (tlen.symm ▸ ha) (tlen.symm ▸ hb) hab hrest0
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := dagGateWord mask op x y
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord out bank, (out, x, y) :: history)) = some child at eval
  by_cases hbad : bad = true
  · simp [hbad] at eval
  by_cases hstale : stale = true
  · simp [hbad, hstale] at eval
  have eq : (fuel - 1, insertWord out bank, (out, x, y) :: history) = child := by simpa [hbad, hstale] using eval
  subst child
  obtain ⟨nd', k, t, cap, live⟩ := viable
  change k ≤ fuel - 1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k + 1 at size
  rw [List.toFinset_card_of_nodup nd', dagInsertLength] at size
  have same : (out :: bank).toFinset = (insertWord out bank).toFinset := by
    ext w; simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have available : directed = true → t = 0 := by
    intro hdir
    have exactBudget := beq_iff_eq.mp hdir
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    dsimp only [dagSizeFloor] at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have openBank := dagPairsOpen (pairs := [unpack sample.1 18 m]) (directed := directed) goalMask
    (show LiveWord mask goal k t (out :: bank).toFinset by rwa [same]) available
  have closed : dagPairReject mask goal directed (out :: bank) [unpack sample.1 18 m] = true := by
    obtain ⟨hp, mn, hn⟩ := sok m hlt
    have hout_ok := tagContrastFalseWord hlt (tagOK_gate (op := op) goalMask sok (tokAll a ha) (tokAll b hb)) hout0
    have hbank_ok : bank.all (fun w =>
        if directed then !w.testBit (unpack sample.1 18 m &&& 511) || w.testBit (unpack sample.1 18 m >>> 9)
        else w.testBit (unpack sample.1 18 m &&& 511) == w.testBit (unpack sample.1 18 m >>> 9)) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      have hmem : w ∈ ws := keepSubset _ _ _ _ (keepSubset _ _ _ _ hw)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have hget : ws.getD j 0 = ws[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      have hja : j ≠ a ∨ keep.testBit 0 = true := by
        cases hk0 : keep.testBit 0
        · left; intro heq; subst heq
          have hne_x : ws[j] ≠ x := by
            have := keepSubset _ _ _ _ hw
            have hno := (nd.mem_erase_iff (a := ws[j]) (b := x)).mp (by simpa [keepWord, hk0] using this)
            exact hno.1
          exact hne_x hget.symm
        · exact Or.inr rfl
      have hjb : j ≠ b ∨ (op == 2 || keep.testBit 1) = true := by
        cases hk1 : (op == 2 || keep.testBit 1)
        · left; intro heq; subst heq
          have hne_y : ws[j] ≠ y := by
            have hnd1 : (keepWord (keep.testBit 0) x ws).Nodup := keepNodup nd _ _
            have hno := (hnd1.mem_erase_iff (a := ws[j]) (b := y)).mp (by simpa [bank, dagKept, keepWord, hk1] using hw)
            exact hno.1
          exact hne_y hget.symm
        · exact Or.inr rfl
      have hcf := hall_kept j (tlen.symm ▸ hj) hja hjb
      have htok := tokAll j hj
      rw [hget] at htok
      exact tagContrastFalseWord hlt htok hcf
    dsimp only at hout_ok
    simp only [dagPairReject, List.any_cons, List.any_nil, Bool.or_false, List.all_cons, hp, mn, hn,
      Bool.not_false, Bool.and_true, Bool.true_and, hbank_ok]
    exact hout_ok
  exact Bool.noConfusion (closed.symm.trans openBank)

def dagCheckChildrenFast (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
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
                          let counts := if directed then tight else normal
                          let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full xs
                          let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full ys
                          let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
                            (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
                          if !Nat.beq ((rest ||| dagSignalContrast directed full (up, down)) ^^^ full) 0 then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))

theorem dagChildAtFast {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)}
    {tags : List (Nat × Nat)} {a b op keep : Nat}
    (goalMask : Masked mask goal) (sok : SampleOK mask goal sample)
    (tlen : tags.length = state.2.1.length)
    (tokAll : ∀ j < state.2.1.length, TagOK sample (state.2.1.getD j 0) (tags.getD j (0, 0)))
    (checked : dagCheckChildrenFast mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildrenFast, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
  rcases legal with ⟨rfl, rfl, hk⟩ | ⟨ab, hb, hop, hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := tagEarlyOpen goalMask sok tlen tokAll ha ha (fun h => absurd rfl h) viable nd direct
    dsimp only at early atKeep
    rw [narrow] at atKeep
    simp only [Bool.false_eq_true, ite_false] at atKeep
    cases hdir : (dagSizeFloor state.2.1.length 2 keep == state.1 - 1 + 1) <;>
      simp only [hdir, Bool.false_eq_true, ite_false, ite_true] at early atKeep <;>
      rw [early] at atKeep <;>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, fields, eval] at atKeep <;>
      rcases child with ⟨fuel, ws, history⟩ <;>
      simpa only [dagForceWordsEq, openChild, Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := tagEarlyOpen goalMask sok tlen tokAll ha hb (fun _ => by omega) viable nd direct
    dsimp only at early atKeep
    rw [narrow] at atKeep
    simp only [Bool.false_eq_true, ite_false] at atKeep
    cases hdir : (dagSizeFloor state.2.1.length op keep == state.1 - 1 + 1) <;>
      simp only [hdir, Bool.false_eq_true, ite_false, ite_true] at early atKeep <;>
      rw [early] at atKeep <;>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, fields, eval] at atKeep <;>
      rcases child with ⟨fuel, ws, history⟩ <;>
      simpa only [dagForceWordsEq, openChild, Bool.or_false] using atKeep

def dagCheckNodeFast (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tagged : Nat → List (Nat × (Nat × Nat))) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      let ts := tagged i
      dagStateOK mask forced && (ts.map Prod.fst == forced) &&
      dagCheckChildrenFast mask goal chart cut
        (dagRef count states moves links (i + 1)) (fuel, forced, history) sample (ts.map Prod.snd))

theorem dagAllNodesFast {mask goal : Nat} {width count : Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tagged : Nat → List (Nat × (Nat × Nat))}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal)
    (sok : SampleOK mask goal sample)
    (taggedOK : ∀ i, ∀ e ∈ tagged i, TagOK sample e.1 e.2)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (all : treeBlock 0 count (dagCheckNodeFast mask goal chart cut count states moves links sample tagged) = true) :
    ∀ cap i state, i < count → states i = some state → state.1 = cap →
      ∀ k t, k ≤ cap → ¬ LiveWord mask goal k t state.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i state bound restore sFuel k t fits live
    have checked := treeBlock_at all (Nat.zero_le i) (by simpa using bound)
    change (match states i with
      | none => false
      | some (fuel, ws, history) => dagForceWords ws (fun forced =>
          let ts := tagged i
          dagStateOK mask forced && (ts.map Prod.fst == forced) &&
          dagCheckChildrenFast mask goal chart cut (dagRef count states moves links (i + 1))
            (fuel, forced, history) sample (ts.map Prod.snd))) = true at checked
    rcases state with ⟨fuel, ws, history⟩
    simp only [restore, dagForceWordsEq, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨stateOk, hmap⟩, ok⟩ := checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec stateOk
    have viable : WordViable mask goal (fuel, ws, history) := ⟨nd, k, t, sFuel.symm ▸ fits, live⟩
    have tlen : ((tagged i).map Prod.snd).length = ws.length := by
      rw [← hmap]; simp
    have tokAll : ∀ j < ws.length, TagOK sample (ws.getD j 0) (((tagged i).map Prod.snd).getD j (0, 0)) := by
      intro j hj
      have hj' : j < (tagged i).length := by rw [← hmap] at hj; simpa using hj
      have hget1 : ws.getD j 0 = (tagged i)[j].1 := by
        rw [← hmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
        rfl
      have hget2 : ((tagged i).map Prod.snd).getD j (0, 0) = (tagged i)[j].2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
        rfl
      rw [hget1, hget2]
      exact taggedOK i _ (List.getElem_mem hj')
    have scanned := ok
    simp only [dagCheckChildrenFast, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := dagChildAtFast goalMask sok tlen tokAll ok ha legal eval cv nd
      (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', t', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDagFast {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tagRoot : List (Nat × (Nat × Nat))}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (sok : SampleOK mask goal sample)
    (tagRootOK : ∀ e ∈ tagRoot, TagOK sample e.1 e.2)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeFast mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample
      (dagTraceTagged mask sample.2 tagRoot fuel forest)) = true) :
    Lower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, live, sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd, k, t, ?_, ?_⟩
    · change k ≤ fuel; omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) :
      dagKnownCloses goal bounds s = false := by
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
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := dagAllNodesFast maskBounds goalMask sok (dagTraceTaggedOK goalMask sok tagRootOK)
    chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw; exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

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

def symStep12 : (List (Nat × Nat) × List (Nat × Nat)) :=
  ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)],
   [(0x30303030303030303030303030303030, 2)])

def symStep45 : (List (Nat × Nat) × List (Nat × Nat)) :=
  ([(0xffff00000000ffffffff00000000ffff, 0), (0x00000000ffff000000000000ffff0000, 16)],
   [(0x0000ffff000000000000ffff00000000, 16)])

def symMove128 : List (List (Nat × Nat) × List (Nat × Nat)) := [symStep12, symStep45]

def symMap128 (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)

def k0Mask : Word := 0x3333333300000000
def k0Goal : Word := 0x3200200000000000
def k0Stock : List Word := [0x2222222200000000, 0x3030303000000000, 0x3300330000000000, 0x3333000000000000]
def k0Witnesses := unpackWitnesses k0Stock [23084, 285225, 547365, 815657]
def k0Cuts : List Bound := []
def k0Chart : Option RowChart := some ⟨[45, 57, 60, 61, 45, 57, 60, 61, 45, 57, 60, 61, 41, 44, 56, 49, 52, 53, 37, 48, 32, 40, 33, 36], rfl⟩
def k0Sample : DagSample := (0x1a8f4683c160f062391c0f07039148e44a2d148b4582d, 10)
def k0Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def k0Data : Forest := fun i => decodeNode 1 5 0x1e i
def k0Tags := dagTraceTags k0Mask 10 (dagTagBases k0Stock 0xfe3ffe9e5f 0xdc0bbe164e 10) 4 k0Data
def k0States := dagTrace k0Mask k0Stock 4 k0Data
def k0MoveCert : List (DagMoveRecord 128) := []
def k0Moves := dagMoves k0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0Autos : DagMovesOK k0Mask k0Goal 128 k0Moves := dagMovesOfCheck (by decide +kernel)
def k0Check := dagCheckNode k0Mask k0Goal k0Chart (dagKnownCloses k0Goal k0Cuts) 1 k0States k0Moves k0Links k0Sample k0Tags
def k0RootAt (token : Nat) : Bool :=
  let s := rootState k0Stock 4 token
  !dagAllowedRoot k0Witnesses s.2.1 || dagLocal k0Mask k0Goal k0Chart (dagKnownCloses k0Goal k0Cuts) s ||
  dagRef 1 k0States k0Moves k0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0RootAll : treeBlock 0 16 k0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0Blk_0 : treeBlock 0 1 k0Check = true := by decide +kernel
theorem k0Roots : dagCheckRoots k0Mask k0Goal k0Chart (dagKnownCloses k0Goal k0Cuts) k0Witnesses (dagRef 1 k0States k0Moves k0Links 0) k0Stock 4 = true := k0RootAll
theorem k0Known : Known k0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0Lower : Lower k0Mask k0Stock k0Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k0Autos _ _ _ k0Known _ k0Roots k0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k0Fact : Bound := (k0Mask, k0Stock, 5, k0Goal)

def k1Mask : Word := 0x2020202020202020202020202020202
def k1Goal : Word := 0x2020202020200000200000000000000
def k1Stock : List Word := [0x2000200020002000200020002000200, 0x2020000020200000202000002020000, 0x2020202000000000202020200000000, 0x2020202020202020000000000000000]
def k1Witnesses := unpackWitnesses k1Stock [29233, 291369, 553497, 827921]
def k1Cuts : List Bound := []
def k1Chart : Option RowChart := some ⟨[57, 81, 89, 97, 105, 113, 121, 57, 81, 89, 97, 105, 25, 41, 49, 65, 73, 17, 33, 9, 1, 25, 41, 49], rfl⟩
def k1Sample : DagSample := (0x5269109849269249643259209848251089443239148e46239, 11)
def k1Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def k1Data : Forest := fun i => decodeNode 1 5 0x1e i
def k1Tags := dagTraceTags k1Mask 11 (dagTagBases k1Stock 0xff1c9c6fdc7 0x36180c26dc6 11) 4 k1Data
def k1States := dagTrace k1Mask k1Stock 4 k1Data
def k1MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k1Moves := dagMoves k1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1Autos : DagMovesOK k1Mask k1Goal 128 k1Moves := dagMovesOfCheck (by decide +kernel)
def k1Check := dagCheckNode k1Mask k1Goal k1Chart (dagKnownCloses k1Goal k1Cuts) 1 k1States k1Moves k1Links k1Sample k1Tags
def k1RootAt (token : Nat) : Bool :=
  let s := rootState k1Stock 4 token
  !dagAllowedRoot k1Witnesses s.2.1 || dagLocal k1Mask k1Goal k1Chart (dagKnownCloses k1Goal k1Cuts) s ||
  dagRef 1 k1States k1Moves k1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1RootAll : treeBlock 0 16 k1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1Blk_0 : treeBlock 0 1 k1Check = true := by decide +kernel
theorem k1Roots : dagCheckRoots k1Mask k1Goal k1Chart (dagKnownCloses k1Goal k1Cuts) k1Witnesses (dagRef 1 k1States k1Moves k1Links 0) k1Stock 4 = true := k1RootAll
theorem k1Known : Known k1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1Lower : Lower k1Mask k1Stock k1Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k1Autos _ _ _ k1Known _ k1Roots k1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k1Fact : Bound := (k1Mask, k1Stock, 5, k1Goal)

def k2Mask : Word := 0x2222222222222222
def k2Goal : Word := 0x2200200020000000
def k2Stock : List Word := [0x2020202020202020, 0x2200220022002200, 0x2222000022220000, 0x2222222200000000]
def k2Witnesses := unpackWitnesses k2Stock [14873, 277013, 539149, 809485]
def k2Cuts : List Bound := []
def k2Chart : Option RowChart := some ⟨[29, 45, 57, 61, 29, 45, 57, 61, 29, 45, 57, 61, 13, 25, 41, 37, 21, 49, 53, 33, 1, 17, 5, 9], rfl⟩
def k2Sample : DagSample := (0x1a8f462390c8e45239128b4522d068b41a1d0a874321d, 10)
def k2Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def k2Data : Forest := fun i => decodeNode 1 5 0x1e i
def k2Tags := dagTraceTags k2Mask 10 (dagTagBases k2Stock 0xfe3c7ffe3f 0xdc3833762e 10) 4 k2Data
def k2States := dagTrace k2Mask k2Stock 4 k2Data
def k2MoveCert : List (DagMoveRecord 128) := []
def k2Moves := dagMoves k2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2Autos : DagMovesOK k2Mask k2Goal 128 k2Moves := dagMovesOfCheck (by decide +kernel)
def k2Check := dagCheckNode k2Mask k2Goal k2Chart (dagKnownCloses k2Goal k2Cuts) 1 k2States k2Moves k2Links k2Sample k2Tags
def k2RootAt (token : Nat) : Bool :=
  let s := rootState k2Stock 4 token
  !dagAllowedRoot k2Witnesses s.2.1 || dagLocal k2Mask k2Goal k2Chart (dagKnownCloses k2Goal k2Cuts) s ||
  dagRef 1 k2States k2Moves k2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2RootAll : treeBlock 0 16 k2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2Blk_0 : treeBlock 0 1 k2Check = true := by decide +kernel
theorem k2Roots : dagCheckRoots k2Mask k2Goal k2Chart (dagKnownCloses k2Goal k2Cuts) k2Witnesses (dagRef 1 k2States k2Moves k2Links 0) k2Stock 4 = true := k2RootAll
theorem k2Known : Known k2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2Lower : Lower k2Mask k2Stock k2Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k2Autos _ _ _ k2Known _ k2Roots k2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k2Fact : Bound := (k2Mask, k2Stock, 5, k2Goal)

def k3Mask : Word := 0xf0f00000f0f0000
def k3Goal : Word := 0xe00000008000000
def k3Stock : List Word := [0xa0a00000a0a0000, 0xc0c00000c0c0000, 0xf0000000f000000, 0xf0f000000000000]
def k3Witnesses := unpackWitnesses k3Stock [13850, 275993, 538131, 815641]
def k3Cuts : List Bound := []
def k3Chart : Option RowChart := some ⟨[27, 57, 58, 59, 27, 57, 58, 59, 27, 57, 58, 59, 25, 26, 56, 49, 50, 51, 19, 48, 16, 24, 17, 18], rfl⟩
def k3Sample : DagSample := (0x198ec643a0d0e862391c0e870390c8e4261b0c86c341b, 10)
def k3Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def k3Data : Forest := fun i => decodeNode 1 5 0x1e i
def k3Tags := dagTraceTags k3Mask 10 (dagTagBases k3Stock 0xfe3ffe9e5f 0xdc0bbe164e 10) 4 k3Data
def k3States := dagTrace k3Mask k3Stock 4 k3Data
def k3MoveCert : List (DagMoveRecord 128) := []
def k3Moves := dagMoves k3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3Autos : DagMovesOK k3Mask k3Goal 128 k3Moves := dagMovesOfCheck (by decide +kernel)
def k3Check := dagCheckNode k3Mask k3Goal k3Chart (dagKnownCloses k3Goal k3Cuts) 1 k3States k3Moves k3Links k3Sample k3Tags
def k3RootAt (token : Nat) : Bool :=
  let s := rootState k3Stock 4 token
  !dagAllowedRoot k3Witnesses s.2.1 || dagLocal k3Mask k3Goal k3Chart (dagKnownCloses k3Goal k3Cuts) s ||
  dagRef 1 k3States k3Moves k3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3RootAll : treeBlock 0 16 k3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3Blk_0 : treeBlock 0 1 k3Check = true := by decide +kernel
theorem k3Roots : dagCheckRoots k3Mask k3Goal k3Chart (dagKnownCloses k3Goal k3Cuts) k3Witnesses (dagRef 1 k3States k3Moves k3Links 0) k3Stock 4 = true := k3RootAll
theorem k3Known : Known k3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3Lower : Lower k3Mask k3Stock k3Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k3Autos _ _ _ k3Known _ k3Roots k3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k3Fact : Bound := (k3Mask, k3Stock, 5, k3Goal)

def k4Mask : Word := 0x10101010101010101010101010101010
def k4Goal : Word := 0x10101010101000001000000010000000
def k4Stock : List Word := [0x10001000100010001000100010001000, 0x10100000101000001010000010100000, 0x10101010000000001010101000000000, 0x10101010101010100000000000000000]
def k4Witnesses := unpackWitnesses k4Stock [14356, 276492, 575556, 829460]
def k4Cuts : List Bound := []
def k4Chart : Option RowChart := some ⟨[28, 60, 84, 100, 108, 92, 116, 124, 28, 60, 84, 100, 20, 44, 52, 68, 76, 12, 36, 4, 20, 44, 52, 68], rfl⟩
def k4Sample : DagSample := (0x1a1d0985c161b0885412190986c160f0683c0a150886406070281c, 12)
def k4Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k4Data : Forest := fun i => decodeNode 1 2 0x0 i
def k4Tags := dagTraceTags k4Mask 12 (dagTagBases k4Stock 0xfccaf4d3b673 0x544ab0819662 12) 3 k4Data
def k4States := dagTrace k4Mask k4Stock 3 k4Data
def k4MoveCert : List (DagMoveRecord 128) := []
def k4Moves := dagMoves k4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4Autos : DagMovesOK k4Mask k4Goal 128 k4Moves := dagMovesOfCheck (by decide +kernel)
def k4Check := dagCheckNode k4Mask k4Goal k4Chart (dagKnownCloses k4Goal k4Cuts) 0 k4States k4Moves k4Links k4Sample k4Tags
def k4RootAt (token : Nat) : Bool :=
  let s := rootState k4Stock 3 token
  !dagAllowedRoot k4Witnesses s.2.1 || dagLocal k4Mask k4Goal k4Chart (dagKnownCloses k4Goal k4Cuts) s ||
  dagRef 0 k4States k4Moves k4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4RootAll : treeBlock 0 16 k4RootAt = true := by decide +kernel
theorem k4Blk_0 : treeBlock 0 0 k4Check = true := rfl
theorem k4Roots : dagCheckRoots k4Mask k4Goal k4Chart (dagKnownCloses k4Goal k4Cuts) k4Witnesses (dagRef 0 k4States k4Moves k4Links 0) k4Stock 3 = true := k4RootAll
theorem k4Known : Known k4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4Lower : Lower k4Mask k4Stock k4Goal 4 := by
  apply lowerDag (width := 128) _ _ _ _ k4Autos _ _ _ k4Known _ k4Roots k4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k4Fact : Bound := (k4Mask, k4Stock, 4, k4Goal)

def k5Mask : Word := 0x22222222222222222222222222222222
def k5Goal : Word := 0x22222222222200002200200020000000
def k5Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def k5Witnesses := unpackWitnesses k5Stock [14873, 277013, 539149, 809485, 1090065]
def k5Cuts : List Bound := []
def k5Chart : Option RowChart := some ⟨[29, 45, 57, 81, 85, 89, 97, 101, 105, 93, 61, 109, 25, 41, 13, 37, 21, 49, 53, 65, 69, 73, 77, 17], rfl⟩
def k5Sample : DagSample := (0x109848a65229546a3d0c96482612094462390a9543239148e44a2d148b42251068b41a1d0a874321d, 18)
def k5Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k5Data : Forest := fun i => decodeNode 1 6 0x3e i
def k5Tags := dagTraceTags k5Mask 18 (dagTagBases k5Stock 0x3ba10d57a0ef97197bdc26f 0x19800913806713086b5c24e 18) 5 k5Data
def k5States := dagTrace k5Mask k5Stock 5 k5Data
def k5MoveCert : List (DagMoveRecord 128) := []
def k5Moves := dagMoves k5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5Autos : DagMovesOK k5Mask k5Goal 128 k5Moves := dagMovesOfCheck (by decide +kernel)
def k5Check := dagCheckNode k5Mask k5Goal k5Chart (dagKnownCloses k5Goal k5Cuts) 1 k5States k5Moves k5Links k5Sample k5Tags
def k5RootAt (token : Nat) : Bool :=
  let s := rootState k5Stock 5 token
  !dagAllowedRoot k5Witnesses s.2.1 || dagLocal k5Mask k5Goal k5Chart (dagKnownCloses k5Goal k5Cuts) s ||
  dagRef 1 k5States k5Moves k5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5RootAll : treeBlock 0 32 k5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5Blk_0 : treeBlock 0 1 k5Check = true := by decide +kernel
theorem k5Roots : dagCheckRoots k5Mask k5Goal k5Chart (dagKnownCloses k5Goal k5Cuts) k5Witnesses (dagRef 1 k5States k5Moves k5Links 0) k5Stock 5 = true := k5RootAll
theorem k5Known : Known k5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5Lower : Lower k5Mask k5Stock k5Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k5Autos _ _ _ k5Known _ k5Roots k5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k5Fact : Bound := (k5Mask, k5Stock, 6, k5Goal)

def k6Mask : Word := 0x33333333000000003333333300000000
def k6Goal : Word := 0x33333333000000003200200000000000
def k6Stock : List Word := [0x22222222000000002222222200000000, 0x30303030000000003030303000000000, 0x33003300000000003300330000000000, 0x33330000000000003333000000000000, 0x33333333000000000000000000000000]
def k6Witnesses := unpackWitnesses k6Stock [23084, 285225, 547365, 815657, 1097760]
def k6Cuts : List Bound := []
def k6Chart : Option RowChart := some ⟨[45, 57, 60, 61, 96, 97, 100, 101, 104, 105, 108, 112, 41, 44, 56, 49, 52, 53, 37, 48, 32, 40, 33, 36], rfl⟩
def k6Sample : DagSample := (0x181805060129946a3d12190683c10984583c188e4703c1c0e44060148e44a2d148b4582d, 16)
def k6Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k6Data : Forest := fun i => decodeNode 1 6 0x3e i
def k6Tags := dagTraceTags k6Mask 16 (dagTagBases k6Stock 0xea1015e815ef3d4732af 0x94e0416b3d05328e 16) 5 k6Data
def k6States := dagTrace k6Mask k6Stock 5 k6Data
def k6MoveCert : List (DagMoveRecord 128) := []
def k6Moves := dagMoves k6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6Autos : DagMovesOK k6Mask k6Goal 128 k6Moves := dagMovesOfCheck (by decide +kernel)
def k6Check := dagCheckNode k6Mask k6Goal k6Chart (dagKnownCloses k6Goal k6Cuts) 1 k6States k6Moves k6Links k6Sample k6Tags
def k6RootAt (token : Nat) : Bool :=
  let s := rootState k6Stock 5 token
  !dagAllowedRoot k6Witnesses s.2.1 || dagLocal k6Mask k6Goal k6Chart (dagKnownCloses k6Goal k6Cuts) s ||
  dagRef 1 k6States k6Moves k6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6RootAll : treeBlock 0 32 k6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6Blk_0 : treeBlock 0 1 k6Check = true := by decide +kernel
theorem k6Roots : dagCheckRoots k6Mask k6Goal k6Chart (dagKnownCloses k6Goal k6Cuts) k6Witnesses (dagRef 1 k6States k6Moves k6Links 0) k6Stock 5 = true := k6RootAll
theorem k6Known : Known k6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6Lower : Lower k6Mask k6Stock k6Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k6Autos _ _ _ k6Known _ k6Roots k6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k6Fact : Bound := (k6Mask, k6Stock, 6, k6Goal)

def k7Mask : Word := 0xf0f00000f0f00000f0f00000f0f0000
def k7Goal : Word := 0xf0f00000f0f00000e00000008000000
def k7Stock : List Word := [0xa0a00000a0a00000a0a00000a0a0000, 0xc0c00000c0c00000c0c00000c0c0000, 0xf0000000f0000000f0000000f000000, 0xf0f0000000000000f0f000000000000, 0xf0f00000f0f00000000000000000000]
def k7Witnesses := unpackWitnesses k7Stock [13850, 275993, 538131, 815641, 1089552]
def k7Cuts : List Bound := []
def k7Chart : Option RowChart := some ⟨[27, 57, 58, 59, 80, 81, 82, 83, 88, 89, 90, 112, 25, 26, 56, 49, 50, 51, 19, 48, 16, 24, 17, 18], rfl⟩
def k7Sample : DagSample := (0x1814030500994c663b09148643a08944343a188e4703a1c0e420500c8e4261b0c86c341b, 16)
def k7Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k7Data : Forest := fun i => decodeNode 1 6 0x3e i
def k7Tags := dagTraceTags k7Mask 16 (dagTagBases k7Stock 0xea1015e815ef3d4732af 0x94e0416b3d05328e 16) 5 k7Data
def k7States := dagTrace k7Mask k7Stock 5 k7Data
def k7MoveCert : List (DagMoveRecord 128) := []
def k7Moves := dagMoves k7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7Autos : DagMovesOK k7Mask k7Goal 128 k7Moves := dagMovesOfCheck (by decide +kernel)
def k7Check := dagCheckNode k7Mask k7Goal k7Chart (dagKnownCloses k7Goal k7Cuts) 1 k7States k7Moves k7Links k7Sample k7Tags
def k7RootAt (token : Nat) : Bool :=
  let s := rootState k7Stock 5 token
  !dagAllowedRoot k7Witnesses s.2.1 || dagLocal k7Mask k7Goal k7Chart (dagKnownCloses k7Goal k7Cuts) s ||
  dagRef 1 k7States k7Moves k7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7RootAll : treeBlock 0 32 k7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7Blk_0 : treeBlock 0 1 k7Check = true := by decide +kernel
theorem k7Roots : dagCheckRoots k7Mask k7Goal k7Chart (dagKnownCloses k7Goal k7Cuts) k7Witnesses (dagRef 1 k7States k7Moves k7Links 0) k7Stock 5 = true := k7RootAll
theorem k7Known : Known k7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7Lower : Lower k7Mask k7Stock k7Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k7Autos _ _ _ k7Known _ k7Roots k7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k7Fact : Bound := (k7Mask, k7Stock, 6, k7Goal)

def k8Mask : Word := 0xffff0000ffff0000
def k8Goal : Word := 0xfe000000f8000000
def k8Stock : List Word := [0xaaaa0000aaaa0000, 0xcccc0000cccc0000, 0xf0f00000f0f00000, 0xff000000ff000000, 0xffff000000000000]
def k8Witnesses := unpackWitnesses k8Stock [13850, 275993, 538648, 800275, 1077785]
def k8Cuts : List Bound := []
def k8Chart : Option RowChart := some ⟨[27, 57, 58, 30, 28, 29, 60, 59, 31, 61, 62, 63, 25, 26, 56, 22, 23, 24, 19, 20, 49, 50, 51, 52], rfl⟩
def k8Sample : DagSample := (0xb078703c0a874341e0d0e8281c0c874703a1c0e432390986c301c0c86c341b, 14)
def k8Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k8Data : Forest := fun i => decodeNode 1 6 0x3e i
def k8Tags := dagTraceTags k8Mask 14 (dagTagBases k8Stock 0x1270ffffd84992c8bb 0x10605bde900982489a 14) 5 k8Data
def k8States := dagTrace k8Mask k8Stock 5 k8Data
def k8MoveCert : List (DagMoveRecord 128) := []
def k8Moves := dagMoves k8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8Autos : DagMovesOK k8Mask k8Goal 128 k8Moves := dagMovesOfCheck (by decide +kernel)
def k8Check := dagCheckNode k8Mask k8Goal k8Chart (dagKnownCloses k8Goal k8Cuts) 1 k8States k8Moves k8Links k8Sample k8Tags
def k8RootAt (token : Nat) : Bool :=
  let s := rootState k8Stock 5 token
  !dagAllowedRoot k8Witnesses s.2.1 || dagLocal k8Mask k8Goal k8Chart (dagKnownCloses k8Goal k8Cuts) s ||
  dagRef 1 k8States k8Moves k8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8RootAll : treeBlock 0 32 k8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8Blk_0 : treeBlock 0 1 k8Check = true := by decide +kernel
theorem k8Roots : dagCheckRoots k8Mask k8Goal k8Chart (dagKnownCloses k8Goal k8Cuts) k8Witnesses (dagRef 1 k8States k8Moves k8Links 0) k8Stock 5 = true := k8RootAll
theorem k8Known : Known k8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8Lower : Lower k8Mask k8Stock k8Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k8Autos _ _ _ k8Known _ k8Roots k8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k8Fact : Bound := (k8Mask, k8Stock, 6, k8Goal)

def k9Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def k9Goal : Word := 0xa0a0a0a0a0a00000a00080008000000
def k9Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def k9Witnesses := unpackWitnesses k9Stock [13849, 275987, 538123, 808459, 1090065]
def k9Cuts : List Bound := []
def k9Chart : Option RowChart := some ⟨[27, 43, 57, 81, 83, 89, 97, 99, 105, 91, 59, 107, 25, 41, 11, 35, 19, 49, 51, 65, 67, 73, 75, 17], rfl⟩
def k9Sample : DagSample := (0x1098486632194c663b0c96482612094462390994c3239148e4462b148ac2251058ac161b0986c321b, 18)
def k9Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k9Data : Forest := fun i => decodeNode 1 6 0x3e i
def k9Tags := dagTraceTags k9Mask 18 (dagTagBases k9Stock 0x3ba10d57a0ef97197bdc26f 0x19800913806713086b5c24e 18) 5 k9Data
def k9States := dagTrace k9Mask k9Stock 5 k9Data
def k9MoveCert : List (DagMoveRecord 128) := []
def k9Moves := dagMoves k9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9Autos : DagMovesOK k9Mask k9Goal 128 k9Moves := dagMovesOfCheck (by decide +kernel)
def k9Check := dagCheckNode k9Mask k9Goal k9Chart (dagKnownCloses k9Goal k9Cuts) 1 k9States k9Moves k9Links k9Sample k9Tags
def k9RootAt (token : Nat) : Bool :=
  let s := rootState k9Stock 5 token
  !dagAllowedRoot k9Witnesses s.2.1 || dagLocal k9Mask k9Goal k9Chart (dagKnownCloses k9Goal k9Cuts) s ||
  dagRef 1 k9States k9Moves k9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9RootAll : treeBlock 0 32 k9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9Blk_0 : treeBlock 0 1 k9Check = true := by decide +kernel
theorem k9Roots : dagCheckRoots k9Mask k9Goal k9Chart (dagKnownCloses k9Goal k9Cuts) k9Witnesses (dagRef 1 k9States k9Moves k9Links 0) k9Stock 5 = true := k9RootAll
theorem k9Known : Known k9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9Lower : Lower k9Mask k9Stock k9Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k9Autos _ _ _ k9Known _ k9Roots k9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k9Fact : Bound := (k9Mask, k9Stock, 6, k9Goal)

def k10Mask : Word := 0x3030303030303030303030303030303
def k10Goal : Word := 0x3030303030300000200000000000000
def k10Stock : List Word := [0x2020202020202020202020202020202, 0x3000300030003000300030003000300, 0x3030000030300000303000003030000, 0x3030303000000000303030300000000, 0x3030303030303030000000000000000]
def k10Witnesses := unpackWitnesses k10Stock [29240, 291377, 553513, 815641, 1089552]
def k10Cuts : List Bound := []
def k10Chart : Option RowChart := some ⟨[57, 80, 81, 88, 89, 96, 97, 104, 105, 112, 113, 120, 25, 41, 49, 56, 64, 65, 72, 73, 48, 24, 16, 32], rfl⟩
def k10Sample : DagSample := (0x52600c96490682416030582098482510894480602014020500c8e45239188e47039, 15)
def k10Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def k10Data : Forest := fun i => decodeNode 1 6 0x67e i
def k10Tags := dagTraceTags k10Mask 15 (dagTagBases k10Stock 0x7ff0a49eb6fde07a38f 0x1b60800e926fe06e38e 15) 5 k10Data
def k10States := dagTrace k10Mask k10Stock 5 k10Data
def k10MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k10Moves := dagMoves k10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10Autos : DagMovesOK k10Mask k10Goal 128 k10Moves := dagMovesOfCheck (by decide +kernel)
def k10Check := dagCheckNode k10Mask k10Goal k10Chart (dagKnownCloses k10Goal k10Cuts) 2 k10States k10Moves k10Links k10Sample k10Tags
def k10RootAt (token : Nat) : Bool :=
  let s := rootState k10Stock 5 token
  !dagAllowedRoot k10Witnesses s.2.1 || dagLocal k10Mask k10Goal k10Chart (dagKnownCloses k10Goal k10Cuts) s ||
  dagRef 2 k10States k10Moves k10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10RootAll : treeBlock 0 32 k10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10Blk_0 : treeBlock 0 2 k10Check = true := by decide +kernel
theorem k10Roots : dagCheckRoots k10Mask k10Goal k10Chart (dagKnownCloses k10Goal k10Cuts) k10Witnesses (dagRef 2 k10States k10Moves k10Links 0) k10Stock 5 = true := k10RootAll
theorem k10Known : Known k10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10Lower : Lower k10Mask k10Stock k10Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k10Autos _ _ _ k10Known _ k10Roots k10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k10Fact : Bound := (k10Mask, k10Stock, 6, k10Goal)

def k11Mask : Word := 0x44444444444444444444444444444444
def k11Goal : Word := 0x44444444444400004400440040000000
def k11Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def k11Witnesses := unpackWitnesses k11Stock [15386, 277526, 539662, 807946, 1090578]
def k11Cuts : List Bound := []
def k11Chart : Option RowChart := some ⟨[30, 42, 46, 58, 82, 86, 90, 98, 102, 62, 94, 106, 26, 22, 14, 34, 38, 50, 54, 66, 70, 74, 78, 10], rfl⟩
def k11Sample : DagSample := (0x446221188945a190e8345a0d0e88c56130b82c56070b88452110a82452050a81c1e0b078341e, 17)
def k11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k11Data : Forest := fun i => decodeNode 1 2 0x0 i
def k11Tags := dagTraceTags k11Mask 17 (dagTagBases k11Stock 0x1d550d5541f55cf55e0787 0xc44091100e44cb11a0786 17) 4 k11Data
def k11States := dagTrace k11Mask k11Stock 4 k11Data
def k11MoveCert : List (DagMoveRecord 128) := []
def k11Moves := dagMoves k11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11Autos : DagMovesOK k11Mask k11Goal 128 k11Moves := dagMovesOfCheck (by decide +kernel)
def k11Check := dagCheckNode k11Mask k11Goal k11Chart (dagKnownCloses k11Goal k11Cuts) 0 k11States k11Moves k11Links k11Sample k11Tags
def k11RootAt (token : Nat) : Bool :=
  let s := rootState k11Stock 4 token
  !dagAllowedRoot k11Witnesses s.2.1 || dagLocal k11Mask k11Goal k11Chart (dagKnownCloses k11Goal k11Cuts) s ||
  dagRef 0 k11States k11Moves k11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11RootAll : treeBlock 0 32 k11RootAt = true := by decide +kernel
theorem k11Blk_0 : treeBlock 0 0 k11Check = true := rfl
theorem k11Roots : dagCheckRoots k11Mask k11Goal k11Chart (dagKnownCloses k11Goal k11Cuts) k11Witnesses (dagRef 0 k11States k11Moves k11Links 0) k11Stock 4 = true := k11RootAll
theorem k11Known : Known k11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11Lower : Lower k11Mask k11Stock k11Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k11Autos _ _ _ k11Known _ k11Roots k11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k11Fact : Bound := (k11Mask, k11Stock, 5, k11Goal)

def k12Mask : Word := 0xaaaaaaaaaaaaaaaa
def k12Goal : Word := 0xaa00a800a8000000
def k12Stock : List Word := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def k12Witnesses := unpackWitnesses k12Stock [13849, 277017, 538131, 800267, 1070603]
def k12Cuts : List Bound := []
def k12Chart : Option RowChart := some ⟨[27, 29, 43, 45, 57, 47, 31, 59, 61, 63, 27, 29, 25, 41, 15, 11, 13, 23, 19, 35, 37, 39, 21, 49], rfl⟩
def k12Sample : DagSample := (0x62390c8e45239118ac1e2f0787c2e1f068b41a1d0a874522d148ac162b0586c261b0c874321b, 17)
def k12Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def k12Data : Forest := fun i => decodeNode 1 6 0x87e i
def k12Tags := dagTraceTags k12Mask 17 (dagTagBases k12Stock 0x1f270e6c7ffffc3f843c3d 0x16060c243b6dec3f003c1c 17) 5 k12Data
def k12States := dagTrace k12Mask k12Stock 5 k12Data
def k12MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k12Moves := dagMoves k12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12Autos : DagMovesOK k12Mask k12Goal 128 k12Moves := dagMovesOfCheck (by decide +kernel)
def k12Check := dagCheckNode k12Mask k12Goal k12Chart (dagKnownCloses k12Goal k12Cuts) 2 k12States k12Moves k12Links k12Sample k12Tags
def k12RootAt (token : Nat) : Bool :=
  let s := rootState k12Stock 5 token
  !dagAllowedRoot k12Witnesses s.2.1 || dagLocal k12Mask k12Goal k12Chart (dagKnownCloses k12Goal k12Cuts) s ||
  dagRef 2 k12States k12Moves k12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12RootAll : treeBlock 0 32 k12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12Blk_0 : treeBlock 0 2 k12Check = true := by decide +kernel
theorem k12Roots : dagCheckRoots k12Mask k12Goal k12Chart (dagKnownCloses k12Goal k12Cuts) k12Witnesses (dagRef 2 k12States k12Moves k12Links 0) k12Stock 5 = true := k12RootAll
theorem k12Known : Known k12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12Lower : Lower k12Mask k12Stock k12Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k12Autos _ _ _ k12Known _ k12Roots k12Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k12Fact : Bound := (k12Mask, k12Stock, 6, k12Goal)

def k13Mask : Word := 0xffffffff00000000
def k13Goal : Word := 0xfe00ec0000000000
def k13Stock : List Word := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def k13Witnesses := unpackWitnesses k13Stock [23084, 283688, 547369, 807970, 1077801]
def k13Cuts : List Bound := []
def k13Chart : Option RowChart := some ⟨[45, 57, 60, 46, 43, 58, 42, 59, 47, 61, 62, 63, 41, 44, 56, 38, 39, 40, 34, 35, 49, 50, 51, 52], rfl⟩
def k13Sample : DagSample := (0x130b8703a128b4582e160f0462b1c0f0522b1c0e45239110a8522d140a8582d, 14)
def k13Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def k13Data : Forest := fun i => decodeNode 1 6 0x3e i
def k13Tags := dagTraceTags k13Mask 14 (dagTagBases k13Stock 0x12b0fffee85d528975 0x10a05bdee018420954 14) 5 k13Data
def k13States := dagTrace k13Mask k13Stock 5 k13Data
def k13MoveCert : List (DagMoveRecord 128) := []
def k13Moves := dagMoves k13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13Autos : DagMovesOK k13Mask k13Goal 128 k13Moves := dagMovesOfCheck (by decide +kernel)
def k13Check := dagCheckNode k13Mask k13Goal k13Chart (dagKnownCloses k13Goal k13Cuts) 1 k13States k13Moves k13Links k13Sample k13Tags
def k13RootAt (token : Nat) : Bool :=
  let s := rootState k13Stock 5 token
  !dagAllowedRoot k13Witnesses s.2.1 || dagLocal k13Mask k13Goal k13Chart (dagKnownCloses k13Goal k13Cuts) s ||
  dagRef 1 k13States k13Moves k13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13RootAll : treeBlock 0 32 k13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13Blk_0 : treeBlock 0 1 k13Check = true := by decide +kernel
theorem k13Roots : dagCheckRoots k13Mask k13Goal k13Chart (dagKnownCloses k13Goal k13Cuts) k13Witnesses (dagRef 1 k13States k13Moves k13Links 0) k13Stock 5 = true := k13RootAll
theorem k13Known : Known k13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13Lower : Lower k13Mask k13Stock k13Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k13Autos _ _ _ k13Known _ k13Roots k13Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k13Fact : Bound := (k13Mask, k13Stock, 6, k13Goal)

def k14Mask : Word := 0x3333333333333333
def k14Goal : Word := 0x3200200030000000
def k14Stock : List Word := [0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000]
def k14Witnesses := unpackWitnesses k14Stock [23084, 276504, 538644, 800780, 1071629]
def k14Cuts : List Bound := []
def k14Chart : Option RowChart := some ⟨[45, 57, 28, 29, 60, 61, 45, 57, 28, 29, 60, 61, 13, 25, 41, 44, 56, 12, 37, 20, 21, 49, 52, 53], rfl⟩
def k14Sample : DagSample := (0x160f062391c0f05239128b4522d0c8e41a1d0a874321d1c0e41a2d06070281c0c070582d, 16)
def k14Links : DagLinks := dagLookupLinks 0x119 0xe01f 3 1 6 2 1 3
def k14Data : Forest := fun i => decodeNode 1 7 0x30be i
def k14Tags := dagTraceTags k14Mask 16 (dagTagBases k14Stock 0xfe31f3eeffffaddf5ff1 0xfc2162e6b77b899d5fd0 16) 5 k14Data
def k14States := dagTrace k14Mask k14Stock 5 k14Data
def k14MoveCert : List (DagMoveRecord 128) := []
def k14Moves := dagMoves k14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14Autos : DagMovesOK k14Mask k14Goal 128 k14Moves := dagMovesOfCheck (by decide +kernel)
def k14Check := dagCheckNode k14Mask k14Goal k14Chart (dagKnownCloses k14Goal k14Cuts) 2 k14States k14Moves k14Links k14Sample k14Tags
def k14RootAt (token : Nat) : Bool :=
  let s := rootState k14Stock 5 token
  !dagAllowedRoot k14Witnesses s.2.1 || dagLocal k14Mask k14Goal k14Chart (dagKnownCloses k14Goal k14Cuts) s ||
  dagRef 2 k14States k14Moves k14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14RootAll : treeBlock 0 32 k14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14Blk_0 : treeBlock 0 2 k14Check = true := by decide +kernel
theorem k14Roots : dagCheckRoots k14Mask k14Goal k14Chart (dagKnownCloses k14Goal k14Cuts) k14Witnesses (dagRef 2 k14States k14Moves k14Links 0) k14Stock 5 = true := k14RootAll
theorem k14Known : Known k14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14Lower : Lower k14Mask k14Stock k14Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k14Autos _ _ _ k14Known _ k14Roots k14Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k14Fact : Bound := (k14Mask, k14Stock, 6, k14Goal)

def k15Mask : Word := 0x50505050505050505050505050505050
def k15Goal : Word := 0x50505050505000005000400050000000
def k15Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def k15Witnesses := unpackWitnesses k15Stock [23596, 276500, 538636, 809998, 1091604]
def k15Cuts : List Bound := []
def k15Chart : Option RowChart := some ⟨[46, 30, 28, 60, 84, 86, 100, 102, 108, 62, 92, 94, 44, 20, 22, 38, 14, 52, 54, 68, 70, 76, 78, 12], rfl⟩
def k15Sample : DagSample := (0x4c66261b088541a0f0486423198583c130b82c56221901c1e0b0782854070b8181c0a070582e, 17)
def k15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k15Data : Forest := fun i => decodeNode 1 2 0x0 i
def k15Tags := dagTraceTags k15Mask 17 (dagTagBases k15Stock 0x1d990df44995d94cdf0b69 0xc8809b00884c9089b0b68 17) 4 k15Data
def k15States := dagTrace k15Mask k15Stock 4 k15Data
def k15MoveCert : List (DagMoveRecord 128) := []
def k15Moves := dagMoves k15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15Autos : DagMovesOK k15Mask k15Goal 128 k15Moves := dagMovesOfCheck (by decide +kernel)
def k15Check := dagCheckNode k15Mask k15Goal k15Chart (dagKnownCloses k15Goal k15Cuts) 0 k15States k15Moves k15Links k15Sample k15Tags
def k15RootAt (token : Nat) : Bool :=
  let s := rootState k15Stock 4 token
  !dagAllowedRoot k15Witnesses s.2.1 || dagLocal k15Mask k15Goal k15Chart (dagKnownCloses k15Goal k15Cuts) s ||
  dagRef 0 k15States k15Moves k15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15RootAll : treeBlock 0 32 k15RootAt = true := by decide +kernel
theorem k15Blk_0 : treeBlock 0 0 k15Check = true := rfl
theorem k15Roots : dagCheckRoots k15Mask k15Goal k15Chart (dagKnownCloses k15Goal k15Cuts) k15Witnesses (dagRef 0 k15States k15Moves k15Links 0) k15Stock 4 = true := k15RootAll
theorem k15Known : Known k15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15Lower : Lower k15Mask k15Stock k15Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k15Autos _ _ _ k15Known _ k15Roots k15Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k15Fact : Bound := (k15Mask, k15Stock, 5, k15Goal)

def k16Mask : Word := 0xff00ff00ff00ff00
def k16Goal : Word := 0xfe00ec00f8000000
def k16Stock : List Word := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def k16Witnesses := unpackWitnesses k16Stock [13850, 275993, 538648, 800267, 1070090]
def k16Cuts : List Bound := []
def k16Chart : Option RowChart := some ⟨[27, 45, 57, 30, 42, 43, 28, 46, 29, 58, 60, 47, 25, 26, 41, 44, 56, 13, 14, 15, 11, 40, 24, 12], rfl⟩
def k16Sample : DagSample := (0xd0a8703c1c0e81e2d1c0a8343a160a81e1e148a852390c8e41c2e07078522d160b81a2d06874341e148ac7039058ac181c0c874502a160b4142a0586c301c0c86c341b, 30)
def k16Links : DagLinks := dagLookupLinks 0x3a0740e81d03a0740e81d03a0740e81d03a0740e81d03a0740dc7b8370645c4370ee05c0b81686d05059c330650c81900f941f001 0x3231e2433c460788b0e2e4961b6202a6284c021081e203343e65078040e8081cc383725869880a18a1300832c6060cf8bb1e16028ab870564b2a3101431426011430e67e1c1293723266424b47c964c63796c67398ae6b13c86218ec4038cdc69998c32b1664e28c7c498d883150e629180de28198602b0a04f1007e180d840130601e0802408040001f 11 5 12 6 1 7
def k16Data : Forest := fun i => decodeNode 5 17 0x679303c9e1c400f1e668e3287008380415870892c4310218c0e67c663c2814124b046282008149b864cc325a192c099b84ccc26561327098f84c6c262a131408158409c2026100f080484020203e0 i
def k16Tags := dagTraceTags k16Mask 30 (dagTagBases k16Stock 0x3fbdce706568d63d447f1a4af9a696c4196eab 0x1ab18c60ec20521c4c6e120951848644796a8a 30) 7 k16Data
def k16States := dagTrace k16Mask k16Stock 7 k16Data
def k16MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k16Moves := dagMoves k16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16Autos : DagMovesOK k16Mask k16Goal 128 k16Moves := dagMovesOfCheck (by decide +kernel)
def k16Check := dagCheckNode k16Mask k16Goal k16Chart (dagKnownCloses k16Goal k16Cuts) 37 k16States k16Moves k16Links k16Sample k16Tags
def k16RootAt (token : Nat) : Bool :=
  let s := rootState k16Stock 7 token
  !dagAllowedRoot k16Witnesses s.2.1 || dagLocal k16Mask k16Goal k16Chart (dagKnownCloses k16Goal k16Cuts) s ||
  dagRef 37 k16States k16Moves k16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16RootAll : treeBlock 0 32 k16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16Blk_0 : treeBlock 0 32 k16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16Blk_32 : treeBlock 32 5 k16Check = true := by decide +kernel
theorem k16Mrg_0_0 : treeBlock 0 37 k16Check = true := @treeBlock_merge 0 32 5 k16Check k16Blk_0 k16Blk_32
theorem k16Roots : dagCheckRoots k16Mask k16Goal k16Chart (dagKnownCloses k16Goal k16Cuts) k16Witnesses (dagRef 37 k16States k16Moves k16Links 0) k16Stock 7 = true := k16RootAll
theorem k16Known : Known k16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16Lower : Lower k16Mask k16Stock k16Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ k16Autos _ _ _ k16Known _ k16Roots k16Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k16Fact : Bound := (k16Mask, k16Stock, 8, k16Goal)

def k17Mask : Word := 0x33003300330033003300330033003300
def k17Goal : Word := 0x33003300330000003200200030000000
def k17Stock : List Word := [0x22002200220022002200220022002200, 0x30003000300030003000300030003000, 0x33000000330000003300000033000000, 0x33003300000000003300330000000000, 0x33003300330033000000000000000000]
def k17Witnesses := unpackWitnesses k17Stock [23084, 276504, 538636, 809485, 1093656]
def k17Cuts : List Bound := []
def k17Chart : Option RowChart := some ⟨[45, 57, 28, 29, 60, 88, 89, 104, 105, 108, 93, 92, 25, 41, 44, 56, 13, 24, 72, 73, 76, 77, 40, 12], rfl⟩
def k17Sample : DagSample := (0x9058161b05868149a49269160f0703c141a09068148e4522d0c964323906874321d1c0e43058068b4181c0c070582d, 21)
def k17Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0c0b1b09290901801 0x16050b3184814298c120508c383c9619880a66c4314181b080982010001f 8 4 12 4 1 6
def k17Data : Forest := fun i => decodeNode 4 16 0x318a63040284c38192c162013361314103610261008101f0 i
def k17Tags := dagTraceTags k17Mask 21 (dagTagBases k17Stock 0x1f32107fe94c32fd91899e30fe9 0x11100077610810dc99011a30fc8 21) 6 k17Data
def k17States := dagTrace k17Mask k17Stock 6 k17Data
def k17MoveCert : List (DagMoveRecord 128) := []
def k17Moves := dagMoves k17MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17Autos : DagMovesOK k17Mask k17Goal 128 k17Moves := dagMovesOfCheck (by decide +kernel)
def k17Check := dagCheckNode k17Mask k17Goal k17Chart (dagKnownCloses k17Goal k17Cuts) 12 k17States k17Moves k17Links k17Sample k17Tags
def k17RootAt (token : Nat) : Bool :=
  let s := rootState k17Stock 6 token
  !dagAllowedRoot k17Witnesses s.2.1 || dagLocal k17Mask k17Goal k17Chart (dagKnownCloses k17Goal k17Cuts) s ||
  dagRef 12 k17States k17Moves k17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17RootAll : treeBlock 0 32 k17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17Blk_0 : treeBlock 0 12 k17Check = true := by decide +kernel
theorem k17Roots : dagCheckRoots k17Mask k17Goal k17Chart (dagKnownCloses k17Goal k17Cuts) k17Witnesses (dagRef 12 k17States k17Moves k17Links 0) k17Stock 6 = true := k17RootAll
theorem k17Known : Known k17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17Lower : Lower k17Mask k17Stock k17Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k17Autos _ _ _ k17Known _ k17Roots k17Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k17Fact : Bound := (k17Mask, k17Stock, 7, k17Goal)

def k18Mask : Word := 0xf000f000f000f000f000f000f000f00
def k18Goal : Word := 0xf000f000f0000000e000c0008000000
def k18Stock : List Word := [0xa000a000a000a000a000a000a000a00, 0xc000c000c000c000c000c000c000c00, 0xf0000000f0000000f0000000f000000, 0xf000f00000000000f000f0000000000, 0xf000f000f000f000000000000000000]
def k18Witnesses := unpackWitnesses k18Stock [13850, 275993, 538123, 807946, 1093656]
def k18Cuts : List Bound := []
def k18Chart : Option RowChart := some ⟨[27, 57, 43, 42, 58, 88, 89, 90, 104, 105, 91, 106, 25, 26, 41, 56, 11, 40, 72, 73, 74, 75, 24, 10], rfl⟩
def k18Sample : DagSample := (0x9068141a0343a24964703a0d168323924160522b0c964162b148e4502a1c0e43058050a8161b0c86c341b, 19)
def k18Links : DagLinks := dagLookupLinks 0xe0d1c1c0c0c0b1b09290901801 0x16050b018481428cc120508c383c9619880a66c4314181b080682010001f 8 4 12 4 1 6
def k18Data : Forest := fun i => decodeNode 4 16 0x18a33040284c38192c1620133613141036101a1008101f0 i
def k18Tags := dagTraceTags k18Mask 19 (dagTagBases k18Stock 0x6aa10eabd07eadcb2a7897a7 0x48800489c05c8cc908689786 19) 6 k18Data
def k18States := dagTrace k18Mask k18Stock 6 k18Data
def k18MoveCert : List (DagMoveRecord 128) := []
def k18Moves := dagMoves k18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18Autos : DagMovesOK k18Mask k18Goal 128 k18Moves := dagMovesOfCheck (by decide +kernel)
def k18Check := dagCheckNode k18Mask k18Goal k18Chart (dagKnownCloses k18Goal k18Cuts) 12 k18States k18Moves k18Links k18Sample k18Tags
def k18RootAt (token : Nat) : Bool :=
  let s := rootState k18Stock 6 token
  !dagAllowedRoot k18Witnesses s.2.1 || dagLocal k18Mask k18Goal k18Chart (dagKnownCloses k18Goal k18Cuts) s ||
  dagRef 12 k18States k18Moves k18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18RootAll : treeBlock 0 32 k18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18Blk_0 : treeBlock 0 12 k18Check = true := by decide +kernel
theorem k18Roots : dagCheckRoots k18Mask k18Goal k18Chart (dagKnownCloses k18Goal k18Cuts) k18Witnesses (dagRef 12 k18States k18Moves k18Links 0) k18Stock 6 = true := k18RootAll
theorem k18Known : Known k18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18Lower : Lower k18Mask k18Stock k18Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k18Autos _ _ _ k18Known _ k18Roots k18Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k18Fact : Bound := (k18Mask, k18Stock, 7, k18Goal)

def k19Mask : Word := 0x55005500550055005500550055005500
def k19Goal : Word := 0x55005500550000005400440050000000
def k19Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def k19Witnesses := unpackWitnesses k19Stock [21544, 276504, 538636, 807946, 1093656]
def k19Cuts : List Bound := []
def k19Chart : Option RowChart := some ⟨[28, 30, 42, 46, 58, 60, 88, 90, 104, 108, 92, 106, 26, 44, 56, 40, 24, 14, 72, 74, 76, 78, 10, 12], rfl⟩
def k19Sample : DagSample := (0x161b090682416050680d0e8583c1c0f0703a0d1681c2e07078341e160b83058050a8181c0c070502a, 18)
def k19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k19Data : Forest := fun i => decodeNode 1 2 0x0 i
def k19Tags := dagTraceTags k19Mask 18 (dagTagBases k19Stock 0x3c210df4a4bed68679827e9 0x18000970842e528469023c8 18) 4 k19Data
def k19States := dagTrace k19Mask k19Stock 4 k19Data
def k19MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k19Moves := dagMoves k19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19Autos : DagMovesOK k19Mask k19Goal 128 k19Moves := dagMovesOfCheck (by decide +kernel)
def k19Check := dagCheckNode k19Mask k19Goal k19Chart (dagKnownCloses k19Goal k19Cuts) 0 k19States k19Moves k19Links k19Sample k19Tags
def k19RootAt (token : Nat) : Bool :=
  let s := rootState k19Stock 4 token
  !dagAllowedRoot k19Witnesses s.2.1 || dagLocal k19Mask k19Goal k19Chart (dagKnownCloses k19Goal k19Cuts) s ||
  dagRef 0 k19States k19Moves k19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19RootAll : treeBlock 0 32 k19RootAt = true := by decide +kernel
theorem k19Blk_0 : treeBlock 0 0 k19Check = true := rfl
theorem k19Roots : dagCheckRoots k19Mask k19Goal k19Chart (dagKnownCloses k19Goal k19Cuts) k19Witnesses (dagRef 0 k19States k19Moves k19Links 0) k19Stock 4 = true := k19RootAll
theorem k19Known : Known k19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19Lower : Lower k19Mask k19Stock k19Goal 5 := by
  apply lowerDag (width := 128) _ _ _ _ k19Autos _ _ _ k19Known _ k19Roots k19Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k19Fact : Bound := (k19Mask, k19Stock, 5, k19Goal)

def k20Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def k20Goal : Word := 0xaa00aa00aa000000aa00a800a8000000
def k20Stock : List Word := [0x88008800880088008800880088008800, 0xa000a000a000a000a000a000a000a000, 0xaa000000aa000000aa000000aa000000, 0xaa00aa0000000000aa00aa0000000000, 0xaa00aa00aa00aa000000000000000000]
def k20Witnesses := unpackWitnesses k20Stock [13849, 277017, 538123, 808459, 1094169]
def k20Cuts : List Bound := []
def k20Chart : Option RowChart := some ⟨[27, 29, 43, 45, 57, 89, 105, 47, 91, 93, 95, 31, 25, 41, 15, 11, 13, 73, 75, 77, 79, 9, 25, 41], rfl⟩
def k20Sample : DagSample := (0xc8e45239078bc1e1f149a41a2d06874522d148ac3259058ac161b0c874321b, 14)
def k20Links : DagLinks := dagLookupLinks 0x18ac4e1 0x30a0c28acd0834104001f 5 2 10 3 1 4
def k20Data : Forest := fun i => decodeNode 2 8 0xa2d1417c i
def k20Tags := dagTraceTags k20Mask 14 (dagTagBases k20Stock 0x210eda34973708c2d 0x49820133600c0c 14) 5 k20Data
def k20States := dagTrace k20Mask k20Stock 5 k20Data
def k20MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k20Moves := dagMoves k20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20Autos : DagMovesOK k20Mask k20Goal 128 k20Moves := dagMovesOfCheck (by decide +kernel)
def k20Check := dagCheckNode k20Mask k20Goal k20Chart (dagKnownCloses k20Goal k20Cuts) 4 k20States k20Moves k20Links k20Sample k20Tags
def k20RootAt (token : Nat) : Bool :=
  let s := rootState k20Stock 5 token
  !dagAllowedRoot k20Witnesses s.2.1 || dagLocal k20Mask k20Goal k20Chart (dagKnownCloses k20Goal k20Cuts) s ||
  dagRef 4 k20States k20Moves k20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20RootAll : treeBlock 0 32 k20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20Blk_0 : treeBlock 0 4 k20Check = true := by decide +kernel
theorem k20Roots : dagCheckRoots k20Mask k20Goal k20Chart (dagKnownCloses k20Goal k20Cuts) k20Witnesses (dagRef 4 k20States k20Moves k20Links 0) k20Stock 5 = true := k20RootAll
theorem k20Known : Known k20Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20Lower : Lower k20Mask k20Stock k20Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k20Autos _ _ _ k20Known _ k20Roots k20Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k20Fact : Bound := (k20Mask, k20Stock, 6, k20Goal)

def k21Mask : Word := 0xff000000ff000000ff000000ff000000
def k21Goal : Word := 0xff000000ff000000fe000000f8000000
def k21Stock : List Word := [0xaa000000aa000000aa000000aa000000, 0xcc000000cc000000cc000000cc000000, 0xf0000000f0000000f0000000f0000000, 0xff00000000000000ff00000000000000, 0xff000000ff0000000000000000000000]
def k21Witnesses := unpackWitnesses k21Stock [13850, 275993, 538648, 815641, 1093656]
def k21Cuts : List Bound := []
def k21Chart : Option RowChart := some ⟨[27, 57, 58, 30, 28, 29, 60, 88, 89, 90, 120, 63, 25, 26, 56, 24, 25, 26, 56, 24, 25, 26, 56, 24], rfl⟩
def k21Sample : DagSample := (0x1c1e0703c0d168341e0c964343a0c874703a1c0e430580c8e4301c0c86c341b, 14)
def k21Links : DagLinks := dagLookupLinks 0x119 0x38d001f 3 1 11 2 1 3
def k21Data : Forest := fun i => decodeNode 1 12 0xc6903e i
def k21Tags := dagTraceTags k21Mask 14 (dagTagBases k21Stock 0x2a10c5a1484350c2ab 0xc180000340428a 14) 5 k21Data
def k21States := dagTrace k21Mask k21Stock 5 k21Data
def k21MoveCert : List (DagMoveRecord 128) := []
def k21Moves := dagMoves k21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21Autos : DagMovesOK k21Mask k21Goal 128 k21Moves := dagMovesOfCheck (by decide +kernel)
def k21Check := dagCheckNode k21Mask k21Goal k21Chart (dagKnownCloses k21Goal k21Cuts) 2 k21States k21Moves k21Links k21Sample k21Tags
def k21RootAt (token : Nat) : Bool :=
  let s := rootState k21Stock 5 token
  !dagAllowedRoot k21Witnesses s.2.1 || dagLocal k21Mask k21Goal k21Chart (dagKnownCloses k21Goal k21Cuts) s ||
  dagRef 2 k21States k21Moves k21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21RootAll : treeBlock 0 32 k21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21Blk_0 : treeBlock 0 2 k21Check = true := by decide +kernel
theorem k21Roots : dagCheckRoots k21Mask k21Goal k21Chart (dagKnownCloses k21Goal k21Cuts) k21Witnesses (dagRef 2 k21States k21Moves k21Links 0) k21Stock 5 = true := k21RootAll
theorem k21Known : Known k21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21Lower : Lower k21Mask k21Stock k21Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k21Autos _ _ _ k21Known _ k21Roots k21Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k21Fact : Bound := (k21Mask, k21Stock, 6, k21Goal)

def k22Mask : Word := 0xff00ff0000000000ff00ff0000000000
def k22Goal : Word := 0xff00ff0000000000fe00ec0000000000
def k22Stock : List Word := [0xaa00aa0000000000aa00aa0000000000, 0xcc00cc0000000000cc00cc0000000000, 0xf000f00000000000f000f00000000000, 0xff00000000000000ff00000000000000, 0xff00ff00000000000000000000000000]
def k22Witnesses := unpackWitnesses k22Stock [23084, 283688, 547369, 815657, 1101864]
def k22Cuts : List Bound := []
def k22Chart : Option RowChart := some ⟨[45, 57, 60, 46, 43, 58, 42, 104, 105, 108, 120, 63, 41, 44, 56, 40, 41, 44, 56, 40, 41, 44, 56, 40], rfl⟩
def k22Sample : DagSample := (0x1c1e0703a161b0582e149a4583c1c0f0522b1c0e45068148e4522d140a8582d, 14)
def k22Links : DagLinks := dagLookupLinks 0x119 0xe6801f 3 1 10 2 1 3
def k22Data : Forest := fun i => decodeNode 1 11 0x33483e i
def k22Tags := dagTraceTags k22Mask 14 (dagTagBases k22Stock 0x2a10c6a0d85510826d 0xc280d01000024c 14) 5 k22Data
def k22States := dagTrace k22Mask k22Stock 5 k22Data
def k22MoveCert : List (DagMoveRecord 128) := []
def k22Moves := dagMoves k22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22Autos : DagMovesOK k22Mask k22Goal 128 k22Moves := dagMovesOfCheck (by decide +kernel)
def k22Check := dagCheckNode k22Mask k22Goal k22Chart (dagKnownCloses k22Goal k22Cuts) 2 k22States k22Moves k22Links k22Sample k22Tags
def k22RootAt (token : Nat) : Bool :=
  let s := rootState k22Stock 5 token
  !dagAllowedRoot k22Witnesses s.2.1 || dagLocal k22Mask k22Goal k22Chart (dagKnownCloses k22Goal k22Cuts) s ||
  dagRef 2 k22States k22Moves k22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22RootAll : treeBlock 0 32 k22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22Blk_0 : treeBlock 0 2 k22Check = true := by decide +kernel
theorem k22Roots : dagCheckRoots k22Mask k22Goal k22Chart (dagKnownCloses k22Goal k22Cuts) k22Witnesses (dagRef 2 k22States k22Moves k22Links 0) k22Stock 5 = true := k22RootAll
theorem k22Known : Known k22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22Lower : Lower k22Mask k22Stock k22Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k22Autos _ _ _ k22Known _ k22Roots k22Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k22Fact : Bound := (k22Mask, k22Stock, 6, k22Goal)

def k23Mask : Word := 0x5555555555555555
def k23Goal : Word := 0x5400440050000000
def k23Stock : List Word := [0x4444444444444444, 0x5050505050505050, 0x5500550055005500, 0x5555000055550000, 0x5555555500000000]
def k23Witnesses := unpackWitnesses k23Stock [21544, 276504, 538644, 800780, 1070090]
def k23Cuts : List Bound := []
def k23Chart : Option RowChart := some ⟨[28, 30, 42, 46, 58, 60, 62, 28, 30, 42, 46, 58, 14, 26, 44, 56, 22, 24, 12, 34, 38, 40, 10, 50], rfl⟩
def k23Sample : DagSample := (0x130b8343a160f0442a1c0f0703a070b81c1e0b078341e160b8142a06070281c0c070502a, 16)
def k23Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k23Data : Forest := fun i => decodeNode 1 2 0x0 i
def k23Tags := dagTraceTags k23Mask 16 (dagTagBases k23Stock 0xfe316dceffffabeed7f1 0xbc214cc66f7ba3acd3d0 16) 3 k23Data
def k23States := dagTrace k23Mask k23Stock 3 k23Data
def k23MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k23Moves := dagMoves k23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23Autos : DagMovesOK k23Mask k23Goal 128 k23Moves := dagMovesOfCheck (by decide +kernel)
def k23Check := dagCheckNode k23Mask k23Goal k23Chart (dagKnownCloses k23Goal k23Cuts) 0 k23States k23Moves k23Links k23Sample k23Tags
def k23RootAt (token : Nat) : Bool :=
  let s := rootState k23Stock 3 token
  !dagAllowedRoot k23Witnesses s.2.1 || dagLocal k23Mask k23Goal k23Chart (dagKnownCloses k23Goal k23Cuts) s ||
  dagRef 0 k23States k23Moves k23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23RootAll : treeBlock 0 32 k23RootAt = true := by decide +kernel
theorem k23Blk_0 : treeBlock 0 0 k23Check = true := rfl
theorem k23Roots : dagCheckRoots k23Mask k23Goal k23Chart (dagKnownCloses k23Goal k23Cuts) k23Witnesses (dagRef 0 k23States k23Moves k23Links 0) k23Stock 3 = true := k23RootAll
theorem k23Known : Known k23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23Lower : Lower k23Mask k23Stock k23Goal 4 := by
  apply lowerDag (width := 128) _ _ _ _ k23Autos _ _ _ k23Known _ k23Roots k23Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k23Fact : Bound := (k23Mask, k23Stock, 4, k23Goal)

def k24Mask : Word := 0xf0f0f0f0f0f0f0f
def k24Goal : Word := 0xe000c0008000000
def k24Stock : List Word := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def k24Witnesses := unpackWitnesses k24Stock [13850, 275993, 538131, 800267, 1070090]
def k24Cuts : List Bound := []
def k24Chart : Option RowChart := some ⟨[27, 57, 43, 42, 58, 59, 27, 57, 43, 42, 58, 59, 11, 25, 26, 41, 56, 34, 35, 40, 10, 49, 50, 51], rfl⟩
def k24Sample : DagSample := (0xd0e862391c0e83239118ac522b058ac5239110a8502a1c0e4142a0586c261b0c86c341b, 16)
def k24Links : DagLinks := dagLookupLinks 0x119 0xc81f 3 1 6 2 1 3
def k24Data : Forest := fun i => decodeNode 1 7 0x24be i
def k24Tags := dagTraceTags k24Mask 16 (dagTagBases k24Stock 0xfff0f12fffffaedf5f2f 0x6de0f027b77b8a9d5f0e 16) 5 k24Data
def k24States := dagTrace k24Mask k24Stock 5 k24Data
def k24MoveCert : List (DagMoveRecord 128) := []
def k24Moves := dagMoves k24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24Autos : DagMovesOK k24Mask k24Goal 128 k24Moves := dagMovesOfCheck (by decide +kernel)
def k24Check := dagCheckNode k24Mask k24Goal k24Chart (dagKnownCloses k24Goal k24Cuts) 2 k24States k24Moves k24Links k24Sample k24Tags
def k24RootAt (token : Nat) : Bool :=
  let s := rootState k24Stock 5 token
  !dagAllowedRoot k24Witnesses s.2.1 || dagLocal k24Mask k24Goal k24Chart (dagKnownCloses k24Goal k24Cuts) s ||
  dagRef 2 k24States k24Moves k24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24RootAll : treeBlock 0 32 k24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24Blk_0 : treeBlock 0 2 k24Check = true := by decide +kernel
theorem k24Roots : dagCheckRoots k24Mask k24Goal k24Chart (dagKnownCloses k24Goal k24Cuts) k24Witnesses (dagRef 2 k24States k24Moves k24Links 0) k24Stock 5 = true := k24RootAll
theorem k24Known : Known k24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24Lower : Lower k24Mask k24Stock k24Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k24Autos _ _ _ k24Known _ k24Roots k24Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k24Fact : Bound := (k24Mask, k24Stock, 6, k24Goal)

def k25Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def k25Goal : Word := 0xff00ff00ff000000fe00ec00f8000000
def k25Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def k25Witnesses := unpackWitnesses k25Stock [13850, 275993, 538648, 800267, 1070090, 1355800]
def k25Cuts : List Bound := [k16Fact, k17Fact, k18Fact, k20Fact, k21Fact, k22Fact, k19Fact]
def k25Chart : Option RowChart := some ⟨[27, 45, 57, 30, 42, 43, 28, 46, 29, 58, 60, 88, 25, 26, 41, 44, 56, 11, 13, 40, 14, 15, 24, 72], rfl⟩
def k25Sample : DagSample := (0x1c0a8321c241605269148a8343a0d0a870781c0f0703a160f01e1e241a052390c8e4586c161a05068070b81c1e148b4582e0d1681a2d06874341e148ac70390c964162b06070321d140a8582d0c160142a0586c301c0c86c341b, 40)
def k25Links : DagLinks := dagLookupLinks 0x3001800c006003001800c006003001800c006003001800c006003001800c0060030017a3bd05e82f417a0bd05e82e87740ba05d02e81740b90dc06d09680b405a02d01680b405a02cc3660b01d70ab815c0ab1d582a834e3a7053829834c0a6053029814c0a50d2829414a0a21d086841420a105082841401a0050027c33e09f04f827c13e09f04f827073809c04e026473209904a162d3068728b61994eb0d4882210d9c5e72740b4406a001 0xe26206231468008e0c386092c586206633c6702a6692cdf6206501f640086304c60c38de92c576206233c6103c60c385e92c566205f330dec385e92c556205d0305a0285c04cdb0285b01c5a31d590325963e58c38d792c5662057c385692c55620b9620393145403d5303c17008d0f4450c385292cd1629b862051329383142602516008cdf4450c3ebb92c376202d331153144f02a4e01e4dc394cc38c3937ba92c466374062b36620b2337ae333a232b2131f1b315143144b0374a02b4901f480134793d4692cb46204503d4403c1300843f4442c3eb56203d31eac03f4103112008c0f4440c38bf93e3f9323e92cbd6423d336aa03f2a0333c0259d01d1d011110083bc393ac3839937389333792d3692c356373462b33620b0337ab3332f32b29327a031f1a3151031432f4431c3e306202f3142ef442dc382c9432b92c2a62b296202833e1c31e19314270432603e2502a2401e2300822f4421c382092c1f63e1e6321d32a1c0329bf441bc389a92c1a6209933e193329802a1801e95c3994c3817937169331592d1492c926379362b90620133371232b1131f103148f0370f02b8e01f0e0138bc398ac380d9370c9330b92d0a92c886378962b86620093370832b0731f0631485037840330502b040278301f0301302009010080003f 13 5 12 7 1 7
def k25Data : Forest := fun i => decodeNode 7 19 0x45402a8d2591407e28044504c7a678e80f1d61c373306b258d00c188262701c4e63a998f8ee1c15c382325845880881e8e03c1d25834ca46e1f0c02a1803c330e45e1c0b037160562c07c58098b93d15258280f4501e0af441387c240c44e1c089321125820cd8401288c390f8701e4dc3c998792d0f2581d8dc3b15876200fe881b0f83310063140de88170e02ca18592c0ac5615880299f050430a07c140a8280f050080be88130e024960463e08c6410ca8201904c3806c400ccc8180f03937052660a4b41496023370465608c7c118a0202b040260a4dc0c998192d0325804cdc09958131f02628040ac0813810130201204020081f80 i
def k25Tags := dagTraceTags k25Mask 40 (dagTagBases k25Stock 0x3109c208209fefed34d065f612db2f40b13dc3448e5036649b100609bd4b 0x200800000099e5cc30c0c7c20259270031b582400610324419581609ad0a 40) 9 k25Data
def k25States := dagTrace k25Mask k25Stock 9 k25Data
def k25MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k25Moves := dagMoves k25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Autos : DagMovesOK k25Mask k25Goal 128 k25Moves := dagMovesOfCheck (by decide +kernel)
def k25Check := dagCheckNode k25Mask k25Goal k25Chart (dagKnownCloses k25Goal k25Cuts) 105 k25States k25Moves k25Links k25Sample k25Tags
def k25RootAt (token : Nat) : Bool :=
  let s := rootState k25Stock 9 token
  !dagAllowedRoot k25Witnesses s.2.1 || dagLocal k25Mask k25Goal k25Chart (dagKnownCloses k25Goal k25Cuts) s ||
  dagRef 105 k25States k25Moves k25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25RootAll : treeBlock 0 64 k25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Blk_0 : treeBlock 0 32 k25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Blk_32 : treeBlock 32 32 k25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Blk_64 : treeBlock 64 32 k25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Blk_96 : treeBlock 96 9 k25Check = true := by decide +kernel
theorem k25Mrg_0_0 : treeBlock 0 64 k25Check = true := @treeBlock_merge 0 32 32 k25Check k25Blk_0 k25Blk_32
theorem k25Mrg_0_64 : treeBlock 64 41 k25Check = true := @treeBlock_merge 64 32 9 k25Check k25Blk_64 k25Blk_96
theorem k25Mrg_1_0 : treeBlock 0 105 k25Check = true := @treeBlock_merge 0 64 41 k25Check k25Mrg_0_0 k25Mrg_0_64
theorem k25Roots : dagCheckRoots k25Mask k25Goal k25Chart (dagKnownCloses k25Goal k25Cuts) k25Witnesses (dagRef 105 k25States k25Moves k25Links 0) k25Stock 9 = true := k25RootAll
theorem k25Known : Known k25Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) k19Lower) k22Lower) k21Lower) k20Lower) k18Lower) k17Lower) k16Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25Lower : Lower k25Mask k25Stock k25Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ k25Autos _ _ _ k25Known _ k25Roots k25Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [k25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def k25Fact : Bound := (k25Mask, k25Stock, 10, k25Goal)

def k26Mask : Word := 0xffffffffffffffff
def k26Goal : Word := 0xfe00ec00f8000000
def k26Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def k26Witnesses := unpackWitnesses k26Stock [13850, 275993, 538648, 800275, 1062411, 1332234]
def k26Cuts : List Bound := [k16Fact, k8Fact, k12Fact, k13Fact, k14Fact, k24Fact, k0Fact, k2Fact, k3Fact, k23Fact]
def k26Chart : Option RowChart := some ⟨[27, 45, 57, 30, 42, 43, 28, 46, 29, 58, 60, 47, 25, 26, 41, 44, 56, 13, 14, 15, 11, 22, 23, 24], rfl⟩
def k26Sample : DagSample := (0x1c2e070782c1e148b4582e068b41a1d0a874341e148ac7039058ac181c0a070321d140a8582d050a8161b0986c301c0c86c341b, 23)
def k26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k26Data : Forest := fun i => decodeNode 1 2 0x0 i
def k26Tags := dagTraceTags k26Mask 23 (dagTagBases k26Stock 0x271c7031d71fffffffff1d13a345d8bb95b 0x6186010d30fdefbefde19038241c8ba91a 23) 8 k26Data
def k26States := dagTrace k26Mask k26Stock 8 k26Data
def k26MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k26Moves := dagMoves k26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26Autos : DagMovesOK k26Mask k26Goal 128 k26Moves := dagMovesOfCheck (by decide +kernel)
def k26Check := dagCheckNode k26Mask k26Goal k26Chart (dagKnownCloses k26Goal k26Cuts) 0 k26States k26Moves k26Links k26Sample k26Tags
def k26RootAt (token : Nat) : Bool :=
  let s := rootState k26Stock 8 token
  !dagAllowedRoot k26Witnesses s.2.1 || dagLocal k26Mask k26Goal k26Chart (dagKnownCloses k26Goal k26Cuts) s ||
  dagRef 0 k26States k26Moves k26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26RootAll : treeBlock 0 64 k26RootAt = true := by decide +kernel
theorem k26Blk_0 : treeBlock 0 0 k26Check = true := rfl
theorem k26Roots : dagCheckRoots k26Mask k26Goal k26Chart (dagKnownCloses k26Goal k26Cuts) k26Witnesses (dagRef 0 k26States k26Moves k26Links 0) k26Stock 8 = true := k26RootAll
theorem k26Known : Known k26Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) k23Lower) k3Lower) k2Lower) k0Lower) k24Lower) k14Lower) k13Lower) k12Lower) k8Lower) k16Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26Lower : Lower k26Mask k26Stock k26Goal 9 := by
  apply lowerDag (width := 128) _ _ _ _ k26Autos _ _ _ k26Known _ k26Roots k26Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [k26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def k26Fact : Bound := (k26Mask, k26Stock, 9, k26Goal)

def k27Mask : Word := 0x33333333333333333333333333333333
def k27Goal : Word := 0x33333333333300003200200030000000
def k27Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def k27Witnesses := unpackWitnesses k27Stock [23084, 276504, 538644, 800780, 1071629, 1351696]
def k27Cuts : List Bound := [k17Fact, k5Fact, k6Fact, k10Fact, k14Fact, k0Fact, k1Fact, k2Fact, k4Fact]
def k27Chart : Option RowChart := some ⟨[45, 57, 28, 29, 60, 80, 81, 84, 85, 88, 89, 96, 25, 41, 44, 56, 13, 37, 20, 21, 49, 52, 53, 24], rfl⟩
def k27Sample : DagSample := (0xa9548261160f062391c0f02854201805239128b4522d089443239068742a1d0c8747039081401a2d06070281c0c070582d, 22)
def k27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k27Data : Forest := fun i => decodeNode 1 2 0x0 i
def k27Tags := dagTraceTags k27Mask 22 (dagTagBases k27Stock 0xc62081ef451bd3fb8e77dfacce7f47fd1 0x420000e70419c3798a56dba48c7747f90 22) 7 k27Data
def k27States := dagTrace k27Mask k27Stock 7 k27Data
def k27MoveCert : List (DagMoveRecord 128) := []
def k27Moves := dagMoves k27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27Autos : DagMovesOK k27Mask k27Goal 128 k27Moves := dagMovesOfCheck (by decide +kernel)
def k27Check := dagCheckNode k27Mask k27Goal k27Chart (dagKnownCloses k27Goal k27Cuts) 0 k27States k27Moves k27Links k27Sample k27Tags
def k27RootAt (token : Nat) : Bool :=
  let s := rootState k27Stock 7 token
  !dagAllowedRoot k27Witnesses s.2.1 || dagLocal k27Mask k27Goal k27Chart (dagKnownCloses k27Goal k27Cuts) s ||
  dagRef 0 k27States k27Moves k27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27RootAll : treeBlock 0 64 k27RootAt = true := by decide +kernel
theorem k27Blk_0 : treeBlock 0 0 k27Check = true := rfl
theorem k27Roots : dagCheckRoots k27Mask k27Goal k27Chart (dagKnownCloses k27Goal k27Cuts) k27Witnesses (dagRef 0 k27States k27Moves k27Links 0) k27Stock 7 = true := k27RootAll
theorem k27Known : Known k27Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) k4Lower) k2Lower) k1Lower) k0Lower) k14Lower) k10Lower) k6Lower) k5Lower) k17Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27Lower : Lower k27Mask k27Stock k27Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ k27Autos _ _ _ k27Known _ k27Roots k27Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [k27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def k27Fact : Bound := (k27Mask, k27Stock, 8, k27Goal)

def k28Mask : Word := 0xffff0000ffff0000ffff0000ffff0000
def k28Goal : Word := 0xffff0000ffff0000fe000000f8000000
def k28Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xcccc0000cccc0000cccc0000cccc0000, 0xf0f00000f0f00000f0f00000f0f00000, 0xff000000ff000000ff000000ff000000, 0xffff000000000000ffff000000000000, 0xffff0000ffff00000000000000000000]
def k28Witnesses := unpackWitnesses k28Stock [13850, 275993, 538648, 800275, 1077785, 1351696]
def k28Cuts : List Bound := []
def k28Chart : Option RowChart := some ⟨[27, 57, 58, 30, 28, 29, 60, 59, 31, 61, 62, 63, 25, 26, 56, 22, 23, 24, 19, 20, 49, 50, 51, 52], rfl⟩
def k28Sample : DagSample := (0x60500c14028500994c2c1e1c0f024520a874341e08944343a0a070321d1c0e870390814032390986c301c0c86c341b, 21)
def k28Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def k28Data : Forest := fun i => decodeNode 1 7 0x7e i
def k28Tags := dagTraceTags k28Mask 21 (dagTagBases k28Stock 0x3c9040084d00dbef86cc106a9162295b 0x1080c044aeb9488006a8122291a 21) 6 k28Data
def k28States := dagTrace k28Mask k28Stock 6 k28Data
def k28MoveCert : List (DagMoveRecord 128) := []
def k28Moves := dagMoves k28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28Autos : DagMovesOK k28Mask k28Goal 128 k28Moves := dagMovesOfCheck (by decide +kernel)
def k28Check := dagCheckNode k28Mask k28Goal k28Chart (dagKnownCloses k28Goal k28Cuts) 1 k28States k28Moves k28Links k28Sample k28Tags
def k28RootAt (token : Nat) : Bool :=
  let s := rootState k28Stock 6 token
  !dagAllowedRoot k28Witnesses s.2.1 || dagLocal k28Mask k28Goal k28Chart (dagKnownCloses k28Goal k28Cuts) s ||
  dagRef 1 k28States k28Moves k28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28RootAll : treeBlock 0 64 k28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28Blk_0 : treeBlock 0 1 k28Check = true := by decide +kernel
theorem k28Roots : dagCheckRoots k28Mask k28Goal k28Chart (dagKnownCloses k28Goal k28Cuts) k28Witnesses (dagRef 1 k28States k28Moves k28Links 0) k28Stock 6 = true := k28RootAll
theorem k28Known : Known k28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28Lower : Lower k28Mask k28Stock k28Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k28Autos _ _ _ k28Known _ k28Roots k28Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k28Fact : Bound := (k28Mask, k28Stock, 7, k28Goal)

def k29Mask : Word := 0x55555555555555555555555555555555
def k29Goal : Word := 0x55555555555500005400440050000000
def k29Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def k29Witnesses := unpackWitnesses k29Stock [21544, 276504, 538644, 800780, 1070090, 1351696]
def k29Cuts : List Bound := []
def k29Chart : Option RowChart := some ⟨[28, 30, 42, 46, 58, 60, 80, 82, 84, 86, 88, 90, 26, 44, 56, 24, 14, 34, 38, 40, 20, 50, 52, 54], rfl⟩
def k29Sample : DagSample := (0x1618030500b1588060201404c2e0a150343a160f0442a1c0f0703a091481c2e070782c1e0d078582e08140142a06070281c0c070502a, 24)
def k29Links : DagLinks := dagLookupLinks 0xa1428499104781 0x693c53184642b342a326931a30422032101a003f 7 3 12 3 1 5
def k29Data : Forest := fun i => decodeNode 3 15 0x12790c6132110422064406881f8 i
def k29Tags := dagTraceTags k29Mask 24 (dagTagBases k29Stock 0xfa082095f4516bbbae05f7df26a7ce255fd1 0x18000084f0416339a6c1b6dba6874c254f90 24) 6 k29Data
def k29States := dagTrace k29Mask k29Stock 6 k29Data
def k29MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k29Moves := dagMoves k29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29Autos : DagMovesOK k29Mask k29Goal 128 k29Moves := dagMovesOfCheck (by decide +kernel)
def k29Check := dagCheckNode k29Mask k29Goal k29Chart (dagKnownCloses k29Goal k29Cuts) 7 k29States k29Moves k29Links k29Sample k29Tags
def k29RootAt (token : Nat) : Bool :=
  let s := rootState k29Stock 6 token
  !dagAllowedRoot k29Witnesses s.2.1 || dagLocal k29Mask k29Goal k29Chart (dagKnownCloses k29Goal k29Cuts) s ||
  dagRef 7 k29States k29Moves k29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29RootAll : treeBlock 0 64 k29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29Blk_0 : treeBlock 0 7 k29Check = true := by decide +kernel
theorem k29Roots : dagCheckRoots k29Mask k29Goal k29Chart (dagKnownCloses k29Goal k29Cuts) k29Witnesses (dagRef 7 k29States k29Moves k29Links 0) k29Stock 6 = true := k29RootAll
theorem k29Known : Known k29Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29Lower : Lower k29Mask k29Stock k29Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k29Autos _ _ _ k29Known _ k29Roots k29Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k29Fact : Bound := (k29Mask, k29Stock, 7, k29Goal)

def k30Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def k30Goal : Word := 0xf0f0f0f0f0f00000e000c0008000000
def k30Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def k30Witnesses := unpackWitnesses k30Stock [13850, 275993, 538131, 800267, 1070090, 1351696]
def k30Cuts : List Bound := [k18Fact, k7Fact, k9Fact, k10Fact, k24Fact, k1Fact, k3Fact]
def k30Chart : Option RowChart := some ⟨[27, 57, 43, 42, 58, 80, 81, 82, 83, 88, 89, 90, 25, 26, 41, 56, 34, 35, 40, 11, 49, 50, 51, 19], rfl⟩
def k30Sample : DagSample := (0x994c343a2094462391c0e824520c8e48050118ac522b08944162b148e4442a140a8703908140142a0586c261b0c86c341b, 22)
def k30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def k30Data : Forest := fun i => decodeNode 1 2 0x0 i
def k30Tags := dagTraceTags k30Mask 22 (dagTagBases k30Stock 0xa520816b7d0ff29bd6b7dfccd67ecbe4f 0x210000633c0de219d296dbc49476cbe0e 22) 7 k30Data
def k30States := dagTrace k30Mask k30Stock 7 k30Data
def k30MoveCert : List (DagMoveRecord 128) := []
def k30Moves := dagMoves k30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30Autos : DagMovesOK k30Mask k30Goal 128 k30Moves := dagMovesOfCheck (by decide +kernel)
def k30Check := dagCheckNode k30Mask k30Goal k30Chart (dagKnownCloses k30Goal k30Cuts) 0 k30States k30Moves k30Links k30Sample k30Tags
def k30RootAt (token : Nat) : Bool :=
  let s := rootState k30Stock 7 token
  !dagAllowedRoot k30Witnesses s.2.1 || dagLocal k30Mask k30Goal k30Chart (dagKnownCloses k30Goal k30Cuts) s ||
  dagRef 0 k30States k30Moves k30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30RootAll : treeBlock 0 64 k30RootAt = true := by decide +kernel
theorem k30Blk_0 : treeBlock 0 0 k30Check = true := rfl
theorem k30Roots : dagCheckRoots k30Mask k30Goal k30Chart (dagKnownCloses k30Goal k30Cuts) k30Witnesses (dagRef 0 k30States k30Moves k30Links 0) k30Stock 7 = true := k30RootAll
theorem k30Known : Known k30Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) k3Lower) k1Lower) k24Lower) k10Lower) k9Lower) k7Lower) k18Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30Lower : Lower k30Mask k30Stock k30Goal 8 := by
  apply lowerDag (width := 128) _ _ _ _ k30Autos _ _ _ k30Known _ k30Roots k30Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [k30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def k30Fact : Bound := (k30Mask, k30Stock, 8, k30Goal)

def k31Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def k31Goal : Word := 0xaaaaaaaaaaaa0000aa00a800a8000000
def k31Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def k31Witnesses := unpackWitnesses k31Stock [13849, 277017, 538131, 800267, 1070603, 1352209]
def k31Cuts : List Bound := []
def k31Chart : Option RowChart := some ⟨[27, 29, 43, 45, 57, 47, 31, 81, 83, 85, 87, 89, 25, 41, 15, 19, 21, 23, 11, 35, 37, 39, 13, 49], rfl⟩
def k31Sample : DagSample := (0x6239258ac32510b95c3239148e4462b0a9541e2f0787c2e1f0994c1a2d068742a1d148b4522b08944162b0586c261b0c874321b, 23)
def k31Links : DagLinks := dagLookupLinks 0x119 0xa03f 3 1 6 2 1 3
def k31Data : Forest := fun i => decodeNode 1 7 0x10fe i
def k31Tags := dagTraceTags k31Mask 23 (dagTagBases k31Stock 0xc44106744d0bd765f9ddf7c47bc129785d 0x1000004300c0b9324ed99b6c47b8029781c 23) 6 k31Data
def k31States := dagTrace k31Mask k31Stock 6 k31Data
def k31MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def k31Moves := dagMoves k31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31Autos : DagMovesOK k31Mask k31Goal 128 k31Moves := dagMovesOfCheck (by decide +kernel)
def k31Check := dagCheckNode k31Mask k31Goal k31Chart (dagKnownCloses k31Goal k31Cuts) 2 k31States k31Moves k31Links k31Sample k31Tags
def k31RootAt (token : Nat) : Bool :=
  let s := rootState k31Stock 6 token
  !dagAllowedRoot k31Witnesses s.2.1 || dagLocal k31Mask k31Goal k31Chart (dagKnownCloses k31Goal k31Cuts) s ||
  dagRef 2 k31States k31Moves k31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31RootAll : treeBlock 0 64 k31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31Blk_0 : treeBlock 0 2 k31Check = true := by decide +kernel
theorem k31Roots : dagCheckRoots k31Mask k31Goal k31Chart (dagKnownCloses k31Goal k31Cuts) k31Witnesses (dagRef 2 k31States k31Moves k31Links 0) k31Stock 6 = true := k31RootAll
theorem k31Known : Known k31Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31Lower : Lower k31Mask k31Stock k31Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k31Autos _ _ _ k31Known _ k31Roots k31Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k31Fact : Bound := (k31Mask, k31Stock, 7, k31Goal)

def k32Mask : Word := 0xffffffff00000000ffffffff00000000
def k32Goal : Word := 0xffffffff00000000fe00ec0000000000
def k32Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def k32Witnesses := unpackWitnesses k32Stock [23084, 283688, 547369, 807970, 1077801, 1359904]
def k32Cuts : List Bound := []
def k32Chart : Option RowChart := some ⟨[45, 57, 60, 46, 43, 58, 42, 59, 47, 61, 62, 63, 41, 44, 56, 38, 39, 40, 34, 35, 49, 50, 51, 52], rfl⟩
def k32Sample : DagSample := (0x60601418048601198c4c2e1c0e84462128b4582e10984583c118ac703c148ac7039101805239110a8522d140a8582d, 21)
def k32Links : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 1 3
def k32Data : Forest := fun i => decodeNode 1 7 0x7e i
def k32Tags := dagTraceTags k32Mask 21 (dagTagBases k32Stock 0x3c9040085500dbef84d4147a51422ad5 0x10814044aeb94d0046841022a94 21) 6 k32Data
def k32States := dagTrace k32Mask k32Stock 6 k32Data
def k32MoveCert : List (DagMoveRecord 128) := []
def k32Moves := dagMoves k32MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32Autos : DagMovesOK k32Mask k32Goal 128 k32Moves := dagMovesOfCheck (by decide +kernel)
def k32Check := dagCheckNode k32Mask k32Goal k32Chart (dagKnownCloses k32Goal k32Cuts) 1 k32States k32Moves k32Links k32Sample k32Tags
def k32RootAt (token : Nat) : Bool :=
  let s := rootState k32Stock 6 token
  !dagAllowedRoot k32Witnesses s.2.1 || dagLocal k32Mask k32Goal k32Chart (dagKnownCloses k32Goal k32Cuts) s ||
  dagRef 1 k32States k32Moves k32Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32RootAll : treeBlock 0 64 k32RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32Blk_0 : treeBlock 0 1 k32Check = true := by decide +kernel
theorem k32Roots : dagCheckRoots k32Mask k32Goal k32Chart (dagKnownCloses k32Goal k32Cuts) k32Witnesses (dagRef 1 k32States k32Moves k32Links 0) k32Stock 6 = true := k32RootAll
theorem k32Known : Known k32Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32Lower : Lower k32Mask k32Stock k32Goal 7 := by
  apply lowerDag (width := 128) _ _ _ _ k32Autos _ _ _ k32Known _ k32Roots k32Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k32Fact : Bound := (k32Mask, k32Stock, 7, k32Goal)

def k33Mask : Word := 0xcccccccccccccccccccccccccccccccc
def k33Goal : Word := 0xcccccccccccc0000cc00cc00c8000000
def k33Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def k33Witnesses := unpackWitnesses k33Stock [13850, 277530, 538131, 800267, 1070090, 1352722]
def k33Cuts : List Bound := []
def k33Chart : Option RowChart := some ⟨[27, 30, 31, 42, 43, 46, 47, 58, 82, 83, 86, 87, 26, 14, 15, 19, 22, 23, 11, 34, 35, 38, 39, 50], rfl⟩
def k33Sample : DagSample := (0xd0a834520b95c1e2f21148442a0b1581c2e0787c2e1f0994c162b070782c1e09148142a0586c261b0d078341b, 20)
def k33Links : DagLinks := dagLookupLinks 0x119 0xa03f 3 1 6 2 1 3
def k33Data : Forest := fun i => decodeNode 1 7 0x10fe i
def k33Tags := dagTraceTags k33Mask 20 (dagTagBases k33Stock 0x6a220951106aeef95ddf33cc230f0d 0x800004000e2667d199b33cc030f0c 20) 5 k33Data
def k33States := dagTrace k33Mask k33Stock 5 k33Data
def k33MoveCert : List (DagMoveRecord 128) := []
def k33Moves := dagMoves k33MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33Autos : DagMovesOK k33Mask k33Goal 128 k33Moves := dagMovesOfCheck (by decide +kernel)
def k33Check := dagCheckNode k33Mask k33Goal k33Chart (dagKnownCloses k33Goal k33Cuts) 2 k33States k33Moves k33Links k33Sample k33Tags
def k33RootAt (token : Nat) : Bool :=
  let s := rootState k33Stock 5 token
  !dagAllowedRoot k33Witnesses s.2.1 || dagLocal k33Mask k33Goal k33Chart (dagKnownCloses k33Goal k33Cuts) s ||
  dagRef 2 k33States k33Moves k33Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33RootAll : treeBlock 0 64 k33RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33Blk_0 : treeBlock 0 2 k33Check = true := by decide +kernel
theorem k33Roots : dagCheckRoots k33Mask k33Goal k33Chart (dagKnownCloses k33Goal k33Cuts) k33Witnesses (dagRef 2 k33States k33Moves k33Links 0) k33Stock 5 = true := k33RootAll
theorem k33Known : Known k33Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33Lower : Lower k33Mask k33Stock k33Goal 6 := by
  apply lowerDag (width := 128) _ _ _ _ k33Autos _ _ _ k33Known _ k33Roots k33Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def k33Fact : Bound := (k33Mask, k33Stock, 6, k33Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffffffff0000fe00ec00f8000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [13850, 275993, 538648, 800275, 1062411, 1332234, 1613840]
def f7Cuts : List Bound := [k25Fact, k26Fact, k27Fact, k28Fact, k29Fact, k30Fact, k31Fact, k5Fact, k6Fact, k32Fact, k7Fact, k0Fact, k8Fact, k9Fact, k1Fact, k10Fact, k2Fact, k11Fact, k12Fact, k33Fact, k13Fact, k3Fact, k14Fact, k15Fact, k4Fact]
def f7Chart : Option RowChart := some ⟨[27, 45, 57, 30, 42, 43, 28, 46, 29, 58, 60, 47, 25, 26, 41, 44, 56, 20, 21, 22, 23, 24, 11, 13], rfl⟩
def f7Sample : DagSample := (0x86500d1485868161802e1e0d160345007870961b1a9c466710786c683c0c96432510d07030580c14068741a1c0886420984123905078121b211806472131984c62160701c1c119889a2d070a848642214062710c8704860209802e570b94c162a0506c301b22150342a181c0703c211881e2d1118884521c0a8343a188e4582a0b15842610a9542a51109802a540a9408251110a8583c07878703a148a88060201404060148e43239128b428540a1402653070b81c1e0b078522d160b82452068b41a1d0a874341e148ac703908944162b06070281c0c874502a160b42050050a8161b0986c301c0c86c341b, 105)
def f7Links : DagLinks := dagLookupLinks 0x257c04af8095e832bc065760cae8195d012ba0257404ae8095d012ba0257404ae8095d012ba025720cadc295b032b60256c04ad8095b012b60256c04ad8095b012b60256c04ad8095b012b40a5660cacc0959812b30256604acc0959812b30256604acc0959812b30256604acc0959812b3025640cac80959012b2025620cabc2957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255e04abc0957812af0255c0cab41956812ad0255a04ab40956812ac0655804ab00956012ac0255804ab00956012ac0255804ab00956012ac0255804ab00956012ac0255804aac1955812ab0255604aac0955812ab0255604aac0955812ab0255604aac0955812ab0255604aac0955812ab0255604aac0955032aa025520caa40954812a9025500caa00954012a70654c0ca980952052a20a5420ca840950032a00253a1ca70194d8329b0253604a6c094d8129b0253604a6c094d8129b0253604a6c094d8129b0253604a6c094d032970e52e04a58194b012950652a04a54094a812940652804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012940252804a50094a012930652604a4c094981292065220ca440948812910252204a440948812910252204a440948812910252204a440948812910252204a440948812910252204a440948812910252204a440948812910252204a440948812910252204a401948012900252004a400948012900252004a400948012900251e0ca3c09478128f0251e04a3c09478128f0251e04a3c09478128f0251e04a3c09478128f0251e04a3c09478128f0251e04a3c09478128f0251e04a3c09478128f0251e04a3819468328d0251a04a3409468128d0251a04a3409468128d0251a04a3409468128d0251a04a2c29458128b025140ca2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a2809450128a0251404a280945012890650c1ca180942832840650804a04393e8927a0e4ee1c9d429390726c1a4be6c978192c0d258024b00492cd925812480e4900492009240124802490049200923832450a4880c90049200124002480048fc191f8123e0647c048dc791b812370246e048dc091b812370246c0c8d8091b012360246c048d8091a832330a4640c8c419178522e0645c048b809170122e024542489069108721f0a43e04870390e0121c0243804870090e0121c0243804870090e0121c0243804870090e0121c0243804870090e0121c0243804870090e0121c0243804870090e012190e43204854490a812150242a04854090a812150242a04854090a812150242a04854090a812150242a04854090a81215024280c8500909832110a4220483c29078120d0a41a0483409068120d0241a0483409068120d0241a0483409058520a064140482809050120a02414048280905012070e40e0481c0903812060640a0c8083900831ff0a3fc0c7f418fe811fc063f60c7d078fa011f4023e4147bc38f7811ec0e3d8047b008f6011ec023d8047b008f6011ec023d8047a438f4031e8023ce0c79c08f3811e7023ce0479c08f3811e7023ce0479c08f3811e7023c62478818ef871df023b81c77008ee011dc023b80477008ee011db063b60476c08ed811db023b60476818ea8b1d5023aa0475018e9831d2063a20c73c28e5891cb023940c71c38e3811c60638c0471418e2811c50238a0471408e2811c5023880c70c18e1031c1063800c6fc18df031bc0a3760c6ec08dd031b9063700c6d828da831b40635a3c6b408d6031aa0a3520c6a408d4811a902352046a408d3851a60634a0c69018d1831a3023460468c08d1811a3023460468c08d1031a2023401467438cd07199063320466408c81318e0a3122c61838bf8f17b122e44c5a888b28b15d222b41c56808ad011570e2a81c55008aa0114d1e2980c52c18a5031470e28c0c51808a00d13d0e2780c4f0089d831390a272044d448998513206264044c80899011320225c244b028960112c02258044b008960112c02258044b008958312b02252144983893011250624a04478788f0111c0a23414458488a05114022260c44c0889811100e2182443008858310b0220644404287f070fd061fa043ec287c070f8021f0043e0087c010f8021ea1c3d4087a810f5021ea043d4087a810f5021ea043d4087a810f5021ea043d4087a030f4021e8043d0087a010f4021e8043d0087a010f4021e8043d0087a010f4021e8043d0087a010f4021e8043d0087a010f4021e8043cc1879030f2021e4043c80879010f2021e4043c41877850ed0a1da043b40876810ed021da043b40876810ed021da043b01876010eb061d6043ac0875810eb021d6043ac0875810eb021d6043ac0875810eb021d2143a408720b0e20a1c4043880871010e2021c4043880871010e2021c4043880871010e2021c4043880871010e1061be1437c086f030dd061b80c370086d830d6161ac04354186a810d4061a8043500869830d2061a4043480869010d2021a20c3440868810d1021a2043440868810cf0a19e043342866810cd0219a043340866810cd0219a043340866810cd0219a043340866810cc06198043243864810c902192043240864810c902192043240864810c9021920431c2863810c70218e0431c0863810c70218e043181862830c50218a043140862810c50218a043140862810c50218a043083861010c202184043080861010c20218404308085d8f0ba06174042dc385a070b402168042d0085a010b402168042d0085a010b402160242c00858010b002160042c00858010ad0e15a042b408538d0a70214e0429c0853810a70214e0429c0853810a70214e0429c0853810a70214e0429c0853810a31214604280384f8309f0213e0427c084e0709c0213804270084e0109c0213804270084e0109c021380426c184d03099061300c260084c010970612c0c258084b0108d2611a042340845850890a112042201844010870610a142140842810850210a04214084203084021080420438408107d120fa041f4083b8d0740e0e8041d0083887070060dc141b808370106e020dc041b808370106e020dc041b808370106e020dc041b808370106e020dc041b808368306d020da041b408368106d020da041b408368106d020da041b408358506b020d6041ac08358106b020d6041a8183483068060ce0c19c083303066020cc04198083301066020c814190083201063060c60418c083085061020c20417c282f8105e060bc04174182d0705a020b404160282c01058020b004160082c01058020ae0c14c482903052020a40413c38278104f0209e0413818258704b02096041242824030470608c0c11808228303e1e07a0c0f4081e030390e06c1c0d4181a8103406068040c8281901032020620c0c408188103102062040c408188102f0a05e040b038160102c02058040a43814030260a04c040980812830250204a0409408120302402048040900812010240204804090081183022060420c08408100301f0603e0407c080f8101f0203c0c078080f010162202c0404c380903011060220404018078300f0201c0c03418058500a060120c0240804030050e0080c010080183003020060400c0801810030200604008180083001020020400408008100102002040040800810010200204004080081001020000bffc17fe84ffb09ff213fe017fc00ff801ff003fe007fc00ff801ff003fe007fb82ff701fea13fd407fa80ff405fe803fd007fa00ff305fe603fcc07f980ff301fe603fcc07f980ff301fe603fcc07f980ff301fe603fcc07f980ff301fe603fc817f900ff201fe20bfc407f802ff001fe003fc007f800fee09fdc03fb807f682fec05fd023f9c17f302fe601fcc03f9417f280fe015fbc13f7417ee80fdd01fba03f6c27ed80fdb01fb603f6c07ed80fdb01fb603f6817ed00fda01fb403f6807ed00fda01fb403f6417ec80fd901fb203f6017eb82fd509fa80bf5007e886fcf09f9a13f2c27e502fc809f8c13f1807df10fbd05f780bef007de00fbb05f7603eec07dd80fbb01f7603ee817dd00fba01f7013ed437da80fb501f6613ec817d882fb005f5c13eac37d580fab01f5603eac07d580fab01f5603eac07d502faa01f520bea407d480fa901f5203ea407d480fa901f5203ea407d480fa901f5203ea407d480fa709f4e03e9c07d380fa701f4e03e9c07d380fa701f4e03e9427d280fa501f480be9007d200fa401f4803e9007d182fa301f4603e8c07d180fa301f4603e8c07d102f9f0df3e03e7c07cf02f9e01f3c03e7807cf00f9e01f3c03e7417ce80f9d01f3a03e7017cd04f9a01f3403e6417cc02f9801f2c13e5807cb00f9601f2c03e5807cb00f9601f2a0be5407ca80f9405f2803e4437c880f9101f2203e4407c880f9005f2003e4007c800f9001f2003e4007c800f9001f2003e4007c782f8e05f1a0be3407c680f8c05f160be2c07c580f8b01f1603e2c07c502f8a01f120be2407c480f8901f1203e2407c480f8901f1203e2407c384f840df0803e0c17c102f8201f020be0407c002f8001efc13df417bd84f7615eec03dd807ba82f7405ee803dd007b982f7205ee013dc007b800f7001ede0bdb817b700f6d05ed613da817b482f6805ece0bd9817b300f6601ecc03d9417b202f6305ec213d8407b080f6101ec203d8407b080f6101ec00bd8007af04f5d05eba03d6c27ab88f5701eae03d5c07a712f4d05e941bd2027a18af400de7e0bcf4279d06f3a01e720bce4079c80f3901e7203ce4079c80f3901e700bce0079c00f3801e7003cdc179b80f3701e6e03cdc079b02f3505e6a03cd0179904f3201e6403cc8079900f3201e6403cc8079900f3201e6403cc8079900f3201e6403cc8079882f3005e6003cc0079704f2d05e5a03cac279580f2b01e5603cac079580f2b01e5603cac079580f280de5003ca0079400f2801e4a1bc90179104f1f0de3e03c6c47871af0d05e1613c28178404f0801e1003c20078400f0801e1003c20078208f0401e0803c10078200f0401e0803c04378080f0101df633bec077d80efb01df603bec077d80ef909df203be0177c00ef801dea1bbd4077a80ef20dde403bc0277800ef001dda1bbb4077680eea0ddd403ba8077500eea01dd403ba4177480ee805dd003ba0077400ee609dc61bb80377000ee001dbc13b70276d04eda01db403b68076c82ed901db203b64076c80ed901db203b64076c80ed901db203b64076c80ed901db00bb60076c00ed705dae03b54276a80ed501daa03b54076a80ed501da41bb48076900ecc19d9803b28276500eca01d8833b10076086ec101d8203af4475d84ebb01d7603aec075d80eb909d7203ae4075b06eb601d6813ad0075a00eb401d6803ac4375880eb101d6203ac4075880eb101d6203ac4075880eb101d6203ac4075880eb101d6203ac4075880eb101d5a23ab4075290ea501d480ba74774b0ee930dd1a33a20574382e7f21cc6e3974672916e4e11c922b8ece7169ce2425c480387c570e06e1c01c2843850070220e0305be09b7b436f602de619bc61b77076ed82dd615ba22b72096e400db93db6a236d016d808dac11b4e2b69c06cd1ad9905b2c1b64c36c026d7629ac0b34f6369b0ed2545a3e3346076890cd01459f6333a916720ccdf159ac4b334966680cca0d990133104659a2cb30195e232a8564d20c92219124b2087637a6c6a158ce1b184662c12c511d87c9b0c8c61882c29218482b078660b8ec121581833020460208bf0517dc12fb025eda2bd51979652f2035dd1cbb22175e1ae9895caa2b7d616ec3adb0a5b486b63196be22d3915a40cb402167432cc8859510b231d63a32c44c5850eafb3d5e83ab91056f8aade055ba0ab35056488ac60d58a0aab5855488aa80555002a8c554e8ca9b0953602a58554908a910550a62a08353e0ca7c014f21a9e0153618a6a094ce1a990353086a5e0d4b61a94c85268ca4815478628e8251b86a311945a22865450c80a0e2d4181281865000c9f7253ee027b0b4f5829e2253c40277064e9149d10539e1272854e4829c805388226f864da149af1534e4269424d1849a00d3266a64424c60a9890d3082a5f864b81c9691d2c82a558e4aa049453d2802a4e0848fb29162521a4a3fce475a88cd7917c7a2bcf4550a8a419128822308442108714d0d04a184742a1a84e19090321104421048333d0601a0b824160481c410302204c54068c80814ff279fd833f39e7e118fb049f4473df267b818f6c11eb883d5087a418f4609e8423d00279d0cf2651e4033c70478c08ef491de023bb8277604eca89d8c23b10275d14eb419d6413ab847483ce8a19d08339f0873914e6c19cacb3928c72014e1c91c3413848870414e0411bc51377066e038db629b64236b846cf20d9c09af9035c8a6ac34d4a39a80534f8269b10d2c29a4c33488468044cfe099c0f3378265958cae1194073278264d08c7c798c8c3149261c34c3411801a2ff045ed44bc45976c72ec845d804b8c9170c32df885ba14b701169532d18459c1cb321965832c78e58918b0e1161c02b73256b0cad40956cf2ab0a5530ca983952432a20a53a28a6a294c052970452e00a5c01479028c0c51410a1a3942c228406506089f0713d82279084ed149cc39384526f844da149ac2134452658c4c80c97c512bcf2540e4a80094e0929c02520648f5491a1121872430048600902291f0523c0846c308d02118c522f8845c0c8b21915c22222643a2883ed9044e1fe2a3d98c7a048ef531d6a03a61c72c80e4841c396382146f830da141b2863554069848d2041a30434210648f0c15f16f4e2a8d84f76895a511a44216783dd4075980d9c619f502ef405a0f0a92c13280225003d1e06c380a7c4107201bd4026c402894003380001 0x47600411d863c47580411d63184750d211d494847480411d204c47418911ce01047380411cc02447318931c634047181011ca0104720cc11c604047100711c203447000a11be01046f0d511ba32846e25511b634846d99611b401046cb1511b0c5446b99391ac34e46a81391ac33046a8cc11a40584690d391a804e46981091a801046980411a40584688ca11a0c48468315119e04c467807119c01c46724f119a328466007119833239e0c5119692c4650098e7600839c8020e70008464a4b119002639b8021193254c5aa52116a6484598d21191254c5a192116834846130e117633239b0c5118e05445d009118d2504628128e6a008c5ea4c117a63045c8cc318802846200711860104614943150f4445430e311494ebffa4b111464e3ff9880fa234e39a0c5118204ec6000a518001d45f804517c030453b0e117a92c45e189affc62045c0098e6600845dc94314cf4445330e117494e45ca4b311264ec5c189affa6204448d391703263fe8c5116e04e45b002116a92c45a0098e62008459002116692c45880211600084594951162948c5819211603484570c5115f2504574943146f44451b0e311064ebfd988111034e3fd8c5115a0483b4004115831c455804115833445580d315401c4550041154034454bd2314ac48452a521148648454bd11150c3845398c8ff46204530cc8e5e314c52bd10ff26203970c5114af443968c51148f443fc1881146314bfb3d10fecc38395a4b1144058c50810114203445000a113e02844f992113c34044e8ca113cf443950c5113af4444e0c51136f4444d24b113292c44d250113234044c010112c33444ba4f912cc3844a98cd128620400013110ec38bfa98811260584490161120060448807910c92cc390cad120327bf98c5111e02b447004d11a00844630e110a620442188110204d4458021104f44bf924b0e4e620445188111201a3930020e4a0084440021104f44bfa24b0e48620443813510c35444298d110833444180d1105250bf8a4b0e4662044080d0f4e02644030e10fe92c43f0d350fa3143d300990fec5443f31210fac5443d8ca10f8632c388cd90f692c43d0cad0f232743c0c510ee06043b30e10ee633bf798810eac384383d510c865443b0d510ea01c43199210e834843101510c2348439bd810e406043001210be33c43880710e06404383d510d6054437c9830d40484373d6b0d865ac1d18c90d835a41d0d28f8005a43680f90bc33c43631210ba04842e01210d664243380a50d4f5443480710d063c43399510ca01e43324f90ca35a4323d12fdc92c4240c510c6f44bf624b108e31442981650c9250431bd110be94ebf6a4b10bc64e41c18f900862042b8d3908c3144313157076632430c9410c094b42fa4b10a402b422802307263242e8d690a805a42f24b10ba32b42e0c9efd631442780ad09601342200210a6c5942db15509c03642500790b525042ca53d0b094b42ba4b10ac34f42a8d2d0a832bc1f0c9efd4314429bd690a465a42898f90a063c4278d6906e34a427016909201e426a4f909864a4258d6909405a4248109091250423bd1108cc38422993afd26204220d3906c33e4018c5106431c4130045048010418a5010466284218ca106094041118a1084328421c941084f4441fa53afd092c41e0d38f7e04e38e80210823404108c71080334417196104031c41f807103e01041d996907264e41a8d6906632841f016907a01041418a103631c41e007107603c41c0d21074f5441c80f1070c38bf3988106e03741b002105c9583df0d6106a03c41a3d12fcc92c40798a8e3831441a3d10e3631441980f1062f44415a4b1060f4441524b0e343144190cd10632504183d1105c94e414a4b105064e3de8d38e32314417c94105c92c416a4f105803c415c941054f44414b0e104e64e41424b104e3144130d01046f44412a4b101c32a4113d12fc892c40e988101a32a41200d10472504113d1104094ebf2a4b0f7c64e40e188103634e4060ca9016058405007104325041024b103e04e40f0cf103af4440e30e103692c4058d3503431440ca4b103002638b002101231c40b8d3102c34e40a8d2102ef5440b00f102ac38bf8188101002540a24f1026c484080d21026f4440924b10043144088098e2a0084083d110023144070c7101e64c4068c7101831c4058041014010407bd1101d250406bd11018c38405993901434ebb80045012c48404315100e04040318a100cf44402988300af44402b0e100864840230e2fc66204018c5100493c4008cf100004c4000d30fed250befb0e0e2692c3fd30e0ffe92c3ff1898fc46203fe8c98e243143fe0098ff2c383fc30e0fc26203fd8c50feec38bf01880e223143fd3120ff29483fc1920fee3483fb4940fbec3838824b0fed2503f8b138fbcc383dc2538e1e92c3ee9938fe8f443f930e0e1c6203fa8134fe92503f8b0e0e1a6203f98d50fe52503f8b0e0e186203f80cf0fdc6483f69920fde3543f618f0fd63303f74940fdaf443f630e0fd664e3f398c8fc66203f50d38fd23143ee0138fca6283f400a0fcc94c3f218a0fce33c3f330e0fcaf443f230e0fc663cbefc940fbef44385a4b0fc49483f09922fc03483f00120fbf2503ef3d10f6c94e38524b0fb464ebed8d38fbac383ed9880e123143eeb0e0fb46203840c50fb80303edb0e0fb492c3ec8cf2fb06343ec0cd0f480323eb8150faec553eb3d50fad260be7bd10f9ec38be730e0faa329bea8104faaf55bde0d08fa69483ea3d10fa72503e91924fa2620be80ca0fa00283a08130f9af44bdd24b0f726203e78134f9c3543e6c942f7092c3dc1880f969553e630e0f949493e4a4b0f96f553e53d50f92c543e40ca0f9092c3e1a554f8ef443e3250cf8a93f3e124b0f88343be08caef6e3143e1c980f84f54be0c980f82c603e03120f7c3583de8ca0f7e0103df24b0f7a92c3ddb120f780403ddbd58f74f443dcb0e0f752503dc30e2f6c6203dcc940f70c383db1880f6ec54bdb30e0f6c92c3d93150f6a92c3da0cd0f68f443d8b120f66f543d9bd10f652503d94940f62f443d82538f5c64e3d61880f5434e3cf0cf8e8a3143d8bd10f566203a20c50f60c383d78d20f5ef443d718f0f5cc383ce80c8f5a0483ce00c8f5a63c3d62520f5693c3d63d10f56c383cd8cc8f5463c3d530e0f4634a3d10d28f4204a3cb8160f403483c480a0f5234a3c400a0f2c04e3c38070f5094a3c30070f4ec553d33150f4a01c3d28d38f0801e3c18070f492603d1b150f449543ca8d30f420283d02560f3e3283ca0160f040283c0807af266403cf2520f3cf443ce0d0cf363143cc010cefa0083cebd50f3863c3cd98f0f346403cc8d02f000123cc18f0f2a33c3cbbd20f2c31c3ca0120f2633c3cab0e0f286333c99882f243343c90ca2f223343c80ca0f1a058bc78072f1c328bc58070f16010bc69960f1a3583c94940f22f443c830e0f1e64e3c71880f1a34e3c60c50f1604e3c50160f14948bb00cc0f0404a3c30d68f0605a3c49938f1064c3c38c70f0c3423c080f8f0a9543b48042ebe3243c23d54f063423c124f8f0235a3c00168efe6283bf24c0efa63c3be00f0ef034a3b40078ef69483b80ca0edc0323bd3d10ef2c383b680c8ef2f543bc0d00ed80323bbb120eec01c3bb0d08eeac483babd10ee892c3b998a0ee4c3cbb93d10ee4c383b8a4b0ed6032bb28ca0ecc01c3b28ca0ee0c493b20070ede34a3b7b154edcf553b6bd50ed865a3b58d68ed405a3b58cf8ed201c3b50cf8ed201c3b40100ecc01c3b28ca0ece93e3b20072ecaf443b330fcecac38bb20cc8ec803e3ad9900eb46403ab0d60ec69553b10130eba0283a88ca0eb801c3a70ca0e9a3343b00c70ebe31c3a58cd0e943343a480a0eac9583b00d20ec2f543af8d20ec0c383af9880ebcc553aebd28eb835a3ae0cd8eb6f443aa24b0eb4f443a9a4b0e9631d3a18c50eb72503ad3d10eac94e3a924b0ea264e3a70d38e9a33e3a50c74e843143acb154eb12503aba52ceac92c3aabd28ea035a3aa4940ea6f443a930e0e9e64e3a60cf8ea292c3a80cace9e3143a724b0e9ac383a61880e96f443a530e0e9233e3a418a0e8e31c3a30d60e8234c3a2a520e8893c3a2bd10e88c383a198d0e846343a1bd10e84c383a08d32e82c383a0a4b0e8095839f98a0e7c32839b3150e7a95439e0150e7695439ba550e7465439c8162e7002839c0070e6f254b989920e623483980120e6d250b97bd10e5ec3839aa538e6892cb93193ae66626b891880e4c34e3998c98e243143838138e64026398a522e5cf44396b0e0e60948b963d10e58c38397b120e5c9483969920e58348395c942e26c3838824b0e57250b91b13ae1ec38391a538e1e92c3829938e540343948070e50034393bd10e48c38b871880e4f250391b0e2e1862039318f0e4a33c3924940e46c38b869880e443583908d00e4001038f8d20e3c34838fbd10e3cc3838e1930e3463438c0c70e3263438b8c70e3a01c38e3d10e36c3838d3d10e32c3838c3d10e2ec3838b2520e2a93c38a0c72e28f4438a30e0e272503883d10e1692c389c940e1ef44386a53ae1492c3811938e1234e3892520e220483884940e1ef443862538e1492c3809938e1034e3874940e1ac3838624b0e17250b853d10e14c383801938e12c3838424b0e0e63c3830cf0e0ac38b811880e023143820d00e0601038130e0e0292c3800c52d4f250275988049431437f807ad8125037f3d10d7cc3837e99069e662037e0d049d431412480227ba34ab534940d7af44a7924b09d06201958c78df602a37d0078de0c54b71a550dc665436d0d54dae3541240c50df205437c2550dee0541238020de6954b731950dcc3543708154dbc054123002048a31437b0162dea02837a8070de80101220020de725437924b2dca6483728d20dc004936e8120de20261218020de1250b5dbd10da4c3f35db0e0dde94f3772538dda92d37624b2c9e64eb7598aedd4626a731880c9e34e3758cacdd43262af8c7c9cc314234013c88c04e9eb80fc7ae03337480acdd0027373809a65401f195004c5040091210020dcd254372a520dc864836f8124db80481208020dc7250b5d3d10da2c3f35cb0e2c9c64ea729880dc434e222813a7ac03f1ea80cc480008370d580dc0c54b6fa550dbe65436f4950dba948b6e1920db834836d8020db555cb5c4940da0f4b35c3d12c9a95aa7224b0c9a65a27218808ce35a9940ca865031e36c816adb002a36c0078daf250b5bbd10d9ec3f35bb0e2c9864ea719880c9834e2af0c7c9c631436b013cdaa04eb6a007cda80133698022d6d55c35b4940d9af44b6425069c292c36419049c26201b48cf447a3143692552da26543688d50da00553678150d98c3826f8c504780083675572d68f4435a30e2ce6659a6f1880ce635926f0c50476008366d572d3d250b663d38d98f4d34f3d12c9095aa6ea4b0c9065a26e988088435a11d0c50d9605ab650124d9403db6480a8d9201e3628cc0d9155cb59c940ce6f5a2e3bd28d8ef442b6b0f4d64c38b239968aba641a6e1880ce435a2f00d28af43322ae0c78a383142208168d8c01f19380444720083629900d883283618040d84030b58c9426e2f4a1b8b0f4d62c389ea01287a80323610d02d820283608072d4b55c35b4958af294926da4b07a464911c1880d5a32a3603d80d7925835ac952d2e35434b8120d7e01035f3d56d48f4426c9880d7a35511b8c50d78f4435db120d7494835c99209b062035c0d24d6e34811b0c50d5801e35b5570d6b25035a3d68d3cf44b252568d66941a7024b0c8665a35919049ae62021f0d68d623411b40cf446a3143580106d46f443380d649ac31411a0020d5ef54200b1269e26201e980cc466008b4bc9409aa6201190c50d5c01eb50c940ab63292ad0c749a83141188020d5b55cb514940d58f4eb2d256a9e092c3381968d5664a2ad98a8cde35a2ef8d288f031421e81684600083551922d412503548d2a7b804ab4fc9409a66203540078d4b25134ec942b38c4fa77b0e0c3094f2eea52cab293728da4b49a292ca05193e7b464b99718dc64c62b15d189c5026211179880d3234f3450cacd0031f353d570d48f44acca5669d292c30b99649a0620a038d64d4c3551170c50d30059352d570d4925ab22b16ab1cc4dabc31269b4c3831ea568c2a94d2ee252499e92c21c196a7f864d9e8992445a62034b0d34d263493518168d4403635080a8d4001e34f8068d3c01234ec942cd8c4fb1e313aa34c39a6730e0cd894f31e2538ab093729424cca3492d26724b08c464f21b993a64a63795c98cc64a62b15c989c5006211161880d3434f3478cdcd1c3333448cacd0a32733f8c7ccfa31bb4d013ed12037b4280ced1e02bb47009ecfe01fb3e806cd3801334d803cd30f5934d3d10cd665926698808c23591158c50d2804234cd570d3125a34bc940d2cf44b2c256ab3694da7724b0c7465a30a193499862021a8d6a81234d34a8d2445431434a0168d2403e3430078d27250265a4b04526203490d38d2202a3480078d1f250acdb138aae6352ab18a49946209968cd4450314347494099292c1139880d1a04e34600a8d1601e3455570d13250b2bb16a9dac38335a568c2894e3442528aae93627ea4b0cd465a2ed9928a3262021a0d686483293438c9444c3143430138d0b2501129880d0804e34180d0d0401e3408070d0155c33fc942cacc5aa7630e0c7295a26424b08c265aa049938cfc64a99698d864862a12918808c035a9ec8d2864632a13f8c50cf800e33ec94098e92c13f1880cf831e33d8138cf402a3373d1298a92c2c49908a8a62a33c80f8cf0c40336b0e0cee64133b1902c26637aec18ce9846202a20c78cea0402ccbd64cd8f44aa9a56698292c2c41908a8662a18a0d645e031d1110c50ce2f4433a18d6988620339b190ce4334338bd80ae263c3380190cde01c3375570c2ef59336bd54cd8f442a9a56698692c3031908ba263e2a118a8a266201890d64cd23551778c745603191108c50cd60593350074cd2f44a6024b0cd002a33380a0caac59320b0e0c6e659a5f1880ccc03232cbd10c96c3f32330e4c80c38abb18fec24637aeb98cea30621a5e988279c33f1de8cce56e31b1100c50cca04d33200cccc601b3312554c7e92cb088caccc2327a5d0c50cc005532f815043e00832f24d0c7c92c31a8d64cba33532e0cd2c2032baeb0c9e97231432d80d0c94c3d31eb0e2aea63da5b988279633d10f0c50cb401e32cc940ca6c4f322b0e4c78c3831a193ec1c637aea98cea2e621a5b1880c5a34f1f50cdc7783339900c7e56c31b13d0c5443a31432c00dccae01f32b004ccab25032a3154ca6c38329015443800832230e0ca2329a5e0c50ca0f5432798f0c9c33c32680f4c9803c10d8020c9755c3253d10c86c38324a568c9092c3238ca69703141b380944340083235570c8af443223158c86c3e1dd8cc44323143210168c832513204940c7ec4f31f312cc7ac3931e30e0c6464fac618de9766203158d3cc5034b9fd0cde79a3339908c7c4f231510c0c50c7604f31d00dcc7201331c5570c6f25031b3154c6ac4931a30e0c6695531924b2ba8326a8b0c50c62055315013442e0083180040c5ec553173150c5ac383162554c5692c3150d34c523141dc0098c50c38b0698de96a6203138078c4c01c30f3d54c30f44a5524b0bf03552f78d50424314312b154c2ec38b0518dcc48633a541880c460541088020c2cf44a5324b042031431100a8c4201030ebd24c2af44a52a4b0bee3492f70d2041e3143104980c146652fb0124bda0483061954c3e6353018154c0005430f5570c3b25030cbd10c38c5a200b128c36c38307996aae664b30d18d694e6203038d68b9e34a2c20d04b0c3352890c5084e05a9e3812e63801f95a006c41c0082fa8154bd805430cbd50bd635430c5570c2f25a30b4940c2af44307256aaa094da54a4b0c0c65a2e718f8a226202130d6862034d2ff8d28be83492f50d2041a31430a0134c14c65309b186c0a636ae818c8bd20489578064c2555c308a56cc20957307a4f4c1c92c306815cbe603d2f400f076c0271060020c18f553059908bfc054b055598c14f66b04bd58c12f553043d52c0a666ae698c8c0a3662e68d2884a0662fe8158bce054afe80fabce03c303a4f4c0c92c3028cacc08327a520c50be403d2f300f0416008301bd54c0404230080a8c00c492ffb0e0bfc6492fe98dcbf8633a519880bf60372fd007cbf20082fc5570bef2502fb3d6cbeaf4b2fa3d10be695aa5124b0be465a2e61928a2062022e8d687ca34298d0ca85d231e2f88168be002a1758078bdf2502f73d10bdac4f2f630fcbd6c392f530e0bd264f2f4193aae463f2f398deba4633a8a98869426202f30d38b9633e2c18cdca7c31f2878c50bca04f2f20138bc60372f1007e6940132f08020bbb250a4fb0e0a7a9362e29930b7e6362dc18d0b5231c2ee494293ac3829e24d8b9064e2e21930b7c6362db98d0b5a31d2d40c7041031429d98a8b6c3282d38040bc06402e30d30b8e3402da8ca0b580112d30040b686342d28c70bbe0282ef0070bbb55c2ee4940baac5aa4f30e0ba295a2e72538a749362e51968b7a6362d998d084835a2d58c74b4831c1038c50bb60292ed0074bb201c2ec3d84a7266429c18a0b783642dd8ca0b460102ebd570bacc572eab0e0ba865a2e98d68b623582e10cd0b440102e81998b9a65a2e48d98b743282e90120b420102e8b0e0a726592e818de9386202e08cd0b7231e2d70c70b3c0102e7b124b9cc382e698de9366202e60124b960481da80cc40c0082e530e0b786592d89960b92637a4d1880a6e31e2118160b912502e3bd28b8cc4a9e3012c7680311028020b8b2502e23d10b24c3f2e1b0e0b8464ea4c9880b8234e29b0c7884404e9e280fcb800331020020b7f55c2df4940b7af442de2568b7665a2dd1908b7235a2dc4940b6ef442db313cb6ac3f2da30e4b66c382d9193cb6264e2d818dcb5e6202d70d3884204e9e200fc7660331018020b5b2502d63d2cb56f449ab9928b5463e9e1812876403e2d4c940b50f442d3b13cb4cc3f2d2b0e4b48c382d1993cb4464e2d098de9306202118d3860633f2d00cccb3e3142cf0138a6a01e2ce5570b2d2562871880b023491008c50b3af602cac950b3955c2ccc968b1f2502c73d10b1895a2a8253696492c2c41968ae063e29a18a8a1a62020f0d6860434d2c00d244003142cd8134b34f552ccbd10a183140ff8020b309482cb81203fc0082c10124b2d55c2cac940b28f5a2c9bd10b24c42200b0f4b1ac382c59968b22641a599880b0e35a2c28d34b0c3412b78cc8a6631e2858c508b405b20e016a79204b2c8010c76003398f007c5d00130fe8020b1f25026918803f831427b00783f60082c74940b1af4a2851880afe33d0fd0c50b18f442c5b0f8a123149dd00fcafc0310fc8020b14f542988c70b1355c2c43d10b0ec3e2be80c43f00082c33d50b0af482c23150b060542c14958b0355c2c04940afef442bf256a96292c2be9968a1062022c8d685c831e2be0168af602a1730078af3250a5830e0ad06362bc494295cc382b82538ace6362b10c743ee3142bd1900ad83582b68d009ec01c2bcd570af12502bab16a95ec382b8a568adc65a2b59938acc63620d8d68ac231d0fb0c50aee01d2b28d90ac83282bb5570aeac382ba0d68ae72562b50d68ae40482b8b0e295a6202b18c78ae12502b7bd283ea0082b730e0aca659a561880adac492b630f4ad6c382b518de9566202b4812075e0330fa0020ad155c2b3c940accf442b2a568ac865a2b18d68ac52502b0bd10ac064a1a098f875c03eaacd570ab3250aa63158a98c4a2a430e2a7a94aa83a4b0a7a6562839880a603311718c743e631429d8d28a5e0252afb150abc0542970094aba940aae1900ab834029680965c201d1708044a94c48a9e2520ab60342ad00a0ab355c2ac4940aa6c5aaa8313aa96c4a2a3b0e2a8695aa9a253aa0c92c2a11968a7464a282988083435a17a8cd4a583319710ca45c031d0f90c50aae0352ab00a4aab55caaa3d56aa6f442aa3154aa6c38a9c98caa0862029c8cf8a0831416f80443e20082a93120aa20482a84940a9ef4a2a724f0a063142a680f03e00082a65570a972502a53d10a9295aaa09968a8035a2a45572a8f2502a3bd12a7e95aa992538a7e65a299190aa8c04a2a300f8a8b55c2a23d54a86f442a130e0a8263e2a018c8a7e620a9c0ccaa0431429580643de00829f0150a7b55c29e4940a76f5b29d3d10a7295a29c1968a6e35a29b0d00a6a01029a4940a66f4a2991880a6234e96e80443dc0082985572a5f25ba964940a5ef5b2973d3ca5af4b2963d12a5695a2959968a5405a2918c70a523402910040a51250a939938a4a31d2908c703da31428f0040832058293c940a4cf4a9d6812c3d8008a92c940a4af44a921928a4863e9d6012875803e291c942a42f4429130fca42c38a8f193883234ea900cfca4033328f8c50a3c04e28dc94292ec382872538a0e93627f8d28a35250a4ab0e0a1a94e28324d85b66290f518809fc34a27a8c68a1866428e8180a3864027c80f0a1494c27e8d208f002828dd570a3525028bb16a92cc38289a568a2294e282a4d883065a16d18a43d26202808d289e831a28c80a4a0866428118a0a3155c28bb0e0a2c65a28498d89f80322819930a2a34828a0120a18c59289b0e0a08659a4a18809f60322893124a22c38a491880a203492878d203d03142875570a1b2502863d68a16f4a2693d10a14c382849968a06641a49988082e35a2840cf43ce31427b80f89ee032283d570a0d250282bd10a0895a281a508a0465a2800128a02f44a4824b0a0062a0f30c509f203e27fd5709fd25027ebd109f895aa48a4b09f665a27b990882c35a0f28c509f405a27c81289f002a27b80749ec00827ac9409e8f44277c9409c2f4b26dbd149a2f44258252c95494324fa4fc92e92d247a4b278464b1d518fe5666270f2188090233f23b8c9c9e6c5526830e291c6202790d543c63142703d2499ef44257a52691692c9e019243c462027881089e002a277c9409d2f4f26d3d1499cf44261a53c97694e254a50c93c93f24b24b691492c22b993c82664e1f2190c75263f98b98ae56262713a98843c26202448d3890033f23b0c9c8e231b277010c9da02b276007c9d755c2753d549d2f4426cb0e095065924718809d03550f00c509ce05526fb0f49b0c3827325209ca64824698809c83492718d203be31427101209c355c27049409bef4d26bbd109bcc5a26eb0e097065a26e18d49186202088d686cc3310ef0c5091005a23d00c49b755c26d49409b2f5a26c3d389aef4a25ba56894a94124ea4f491692c20819687c46411d418f43ba6202438d688fe33d26b01689aa04a26a00a89a601a26900389a32502683d3c99ef452673d1098294f25b253896494325724fc92a92d24524b08aa64f207993a7da6439e098fe63062b959189c4e86210ee188090c34e2418cfc8ea3272380c6c99a04f266010c99603f26500ac992027264007c98e01b263003c98b55c2623d54986f442543164984c55260b0e095a63e25218d893863224a18809803559570c643b631425f81548e801925f494497b25025e312c976c3825d253c97294b25c24cc96e92d25b24b096a34b9dc8ccc74e3270ed0c5096804b23f009c966c4925930e09266202588d243b2314258557095f2502573d1095a95a256196895664225555709532502543d6894ef4a2533d1094ac382521968936632249188081c35a2518cf894433d2508cf03b0314242816894003d24fd57093d25024ebd1093895a24da50893465a24c993093031c24bd57092d25024abd1092895a249a538924942248812892003e247c94291cf4fa45bd16914f44247313c91ac4324630fc916c3924530e081a64e9d318fc74c6330eb988090834e2410cfc8fa333a42013a8fa03fa4100cc912c3824424cc90e92d24324b090a32b2420c5277e0331d2809c3ac008241bd1090492c0ea98808f833e2378c688f403e9df006890355c24049408fef4423f25688fa92c20619683a862023e0d288f605a23d01288f202a1d180688f000823bd5708ed25023abd108e895a23981688e4042238c9408e0f441d218f88de34a9df012874603ea3249408c8f449d08d2874233e237498674004aa31c9408caf44236b13c8ccc4a23630e28b864f23598d68b062022f0d3c8d433522b0c5274404b9cf81285ac01213980208d326023425208ce04823331806ca030232bd8073a33c232557280ef59231bd548c4f4498a25668ae92c18919648aa6209f00d0a73c33e96b8ca85aa31e1568c684e431423081648c001122fc9808bcc6122e812073403222e49848b6f6022d3d2a73804a22c80f08b0f5522bbd108acc5522ab0e273633e1cc8cca8a0f55a1e3d108a0c5521e30e04ae04ca203d16876f44224b10c888c3f22030e4876c38a10190e856637a0a98808563432100cdc82a31422a01368a604322980dc8a4c55a1d30e08a2354228557089ef572273d56872f4421fb0e089a943221a4f889892ca0f8d0c896329a0a0c5085e059214010c894029209002089355c2243d5888ef5422318f288a33c22280f088955ca1f3d1087cc38221a55888492ca208ca682231422080a48220082205572870f4421fb15887cc3e20d8cc482031421e804887925121dc940874c4f21cb12c870c3921bb0e286264fa0f18de8266202170d3c85a34b2130cdc84833320d0c7c8303152078c5086c04f21a80dc868013219b154864c54218b0e0860955217a52485c92c216b0e085801c215d570854f56214bd50850957213a4f484c92c2128cae81c31421230e084605821100d084201c210557083ef5720f3d1083ac5620e30f882e00820db0e2834f4420d30e083205820c30e082e33620b00c882b25020a312c826c38209252c82293320824b481e92c2070cac81a314206009c81555c202c9587e8948205bd807e663c20249507e4948205557080f25a1ff49407f8f441fd256a62094d1fb25287e29481f6a4b07d465a18119347c86201f00d6871633e1c30cf65a232a1388c5081204d2043d5480ef4420325207ea648202d570809250201bd68804f44200b0f47f6c381fc19688006411f618807d235a1ff8d047c63141ef816871a0331c500ca5a401e13800207fd2501fe80a07e06481fe49407f6f4a1f7a4f07c46201378c507f4f441fcb1507f0c3e1fbbd507ed2501fabd287e92501f9bd3c7e4f451f8bd107e0c3f1f7b0e07dc64e1f40d387cc3431f08c507bc04e9cc00fc7180331c480c84dc0081f6c9407d8f4a1f580f07d4f441f4b0f87d03301f3bd507cc63c1f281507100321f249407c6f4a1f130e07c263c1c38cc87c0f441efb0f87bc3301ed55707a52501e130e075492c1cb99585a062a13698806d23561af8cd869032a19c0c507ba3629cb0d2859e31e1bd01946f204d1af00aa7266569c919526d03541ee00707b60101ed55707a32501e6b168782c381de256875292c1cf196871664e1c3193655863216718a84d86201c10d686ba3361a38ca866e3141ec80747b00111cb0d287aec541eb25507aa6541ca8d287283561ea0d006e00581b881006b802a1c999587a605a1e955707a32501e5b168780c381dda56875092c1ce996872464a16698a84d66201c08d686de34e1b40d286b63361a30ca84fa3141e8004479ef601ad01906aa0281e7557079af441e63158796c381db190c74e6209c78cf859831e1350c5079405a1bc010e6ce03e1a2807866c0081e4bd547746661ce0d987000661aa00a07223561e400a078f2561b7016878c95a1e2a5607886281c80d587863281b681686a60341ab80a06a43341e155707832501e03d1077295a1d324b073665a9c7192859662a13498806fe35a1b60d3a6cc34a1a20ca866a3141df816877c00d1650d9058e31c1a181906a202a19f007077b55c1de3d10776c381dd190c7726201dc0d6871e33e1340c5076e05a1bb810c6ce03e1a800786680081db259876a64a1cd0d987103421bf019869e02a19e807076a95a1da19307666341d90c7076201c1d8495875e65a1d70c706780281a0807058c31c1be81986800341a700a067601c1d6996875831c1d5807058a62819d0ca075555c1d4c940750f441d3a56874c92c1cc996871c64a1c3990a55662613398806f835a1b30d2869a32a1998c5074a05a1d2006474600d1d1498474355c1d03d5c73ef551cf3d1073ac381ce190c7366201650d647343431cc8c506e80431b280f869801e19c80486640081cc195072f55c9cb496e7272519c9494072cf5b1cabd3c728f4b1c9bd14724f449c7a56872294b1c824fe71c92c1c7996871c6209bd8d6a6d43409a58c786f605a1b5013069602a1b5804071b2561c625207172501c53d2871263c1c40d3c70e3141b9813c6620081c349406f52651b9013870b55c1c23d6c706f551c13d10702c381ad19647006431bf98806863591bf0d0c6fa31f1be0c506f603e16200484cc0081bd55986f32661bc25986ee6661bb19586ea6541ba0d986e63421618c786e40661b000a869201e1b8b1246e0c3d1b7b0e06dc6371b698cc6d86201b581206d403c13280206d355c9b449406d0f449b3a56a6cc92c1b399686cc6201b28d686c805a9b180aa6c40281b180786c401c1b0b1586c005a1afd5706bd25b1aec9406b8f4b1adbd106b495a1aca52c6b094a1aba4f86ac92c1aa99686a864e1a998f86a46201a88d6c6a035a1a78d3c6803291a70c7469a3141a6016869604a1a5009a54002416100484c800817f8ca069205a1a4557068f2501a33d1068a95a1a224b068665a1a1192868263e1a018a867e62019f0d6867a34e19e0cf867632a19d0c5067205a131802067155c19bc9404faf4419b256866a92c19a19686666201990d686623421608c7866004a197557064d25018cb0e061e95617f25285c66361680d2865e66016780f861c954197557064b250190b168630c3818a256860494e17ea52a5ea93617924b05e065a17118d85b662016b8d6859c34a95f8cd85543191310c5065a029196198061a64a1958180654c541949950618648194015061665617c18f064e3401708ca858002a17e252059a348193557064b250190316862ec38189256862094e18525285ea936178a4b05de65a17018d85b462016a8d685a234e15f8cd85523191308c5064802919180445be36416f0ca064555c190bd10640c3818498f85f663218f8d6859803218f3d5463a65416e8ca063925618d992063404818cd57063125018bbd1061094a17d24f85dc65a1658cf862cf5518abd50628f44189b154624c3816500c8622c4918830e061f55c187494061af5b1863d34616f4b1853d1061295a18424b060e65a183190c5f063e18298a86086201768d685d434d1738d0c5b832a1758c745b231416a016859203e15f00a860601e15400344c00081814940602f4a18024f05fe01817f55705fb25017e3d105f695a17d24b05f265a17c19285ee62a17b18805d835a1728d045cc31d16c0c505a605a12f80225eb25017abd125e894a17a24f85e693017949405e2f441640cf85e0f44177b0e05be65917718805da33e1760cc858e03217599505d464817481505d125617399585cc64817298f05c8048171d5705c5250170bd2c5c0f4416fa5685bc65a16e99385b834a16300f857a01c16dc9405b4f4416c99285b063e1628cf85aef4416b31545aac3816a0cf85a633216931245a2c38168557059f25b167494059af44166256859692c165196859264a164188058e35a1630ca858a314162016858604f16100a858200895fc940580f4b15fbd1257c93e15f0d2857a01c15d4940566c3814e8cd852633415cc940564c3815518a44bc62014f8d385383361490cd053602a14880a057804014d00a85200281478cd057601015d557057325015b3168562c38158256855a65a156192855262912e988054e35a1518d385323361470cd057001114c019052e02815bd57056cc3815a816851805815a495855e666153019854405a14b00a056755c1594940562f44157256855664a1528d6854234e15830e055e637157188052a01e144807055ac381440070558f44155a4b052802a14380a05400101554940552f44154192850c028153b0e0530659146196054c6371529880548c49151b0e0544637150988054004812e002053f25014f3d284b600814ed57053925014dbd6c534f4b14cbd1053095a14b996852c64214a8d6852804a149c940524f44148b13c520c3f147b0e451cc38146993c51864e14598dc5146201448d3851004e14380f850c01112d002250355c140c94050ac3893699584da64a14218c850633614131504de64c13599204a4348140d57050125093d316a4eac3813ca5684e892c139196a4e264e936192a4c463692f18c84c262a12e98984b235a92b0d3a4a634a9280cd849e32a13f80744fc01913e80444f832413d80a04f4f4413cb0e04f06209350cf84d033213b8c684ec01e13ac9404e8f4493499284ce63e12a0d0a4e6f559393d104e6c5513930e04ae04c138c9404e0f4a137b0e04dc63c136d5704d9250135bd104d495a134a4b04d065a13398804cc35a1328d384c832a1318c7a4a204a13149404c2f4413019284be63e12f49404baf4412e0d384b634212d0ca24b2f4412cb0e04b062012b81304ad25012abd284a8314129c9404a4f441288d284a1250127bd12471251917c940490f4f11ebd2c470f45117bd1240294f127252e424943126a4fc49892d8f224b042464f100990c3e662b0f2188238c34f0e30d0c49632b125557048ef59124bd5645cf44122310846ec3890899663c66200ff8d643c0314124557048f25a123495448b2509223d6a46cf44122316a478c3e11e30f446cc38121a52848494890d996a3fc64d920992a4806488fd99063be62010d8d683fc34d1208d284803480fd8cd43be3140e8816847e04a11f012047b55c91ac942478f4e11e3d3446af4411db168474c3890d196a4726358ef188043435a11c8cd43bc3140e8016847155c916c94046ef5a11b3d3846af4a90f256a41e94190424f63c492c10c99683f46410fb18f43ba6200e78d683863410de8cf446805a119813846404a11880a846001e117c94045cf4f116bd14458f44911253e43a94e900250e3ee93f8f524b63c292c110993c43064e106990c40e63f0f918ac3da6270f498843b86200e98d3c39c34e8e28d0e37c33f8dd0cae3703270dc8c7c36e31b115813c45404311480fc45002b113809c44c01f112806c448013111803c422f591113d103fec59110b0e03e26598ed98804163420fc0cd83de31e110494043ec4f10f30e443ac3810e253c43693710d24cc43292d10c24b042e34f8fc8cdc42c3339060cac42a32710a0c563b43148e100dc38002b109804c42555c108c968421250107bd103fcc4d107312441ac38106196a3e064d8ec188041635a1030cf83d03140e5016841404a1048120411250103bd1040c64e1028d084083401018ca0404010100d5704012500ffbd683fcf4e0febd283f8f440fdb1383f4c380fc99683e06418ec98803f035a0fa8cc83dc31e0f38c5039205a0fbc9403ecf440fa99083e834e0f9d5723e52500f93d103e295a8f825383e09428f7996a3dc64e0f78d683dc3420e4016a3db2500f6bd123d834e0f60d083d60100f549403d2f440f419383ce6420f301283ca03e0f249403c6f4f0f13d143c2f440f0313c3bec430ef30fc3bac390ee30e03b664f0ed19383b26430ec18dc3ae6200e38d3a3823430df8cdc3ac04e0ea80fc3a80338e9bd103a6c380e9188239ec398e730e03a29370e824cc39e92d0e724b23923370e68cce39432b0e60c9c3963158e38c503940370e480ac3900130e3802038d55c0e2c940388f4a0e1b0e038465a0e0988038035a0df8c503780320df494037af440de0d0837604e0dd4940372f440dc494036ef440db013836a0428c9c9463052500d73d3c342f4b0c9bd14304f4489b253e24694b8ada50e29093f87ca4b61d292c0ad993c29064b09b190c24663f08a18ac20262707c98841d262085b8d3e14634b05b8d0c14633f83b8cae0aa32703b8c7c0aa31b0210c5405c3140da557035af590d9bd5c364f558c93d16302f440d53108340c3f0c830e22b465989a990e1d06200990d643623570ab8d0c28c33f0908ccc22631f07b8c541ca31405981643600570d7815616c04385100fc13e03383b007c0e6013029803c082009016802035d55c0d6c9683592550d5c942354f5a8c7bd10354c5a0cfb0fe33cc3e0cf30f431ec380d4a5283509488b1996a26264d8d3992a34c64889699061c86200b18d6826234d0d38d2834c3480968cd422431f0720c501a005b062816816404d0d2812c34804a0d1812434404884f00fc13c033839007c0e401302000240580080d0d57234125b8c7494631b2500d03d6c33ef4f8cf3d3833cf4d0c73d1431af440ceb16c338c5a0cdb0e4334c388b8196e2c465a896193e24064b8aa190e28a63f8cc98de3306358cb98ce1ec62187198802e035b0b10d682a834f0a28d2c2583430900cfc3323370cc0cd432e3330888c7c20031b07b0c541c6314067816c18805a857013e13a04b057010c13a03f0cb00dc32a0350ca00cc0fa031838807e0a401b038804c0a400f01f80240560080c9d57032525b0c8c9463012500c83d6831ef4e0c73d2c31af4a8b3a56a26894f8ac250628e93d873a4b02de65b0b099682a664f0a2192c25664108f98fc23c63d08818ac1ea621071188019c35b0618d6a16a34f8508d2c15a34104e0cfc13633d83a8cac0e031f0288c6c07c3150150c5031805a0c5813c31404e0c4812831002a0c3807c30c01e0c2804c3080120c180383052500c0bd3c300f450bfbd122e694f8b3253a26694389124fe1f092d87324b02dc64f0b019382a46430a198fc21e62b07f989c1e8621070988019a34f0610d3a1683438500cfe0e832b82a0c9c0de31f0280c6c07a3150148c502fc04f0be810c2f803f0bd80ac2f40270bc807c2f001b0bb804c2ec00f0bad5702b4f590ba3d542e6f440b9316c264c590b8b1542e0c3f0b7b0e42dcc380b6996c21a65988e98fe2a26378a118ce1e6621870188029a34209f8cf82503370938cd82343320840c7c20e31e07f0c681e031403481642d805584d00fc124033827806c0c001102580340500080b5c9442d52500b4b13c2d0c4b0b3b0e42ccc380b2a53c2c894b0b1a4dc2c49330b0a4b42c092c0af8d3c2bc34b8950cde2383338a80cae2823278790c561be3140ae813c2b804b85600de13203305380ac122027836804e09c00f01d802404e0080add5702b525a0acc9402b0f440abb16c262c4d0ab312c2aac490aa30fc2a6c390a930e02a265b0a8196a21664d0a7992e23663f0a718de28063387898861b86200a68d6827c33e0930cdc20c31f0778c5019805b05f81680d004d0a6012c29604a0a5012429204884b00fc14c03704800ce0d601f826806c0be01301d002404c0080a4557028f2500a33d6c28af4b0a23d14286f440a1256c28295a0a0250e1b692c09f996827c64e08298a827a35a09e0d0827634009d0ca827232805f016a12a04b04780fc27001109b804004a00809b557026b25b09a49442672500993d68262f4e0983d2c25ef4a0973d1025ac4e096312c256c38095196825264f08599061bc6200940d6c24e35a0930d3c2323320820c7c20631e0770c5019605b05e816a15604f84c012c0ca04109280fc24803d04700ce0d801f02f004c072009012002024755c0914940242f5b0903d2c23ef4508f3d1023a95b08e256823694386ea4b023465a08c990823035a08b8d3822c32a05e016a12e04b04680fc22a011011802022955c889c96e221251887c940226f5b0893d3c222f4b0883d1421ef44087256c21a95a886253e21694e8852528218943085a50821493e084a4b221065b883996a20864f881993a20c64388298fa1da6200840d6c20e35a0830d3c20a34a0820d0c2063420768c5017605a846012c11803f03100a420402582e80740ba011011002020355c87fc940200f4b07fbd121fc95a07f19681fa35a87e0d381f834205d016a11604b04580fc1f601107d004004200807cd5701f125007bbd6c1ecf4b07abd141e8f44079a56c1e495a078a50e1b492c07819681de64e07719081da62a05c8d6a12834b0450cfc0b831d0100c501d804a07580f81d400e074c9401d0f4f073bd141ccf44072b13c1c8c43071b0fc1c4c39070b0e01c064f06f99381bc64306e98fc1b863706d98cc1b462106c988019434f05c0d3a1503438498cfc14a3370448cce0d431f8260c6c07031500f8c501b004e06b80fc1ac03306a806c1a800f069d572166f598693d5e1a2f558673d1619af44059b1641a4c57068b1541a0c43067b0fc19cc39066b0e20d2659865990e19863786518800d23590660d0c1963370650c5214804284400fe10e03e05200d811003304380ca0b601e82500680b6012025003806e008064c944191250863b13e18cc4b861b0e6184c38063a53c18c94b062a4dc188933061a4b418492c8608d3e18034b85e8cde17833385f8cae17c32785c8c56170314060813c18004b05f80dc17c03305e80ac17802705d804c17400f05c802417000805bd57016d25b05ac944169250059bd68164f4e058bd2c160f4a057bd1015cc4b056b0e015865a055993e0d064105518f815263c054188014e35a0530d3c0ca3410528c5014805a843012c10803304180c810403182d007806c008051d57014525b050c94414125004fbd6c13cf4f04ebd2c138f4504dbd1013495b04ca56813094f04ba52c12c94304aa4fc12892d049a4b012465b048996812064f047992c11c64304698fc11862b045989c114621044988011035b0438d6810c34f0428d281083430418d0810434182c8cae09232602c0c7c0ae31e01a8c5010205b04001680fe04f03f01380fa04a03e00ac0f602a03d007c0f201e03c00200ef55c03b496c0eb25103a49400e6f5b0393d3c0e2f4b0383d140def44037256c0da95a036253c0d694303524b00d265a03419380ce64b03319280ca64203218fc0c663e03118a80c26200300d680be34f02f0d0c0ba32a02e0c500b605a02d01380b204b02c00fc0ae03e02b00a809000d01a00200ab55c02a49400a6f5b0293d2c0a2f450283d1009e95b027256809a94302624b009665a0250d6809234a0240c74066314023816808c04e022810808802a02180a008555c820c96e07d25181ec940082f5b0203d3c07ef4b01f3d1407af4401e256e07695a81ca53e07494381c24b007665a01d193c07264301c188006e35a81b0d3a06a34a01b0d0806a33e81a0caa06632601a0c7806631a019016a06204e818012806204201800fa05e02a017807805d250816bd3e054f45814bd1005ac4f016310c056c3f01530e4052c38814193e04e64e812190e04663f81318de04a633810188603e6200140d3c04e34e0130d0c04a33f0120cdc0463330110c7c04231b0100c5403e31400f013c03a04e80e010e03603f00e00dc03603380d007e03201b00d004c03200f00c494202ef4f80a3d16026f4400bb13c02cc4300ab0fc028c39009b0e202464f808993a01c64380698fe02063780798ce014621804988002434f0088d380203430078cfc01c3370068ccc01831f0058c6c0143150048c5001004f003813a00c04380280fc00c03700280ce00801f801806c008013001803c004009000802000007f 19 6 13 12 1 8
def f7Data : Forest := fun i => decodeNode 12 25 0x63c8ea18c47425223700991b66248ce00846698922e402112233089002044500721e00690c602886100842e8d521686510b295485732c42b00421598a90aac548533274288cc214066109e01083c00841d01620d8650f8cc547c100e3caa4f1ddc650ed033276549637c8099be64a8de72546f202a3784941bbc094dde01c6ee0083774941bb409cdda01d6ed008b7680c1bb1258dd66266eb9283742539ba1258dd03266e80273740021ba1258dcc0266e649636f4951b71290db83486dc92836b4941b50090d9a3346c501a36200d1b09e88d78c386bc31935e0cc9af1e88d74f446b818a35c0161a70068d3802869c324343bd11a11e88d043146827a233ba5019b8680cdc04066e49f334b0e19a0c66cd062066802c332816199003ccc2327660015b30004d980010cc0c3865d00432e1881940034ca000864d026b208d51900c68c7e33463f01a31fc9418f4068c6cc3862f62a31631218ad8a8c546326284963138cad89c64ec4e314627319b120d51860038c2e3486157b03090181848038c1cf5460c930305bd6982407cc12c486063212ffbd517f8038bfa63c5fc32a2fda4f97c46b4be32505eb7a22f5b1557aa4a0bd294b5e94962f4a4b179c656bce3275e762aaf3494179529ebca94b5e54962f28d3d794696bca32b5e57ad2f21969790c7cbc863c5e41ad2f2016979127cbc664a5e31ad2f1816978c084bc72505e27a22f130e1788c9cbc434e5e29282ed3d11768680bb23345d700e2eb016974c020ba601c5d201e2e8bd51738078b9cc385cc01bae60021730078b94f445c401e2dd8cd16da4a0b68f445b49282d924b16c9278b6203c5b19282d83d116c1870b6092c5af18a2d78d016b5258b540345a79282d2bd116964a0b4692c5a30272d18cf1689e88b40c385a04962cf8c5167d258b320265997aa2b580f15ad870ad493c55e7a22a7a4b153c04ca9ef4454e7a229bc9414d9e88a6cc3853632729b0d394d9890a64c5452f0202973d11489870a40c3851018a28824f1410678a0834c4fb496273989939c64c9ce0264e718a27231213652909b26484d91a426cc94133c09a97d2504bc1aa25dc9412dd87096e33c4ac1aa254c941289e88944c384a23272510d3928862894402849f19e24e30e1269e88932c3849931e249a521238c9091c04848e928245bd1122d87090e03048661c242a4b12146788e633446762aa2f498116deaa898f44448928223992511cc4088e028444026a1e0d510ee4a0870c384337aaa183d510c18a885e92c42d7a2215250d0a927e85434342a930214bd5109d8c084cc48426008212a4b10912588440404207ab20ec9410524a0820c3841062a207a4b103925880ef443fe7a21fd4940fc9e887e0c383ef7a21f630e0fa4c787ccf443e261c1f130e0f7c69478c94a3c462a9dcb150ee469c76526039b62a1cb2550e580507249583911941c8bd10e29ea871263c38931e1c41900e1068070863c3747a41b78c70db98706d663336b3101b5c940d8de886c6c383633271b19880d8c69c6c63143630271b1a520d84c9c6a864c35418e1aa0d08d452a86a0f5534d1a11a6a4f8d306b469805a34c3141a1a4c0d04c7866403c3324a4192bd10c59ea862634030c6241838d08c11e8860292c30131417cb0e0bd12585e8c492de62a96abd54b2dea859665a2ca19f1640cf8b140385860402c149f15fb0fcaf987057c03e2be4aa95b0130ad5ea8546c382a1310150b154a65e9452e336296928147bd10a3d8aa51d25028d4a5946a4b0a35e9451925028b7a2145b0e0a2d25851432b28a18a14524b0a258705106202887a2143b0e0a1c67c50e62828518e13e8d609e1e884dec3826f7a212db0e096d2584b095824e3141270ca09392a84920542494aa124195091c0b048c01c24692a122494090d29c48692c243193121809890d29048494824062411ba5208dcc9046e34823792811680d089803844c03422492810f18f087067843925021961c10c8d6085868042c0102167a210530e0828038410f4420561c102bd10811870408f4420361c101a5207fd2783e2c381ec9280f125207800903c12501dd7a20eec94076d8703b692c1db9280ec30e07618703ae92c1d731e0e90cf074987039e3401cd0080e6b0e07212583903141c800f0dabd106ccc823663411b30150d800786c00a835e9541ae02a0d701606b00383580101ac92a0d524b06a804c3552501a94a78d4a5386a525a35292c1a91958d48c986a40563520271a90130d4c9506a12903506481a89280d38d3869eac034cc541a632a0d3495069529034a3481a50040d2d5706900b434801e1a49280d1813c68c09c3460131a30040d1a5506806a83400551a002a0d05570676ab8336f4d19b02d0cd80f466c03c33755c1997a20cc807c664c803303281980080cc0d0065403832af601930080c93d546446aa322f441906240c82520640c903203491901a40c8557063a4a031cf5a18e4a08c7190463868231c04118e7aa0c6007862aab830ef4e1873250c3992061869430a01e184aae0c10d5460aab830325a18102d0c080d860405430201e18100d0c080486064a03000131800078c03d105feab82fd25a17e9280bf3d105f86922fc05a17e9280be8d385f40542fa01e17d9280be49405ec09c2f602a17b00f0bdd5705ea4a02f494a17a1928bd01385ea4a02f204e17901a0bc80785e40382f355c1789280bc19285e24a02ee31e1770270bb80a85dc07c2ecc401753208ba99005d40802ea6351726320b88cd05c5ec02e006417000e0b855705bdeaa2def4416f02c8b780745bde882da02a16d0140b680c85b009a2d603316b00d8b5a5545a864e2d405516a02a0b524d05a466a2d233416901a0b480785a24a02ce03716700f8b3804c59e4a02ccc5516661c0b301545986522caf5416431e0b20cf059007a2c803c164aae0b1bd1058d2b42c692c1631948b1d570589e882c4c5616261f0b1016858a4a22c32501616278b0b12c5858722c2c381610278b080dc5840262c355c1609280b031545818922c0c381604aa8b024b05800aa2c001015f62a8af31505798702bc95515e4960af0d345786282bcc3815d00f0ae80705758aa2b663315b02a0ad80a85680202b526015831a8abd57055a4a02acc5a15661c0ab18d4559ea82a955c15392d0a9c94054de882a604d1536308a955705452b62a295715149e8a8a4b05440ae2a2f551503210a83d9853deaa29ef5414f49e8a724b053865629c32714e7aa8a6810853405429ac4914c61c0a61924530c6e29863314c01b8a6007c53001029955c14b9280a5bd6c52de96296f4414b4ad0a5996852c0b429602a14b9280a53d1052989e294c3f14a61c8a530e0528c9e29464e14a31b8a50d3852809e29404e14a01b8a5007c5280102946401460140a28070516ab82892501440148a20074510038288f61143aae0a1315c50987028465a1421ad0a1012050587028063714062489fb0e04fcc6e27e04913f02409fb0e04f8c6e27d25013d7a509eb1284f64a0278f4413c61c09e19384f069c27803313caae09dc9404ede8827695a13b32d09d99084ec6b427725013a7a209d313c4e987e274c3913a61c09d193c4e8c9c27463713a31009d0d384ea4a0272f4b1397a209c98f84e64a0270f4413862789c30fc4e1872270c3813832789c19384e0c6e27033313818a09c01384e1ec026d55c13402689a3d544cde8826694813202409955704c24a0260f5a1307a209831084c0c82260043130928097c9404b1e94258f4412b61f095bd504aaab8250f4412861f0943d5049de9024ec5412702a093c95849aab824b2501257a2092a568494cb424a05a1250150929900486ab823f25011f00e88fd57047587023a35a11d92b08e012047187023725011a7a508d30e0465892230c3d11861c08c18dc46009023155c11792808bbd1045d2b422e65a1171ad08bc940459e8822c64a11662a089815044d28022434011201a08880a0446ab822125011001a88800a4442ab821cc5510e61c087312043409021b25010c7a508624f043007821955c10b928085bd1042d2b421755c10a7a208500f842aab8210f551087a208430e0420c7c210632108310084015041eab820d2501067ad8833d104192b420c65a1061ad0830d0041802020d2501047a5082188041069c20955c1037ad881bd3c40de96206f4410332d081816840c68020325010092807ebd283f5e881f863e0fc92807db0fc3ed8701f63330fb18a07d81383ec0c01f06400f7aae07ac9403d40521eb55c0f361c07999683cc6901e40480f261c078b1243c18701e03490f01a407855703be4a01def5a0ef7a5077b0e03bccb41de33d0efaae07749403b9e881dc95a0ee4a107719683b9e881da62a0edaae07649403b1e881d895a0ec32d07601683b00941d802a0ec00e87600203b24a01d6f440eb62a8748d543a40841d002a0e8928073810c39c0561ce01f0e7aae0733d54399e881cc3550e602a8732520394c901ca3490e51a40728120396ab81c92500e47a687231683918701c86350e4aae071c94038deb41c6f4e0e37a5071816838c0941c602a0e300d071803838e4a01c4f4f0e27a28713d1038809e1c40430e201f87100ac38804e1c401f0e200d871003c38aab81c2f550e17a2070b1543858701c23550e102a870c9443824a01c0c4b0e061c070253c3812961c09330e049687024b03806961c004b0e062486fb0e037c6921bf55c0de92806f3d103792b41bc65a0de32106f55703764a01baf5a0dd7a506ebd103758701ba65a0dd19f06e8cf43746781ba03d0ddaae06e4940371e881b895a0dc4a106e1968370c981b831c0dcaae06dc94036de881b695a0db4a706da50836c0941b603e0db92806d313c3698861b4c3f0da61c86d30e03698701b29330d949686ca4b03646561b23140d97a206c24b0362ab81af2500d77a206ba56835d2581ae34a0d702d06b812835c0541ae0080d7aae06b4940359e881ac95a0d602d06b010835a4a01aaf440d51a506ac98434d89e1a4c380d231a8690cd434a4c01a29480d1024068b180341ec019f55c0ce7aa8673d103380b219c0110ce930066b18433409019b2610cc7b00663d28330078198f550cb7a2065b15432d87019604d0c901b864b1543206a819155c0c77ab863bd5431d28618e92c0c719486380a431eab818cf560c67aa06318f031807818d55c0c54ab062a4b031405218b55c0c462b06230f83100241892510c3928061b13c30d896186c390c361c061813c30c06e1860130c362a86131503098701849550c24a486124b030987018201c0c1aae0603d58301ea81809570c049e86024b0300656180c380bf02c05f80d02fc03817f55c0be7ab85f3d102f98ac17cc3e0be61c05eb0e02f00b0176c380ba19b05d00c82ea4a0172c4b0b961c05ca52c2e526617292d0b949605c8cac2e46281720270b97b005bd5702d409a16af550b47a205a25202ceab81632500b17ad058bd102c587a1626410b11a0858c9402c00501612500ae7a50573d102b58a815ac3e0ad7aa05649402ade941572500aa7a78553d142a9e88154c3f0aa61c05519382aa4a0152f4a0a901e054bd102a187c1503300a87aa05398f029c0a814f2500a67a505330e0298c7814cf440a561f0528cc02946c414601c0a2008051557028403a1420110a162a04fa55027cca813e34009e02d04ed5702724a013801109c7b004dd570269e88134c5609a61c04d0168269eaa13202809892b04ba5682592b012c62809619404b55702524a0128f4409402d04a0034252ab8124f4409261c049190c248c4012435a09202d04925982452b412064c09031a0480c7024003812125608f32d0470c70238cb411831c08c00e046557022a4a0114f4408a4ad04524b02280b411401908a0068454984226ab8110f570887aa8443d102218701106430883100440d0c220628110654087aae0433d6c219e9e10cf4b0867a28433d1021929610c93f08632d043188021a4ac10a9480859280423d28210c7810834f08418a042494020eab8102f5b0817aa840bd102058701026430813100408d0c20463e10231408101f040d5982024cc1009660803330401958200ca81003660801a104001982018920fec3d07f61c03f98dc1fcc660fe62007f02403f80f01feab80fcf4407e32d03f18801f86b40fc05a07e00f03f00701f98ac0fa05a07daae03e496c1f24a00f8f4b07c7a203e25681f12960f894a07c49f03e24b01f0cb40f864e07c31f03e18801f06b60f835a07c1a783e0c741f06280f805a07c02503e00981f00b40f755c07a92803d3d101e92b40f492c07a32d03d19281e8c7c0f462a07a31003d0d681e869c0f433e07a19503d0c501e80b40f555c07992803ca5681e52580f265a07931003c8d681e46840f204a07933003bd5701d40520ea66007403003a31501ccca80e60540731a003955701c24a00e002907000883855701b9e880dcc3806e1ad0373d541b4ca80db25606c32403601201b2ab80d725006b7a2035bd541a9ea80d4f4406a62a83530e01a98920d2c38069aae033c94019deb60cef4d0677a5833bd1019d2b40ce92c06732d033990c19cc540ce62006700f033c940199e940cc93c06600c032d5701924a00c8f440644ad03224b0190cb40c864a0643150321880191e880c693e063498031c940189e880c4f4406161c030988018467c0c233206132a03019201800a80c125605f32b02f992017cc780be04805faae02f4940179e960bcf4405e4ad02f1968178c9c0bc34a05e92802ebd10174c940ba63e05d7a202e31541718700b833e05c19902e312416d8700b755c05892d82c4940161e880b095a05849602c1968160c940b06200581ad02c0ca81606280b005a05802782c00a81600100b0f4b0577a202b8d2815c0380ae04005300802955701464a00a2011051aae027b0e013c0b409f25604eaae026c940135e8809ac3804c31b8261880131870096f4404a4960254940125e8809264a04961c02418dc120c40090c4904761c02398dc11cc4008e0480479280233d2811aab808b2500457ad822bd2c115e8808a95a04532d02299081146b408a04a0459280223d1011189e088c3f04461c82230e0110c9e08864e04431b822188011069c08804e04401f022004411187008663204319b021b150106ab807d25003e00e81f00640f802207c32403d01401ebd100f187007862003c18d01e00780f24a0072f4403962a81c30e00e24a006ef4a03761c01b98f00deab806d2500367a201b25680d925806c65a03631001b0d680d869c06c32a03618f01b49400d5e8806a64a03531f01ac9400d1e8806834e0341a101a0ca00d1870066620033026019c9400c9e94064314032928018bd100c46940632500307a2018252c0bd27e05e92d02f195817d5700b9eaa05d55c02d92d016c9540b64a005ac5a02d4a5016a5200b469405a34802d02501681200b6ab8058f4d02c62d01630e00b066a05955c02b7ad015bd380ade9405605a02b02701581280ac05405601e02b9280153d3c0a9e8a054f4402a027815010c0a807e05402b02a013815007c0a803605401302a0078153d100a587005325002862781430e40a187005094f02849b81424cc0a125a05092c0281a78140ccc0a064e050315028009814557009e4b404f2500277a2013b12409d87004e65a0271ad013812809c09004f2500267a2013193809868404c340026194013004009aab804b2500257ad012bd38095e9404af44025627012b0e0094cb404a35a0259280123d10090c8404834e024aae011bd1008d2b40469420231ad0118d0808de880443420220080114940085e8804264e021321010812808407c0432500207a78103d14081e88040c4f02062181030fc081872040c380203278101938080c86040637020310010013808007e04003302061c00f988007d26e03c93301e49680f24b007866603c32701e18a80f00dc07805603c01301e00400f55700764a003af4a01d61c00e9968074c4003a35a01d18a00ec940071e8803834201c02700e494006de8803725001a7a200d013806808403555c0187ab80c3d540606ae03005701802a80c557005e4b402f25501792800bb16805d29402e9480171a500b8d2005c09602e04a01702480b812005eab802cf5b0167a780b3d340598b602cc5a01661c80b30e005866e02c33501619980b00dc05806a02c033016aae00ac96c0564a202af5a0157a700abd2c055e9402a05a01502780a813805409402a02a01500f80a807805402602a01201500700ac940051e9e028f450147a200a013c05008602803f01401580a009c05003e02801b01400980a003c052ab8026f550137a2009b16c04d8aa026c3f01361c809b0e004ccb6026055013928809494004989e024c4b01261c80930e004929e02494b01249b80924cc04925a02492c0121a78090d2c04809e02404b012aae008c9680464a0022f4401162d808b12c045892022c3f01161c808b0e0044cb602265a01132580898dc0446b402204b011025008812404409002355c0109280083d6c041e96020f450107a2008256c0412b402094301032d00819380406b40203420101a00080ca8040650020011010008008557003e4b601f25100f928007bd6803de9c01ef4b00f7a5007bd1003d89c01ec4b00f61c007996803cc9e01e35b00f1ad0078d3c03c07e01e03d00faae0074940039eb601cf4b00e7a28073d100392b601c95a00e4a18071968038c8401c35a00e1a70070ca803802201d55c00d7ad806bd3c035e9601af4500d7a2006a56c0352b401a94300d4a1006a4f803525801a35b00d1ad0068d3c03469401a34300d1a10068094036ab8018f4b00c7a200619680306b401834200c0088060040032ab801725000b7ad805bd2c02de8a016f4400b4ad805a56802d28601665a00b327005990802cc5401604a00b01f005803802e4a0014f4f00a7a28053d1002989e014c4300a61f80530e402987001464f00a327005190c028c7e01463700a3198051884028c4001404e00a01f80500cc02803601400f00aaae004b15c0258aa012c4300961f804b0e402587001234300919b8048c500264a20112500084a7804252c02126e01093300849680424b002009e01004b00801b80400cc020056010027008009804003c020012010008008aae003c96c01e4a200f2500077ad003bd3801de9600ef4a0077a2003b12c01d87000e65a00732780398f801cc7800e6200071ad0038d3c01c62800e05a007aae003496c01a4a200d2500067ad8033d3c019e9600cf450067a2003256c0192b400c94f0064a5803250c01927e00c92d006496003196c018cb400c64f006325803190c018c7e00c62b0063138031884018c4000c35b0061ad0030d3c01869400c3430061a10030d040180b600c05a006027803013801809400c02b006015003007c01803c00c008006aae002c96c0164a200b2500057ad802bd3c015e9600af450057a2002a56c0152b400a94f0054a1802a4b0014cb400a64e0053258029928014c8400a63f00531f00298a8014c4000a35a0051a78028d0c01465400a31400502d002813801409600a03f00501f00280a8016ab80092500047ad8023d2c011e8a008f440044ad802256801128600892c00432d0020d6801069400831d00402d002013801008400802a004014002557000deb6006f4f0037a5801bd1400de8800695b00332d001993c00cc860066200031ad0018d0800c67c00631e00318d001816800c08400603e00300f001c94000989e004c4300261f80130e400987000434f0021a70010d0c00867e0043370021998010c7c00863600431500218a001013c00809c004037002019801004c00801e005250001627800b10c00587e002c3900161c0008d3c00469c00234300119f8008cdc00466600231f00118d8008c5400462800204f00102700080dc004066002013001007800802400401000207f000 i
def f7TagRoot := dagTagBases f7Stock 0x7b337e3c9de2ac3fc1c70408100c1a0f9e7ac8fde91bbc4d1a3419fffe74c39bb16b772dd976e5f2d9d8386c43aa7807c71f7efdf8484948b52425029180cfbc3a11224006e503e97b01700f63227601ec0d0111b0427100e44ef29b 0x404006204882240041800000000c1a0c0f4a8065691b340c183009cdfe04019970eb6105c93664f7797c386c43aa6803c61b6eddb9cac1c0f7962106d980eeb832033ec405ed03c9e901400f22207313ec0d031bc0427f28e44eb21a 105
def f7Tagged := dagTraceTagged f7Mask 105 f7TagRoot 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := [(symMove128, symMap128, symMap128)]
def f7Moves := dagMoves f7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNodeFast f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 2285 f7States f7Moves f7Links f7Sample f7Tagged
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 2285 f7States f7Moves f7Links 0 token s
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
theorem f7Blk_1856 : treeBlock 1856 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1888 : treeBlock 1888 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1920 : treeBlock 1920 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1952 : treeBlock 1952 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1984 : treeBlock 1984 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2016 : treeBlock 2016 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2048 : treeBlock 2048 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2080 : treeBlock 2080 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2112 : treeBlock 2112 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2144 : treeBlock 2144 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2176 : treeBlock 2176 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2208 : treeBlock 2208 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2240 : treeBlock 2240 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2272 : treeBlock 2272 13 f7Check = true := by decide +kernel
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
theorem f7Mrg_0_1856 : treeBlock 1856 64 f7Check = true := @treeBlock_merge 1856 32 32 f7Check f7Blk_1856 f7Blk_1888
theorem f7Mrg_0_1920 : treeBlock 1920 64 f7Check = true := @treeBlock_merge 1920 32 32 f7Check f7Blk_1920 f7Blk_1952
theorem f7Mrg_0_1984 : treeBlock 1984 64 f7Check = true := @treeBlock_merge 1984 32 32 f7Check f7Blk_1984 f7Blk_2016
theorem f7Mrg_0_2048 : treeBlock 2048 64 f7Check = true := @treeBlock_merge 2048 32 32 f7Check f7Blk_2048 f7Blk_2080
theorem f7Mrg_0_2112 : treeBlock 2112 64 f7Check = true := @treeBlock_merge 2112 32 32 f7Check f7Blk_2112 f7Blk_2144
theorem f7Mrg_0_2176 : treeBlock 2176 64 f7Check = true := @treeBlock_merge 2176 32 32 f7Check f7Blk_2176 f7Blk_2208
theorem f7Mrg_0_2240 : treeBlock 2240 45 f7Check = true := @treeBlock_merge 2240 32 13 f7Check f7Blk_2240 f7Blk_2272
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
theorem f7Mrg_1_1792 : treeBlock 1792 128 f7Check = true := @treeBlock_merge 1792 64 64 f7Check f7Mrg_0_1792 f7Mrg_0_1856
theorem f7Mrg_1_1920 : treeBlock 1920 128 f7Check = true := @treeBlock_merge 1920 64 64 f7Check f7Mrg_0_1920 f7Mrg_0_1984
theorem f7Mrg_1_2048 : treeBlock 2048 128 f7Check = true := @treeBlock_merge 2048 64 64 f7Check f7Mrg_0_2048 f7Mrg_0_2112
theorem f7Mrg_1_2176 : treeBlock 2176 109 f7Check = true := @treeBlock_merge 2176 64 45 f7Check f7Mrg_0_2176 f7Mrg_0_2240
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_2_256 : treeBlock 256 256 f7Check = true := @treeBlock_merge 256 128 128 f7Check f7Mrg_1_256 f7Mrg_1_384
theorem f7Mrg_2_512 : treeBlock 512 256 f7Check = true := @treeBlock_merge 512 128 128 f7Check f7Mrg_1_512 f7Mrg_1_640
theorem f7Mrg_2_768 : treeBlock 768 256 f7Check = true := @treeBlock_merge 768 128 128 f7Check f7Mrg_1_768 f7Mrg_1_896
theorem f7Mrg_2_1024 : treeBlock 1024 256 f7Check = true := @treeBlock_merge 1024 128 128 f7Check f7Mrg_1_1024 f7Mrg_1_1152
theorem f7Mrg_2_1280 : treeBlock 1280 256 f7Check = true := @treeBlock_merge 1280 128 128 f7Check f7Mrg_1_1280 f7Mrg_1_1408
theorem f7Mrg_2_1536 : treeBlock 1536 256 f7Check = true := @treeBlock_merge 1536 128 128 f7Check f7Mrg_1_1536 f7Mrg_1_1664
theorem f7Mrg_2_1792 : treeBlock 1792 256 f7Check = true := @treeBlock_merge 1792 128 128 f7Check f7Mrg_1_1792 f7Mrg_1_1920
theorem f7Mrg_2_2048 : treeBlock 2048 237 f7Check = true := @treeBlock_merge 2048 128 109 f7Check f7Mrg_1_2048 f7Mrg_1_2176
theorem f7Mrg_3_0 : treeBlock 0 512 f7Check = true := @treeBlock_merge 0 256 256 f7Check f7Mrg_2_0 f7Mrg_2_256
theorem f7Mrg_3_512 : treeBlock 512 512 f7Check = true := @treeBlock_merge 512 256 256 f7Check f7Mrg_2_512 f7Mrg_2_768
theorem f7Mrg_3_1024 : treeBlock 1024 512 f7Check = true := @treeBlock_merge 1024 256 256 f7Check f7Mrg_2_1024 f7Mrg_2_1280
theorem f7Mrg_3_1536 : treeBlock 1536 512 f7Check = true := @treeBlock_merge 1536 256 256 f7Check f7Mrg_2_1536 f7Mrg_2_1792
theorem f7Mrg_4_0 : treeBlock 0 1024 f7Check = true := @treeBlock_merge 0 512 512 f7Check f7Mrg_3_0 f7Mrg_3_512
theorem f7Mrg_4_1024 : treeBlock 1024 1024 f7Check = true := @treeBlock_merge 1024 512 512 f7Check f7Mrg_3_1024 f7Mrg_3_1536
theorem f7Mrg_5_0 : treeBlock 0 2048 f7Check = true := @treeBlock_merge 0 1024 1024 f7Check f7Mrg_4_0 f7Mrg_4_1024
theorem f7Mrg_6_0 : treeBlock 0 2285 f7Check = true := @treeBlock_merge 0 2048 237 f7Check f7Mrg_5_0 f7Mrg_2_2048
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 2285 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) k4Lower) k15Lower) k14Lower) k3Lower) k13Lower) k33Lower) k12Lower) k11Lower) k2Lower) k10Lower) k1Lower) k9Lower) k8Lower) k0Lower) k7Lower) k32Lower) k6Lower) k5Lower) k31Lower) k30Lower) k29Lower) k28Lower) k27Lower) k26Lower) k25Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 12 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Mrg_6_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [f7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def raw7 : List (BitVec 128) := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000
]

def goal7 : BitVec 128 := 0xffffffffffff0000fe00ec00f8000000

def target7 : (Fin 7 → Bool) → Bool :=
  fun x : Fin 7 → Bool => (340282366920937254555857881177132105728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxHeartbeats 0 in
theorem hRaw7 : hcsCheckPow (fun r => (raw7.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hGoal7 : hcsCheckPow (fun r => goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target7 t → 12 ≤ t := by
  intro t h
  have root : Lower (fullMask 128) (raw7.map BitVec.toNat) goal7.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) raw7 goal7 12 target7 hRaw7 hGoal7 root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.and, [0, 1]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [9, 6]⟩,
  ⟨.and, [5, 11]⟩,
  ⟨.or, [4, 12]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [8, 14]⟩,
  ⟨.and, [3, 15]⟩,
  ⟨.or, [16, 6]⟩,
  ⟨.and, [13, 17]⟩
], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target7 12 := by
  have hfan : FanInTwo witness := by
    intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact ⟨witness, hfan, Nat.le_refl 12, hcsWitnessEval raw7 goal7 witness target7 hfan hRaw7 hGoal7 (by decide +kernel)⟩

end PEqualNP.Outside.V_meta_111961__k12_aux

open PEqualNP.Outside.V_meta_111961__k12_aux in
theorem PEqualNP.Outside.V_meta_111961__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555857881177132105728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555857881177132105728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨upper, lower⟩

