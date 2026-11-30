import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112890__k12_aux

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

end PEqualNP.Outside.V_meta_112890__k12_aux
namespace PEqualNP.Outside.V_meta_112890__k12_aux.PackedRect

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

end PEqualNP.Outside.V_meta_112890__k12_aux.PackedRect
namespace PEqualNP.Outside.V_meta_112890__k12_aux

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

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555540555555005555554040400000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [11284, 273426, 544800, 797702, 1068038, 1347592]
def c0Cuts : List Bound := []
def c0Chart : Option RowChart := some ⟨[22, 30, 38, 102, 42, 44, 48, 50, 52, 72, 74, 76, 14, 18, 20, 26, 28, 34, 36, 70, 98, 100, 6, 32], rfl⟩
def c0Sample : DagSample := (0x230988c1607138182c110c8804831198c86606130142a100c0482c11098482605128102807078442a0d078381e041200c26030584028090582816, 26)
def c0Links : DagLinks := dagLookupLinks 0x119 0x983f 3 1 6 2 1 3
def c0Data : Forest := fun i => decodeNode 1 7 0xcfe i
def c0Tags := dagTraceTagged c0Mask 26 (dagTagBases c0Stock 0x27820826df5144820b2cd34fe4f39cb6fad3bdb 0xc7000002cf104000030cc30ee0f194967a92b9a 26) 6 c0Data
def c0States := dagTrace c0Mask c0Stock 6 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNodeFast c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 2 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 6 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 2 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_0 : treeBlock 0 2 c0Check = true := by decide +kernel
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 2 c0States c0Moves c0Links 0) c0Stock 6 = true := c0RootAll
theorem c0Known : Known c0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c0Fact : Bound := (c0Mask, c0Stock, 7, c0Goal)

def d0Mask : Word := 0x22222222222222222222222222222222
def d0Goal : Word := 0x22222222222222202222220000000000
def d0Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [35393, 283169, 549409, 807433, 1083909]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[41, 45, 49, 53, 69, 73, 81, 97, 77, 57, 85, 89, 65, 37, 33, 21, 25, 29, 9, 13, 17, 5, 1, 65], rfl⟩
def d0Sample : DagSample := (0x82611291422510a8d41a4d088c48251209241249068b44a35128b40a45048a44231108a48245, 17)
def d0Links : DagLinks := dagLookupLinks 0x119 0xe3801f 3 1 10 2 1 3
def d0Data : Forest := fun i => decodeNode 1 11 0x31c83e i
def d0Tags := dagTraceTagged d0Mask 17 (dagTagBases d0Stock 0x1d71194771b1102754b0f1 0x1060140331a0002310b0f0 17) 5 d0Data
def d0States := dagTrace d0Mask d0Stock 5 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNodeFast d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 2 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 5 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 2 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 2 d0Check = true := by decide +kernel
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 2 d0States d0Moves d0Links 0) d0Stock 5 = true := d0RootAll
theorem d0Known : Known d0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d0Autos _ _ _ d0Known _ d0Roots d0Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d0Fact : Bound := (d0Mask, d0Stock, 6, d0Goal)

def d1Mask : Word := 0x88888888888888888888888888888888
def d1Goal : Word := 0x88888888888888888888888080800000
def d1Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [11795, 284195, 536071, 806407, 1082883]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[23, 31, 39, 43, 51, 47, 59, 67, 71, 75, 79, 83, 35, 15, 19, 27, 7, 11, 3, 35, 15, 19, 27, 7], rfl⟩
def d1Sample : DagSample := (0x46430990c1e4f098cc164b078bc46331189c0e47058ac1e1f0d87c06430389c0e17118ac2617, 17)
def d1Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d1Data : Forest := fun i => decodeNode 1 6 0x3e i
def d1Tags := dagTraceTagged d1Mask 17 (dagTagBases d1Stock 0x1d110174509194b1c44b6d 0x830128084b1c0494c 17) 5 d1Data
def d1States := dagTrace d1Mask d1Stock 5 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNodeFast d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 1 d1States d1Moves d1Links d1Sample d1Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d1Autos _ _ _ d1Known _ d1Roots d1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d1Fact : Bound := (d1Mask, d1Stock, 6, d1Goal)

def d2Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def d2Goal : Word := 0xa0a0a0a0a0a0a080a0a0a0000000000
def d2Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [34369, 283169, 549409, 807433, 1082883]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[41, 43, 49, 51, 67, 73, 81, 97, 75, 57, 83, 89, 65, 35, 33, 19, 25, 27, 9, 11, 17, 3, 1, 65], rfl⟩
def d2Sample : DagSample := (0x82611190c2251098cc164b088c48251209241249058ac4633118ac0643048a44231108a48243, 17)
def d2Links : DagLinks := dagLookupLinks 0x119 0xe3801f 3 1 10 2 1 3
def d2Data : Forest := fun i => decodeNode 1 11 0x31c83e i
def d2Tags := dagTraceTagged d2Mask 17 (dagTagBases d2Stock 0x1d71194771b1102754b0f1 0x1060140331a0002310b0f0 17) 5 d2Data
def d2States := dagTrace d2Mask d2Stock 5 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNodeFast d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 2 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 5 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 2 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 2 d2Check = true := by decide +kernel
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 2 d2States d2Moves d2Links 0) d2Stock 5 = true := d2RootAll
theorem d2Known : Known d2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d2Autos _ _ _ d2Known _ d2Roots d2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d2Fact : Bound := (d2Mask, d2Stock, 6, d2Goal)

def d3Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d3Goal : Word := 0xa0a0a0a0a0a0a0a0a0a0a08080800000
def d3Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [11797, 285221, 536071, 806407, 1083909]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[23, 31, 39, 45, 53, 47, 61, 69, 71, 77, 79, 85, 37, 15, 21, 29, 7, 13, 5, 37, 15, 21, 29, 7], rfl⟩
def d3Sample : DagSample := (0x4a450a9141e4f0a8d41a4d078bc4a351289c0e47068b41e1f0e87c0a450389c0e17128b42a17, 17)
def d3Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d3Data : Forest := fun i => decodeNode 1 6 0x3e i
def d3Tags := dagTraceTagged d3Mask 17 (dagTagBases d3Stock 0x1d110174509194b1c44b6d 0x830128084b1c0494c 17) 5 d3Data
def d3States := dagTrace d3Mask d3Stock 5 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNodeFast d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 1 d3States d3Moves d3Links d3Sample d3Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d3Autos _ _ _ d3Known _ d3Roots d3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d3Fact : Bound := (d3Mask, d3Stock, 6, d3Goal)

def d4Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d4Goal : Word := 0xaa00aa00aa00a800aa008000800000
def d4Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [11797, 273939, 536071, 806407, 1082883]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[23, 39, 49, 51, 53, 67, 69, 81, 97, 83, 85, 71, 65, 19, 21, 35, 37, 7, 33, 17, 3, 5, 1, 65], rfl⟩
def d4Sample : DagSample := (0x2610094402310091406270185c4a450a9142a510994402430289c0a170885c26430390c2a31129944a310a9540e45098c44663118c426532098442611190c8251089442a35128d40e47098cc4633209148243029142231108c446271289c06430389c0e170985c2a17, 47)
def d4Links : DagLinks := dagLookupLinks 0x97e097e097e097e097e097e097e097e097e097e097e097e097e097c197a197a097629760976097609760976097609760976097609760976097609760976097609760976097609760976097609760976097609760976097609760974197409740974097409740974097409740974097409740974097409740974097409740974097409740974097409740974097219720970196e196e096e096c196c09682966196609660966095e495e095e095e095e095e095e095a2958195809580958095429521950195009500950095009500950095009500950095009500950095009500950095009500950095009500950095009500950094a394a094a094a0948194809480948094809461946094609460946094609460946094609460944194409440944094409440944094409440944094409440944094409440944094409440944094409440944094409440944094409440944094409440944094409440944094409440944094219401940094009400940094009400940094009400940094009400940094009400940093a393a093a093a093a09381938093809380938093809361936093609360936093609360934193409340934093409340934093409340934093409340934093409340934093409340934093409340934093409340934093409340934093219301930093009300930093009300930093009300930093009300930093009284928092809280928092809280928092429240924092409240924092409240924092409240924092409240924092409240924092409240924092219201920092009200920092009200920092009200920092009200920092009200920092009200920092009200920092009200920092009200920092009200920092009200920092009200920091659141912190c3906390418fe38fa28fa08ec78e828e808dc68d828d808cc68cc08cc08c638c608c608c608c608c418c408c218c208c208b858b808b808b808b808b618b608b418b408b408b408b408aa58a628a608a418a2189c38963890388e188e088a287c7876387228720866686228620856685418502848484618403840083a383a083a0832482c382a18281814a812180c37fc87f827f047ea37ea07e057da37da07d057d007d007d007ca37ca07c437c407c407c407c407c217c207c017c007c007b657b607b037b007a657a607a607a607a607a417a407a217a207a207a0179e179c179a17981796179607922780977a3774376e37664766076607622754775407502742773c37382734272677260722271a471a071817180714271407102710071007100710071007100710070c270c070c070c070c070c07082700470006fc26fc06fa16fa06f626f036f006f006f006f006f006f006f006ec26ec06e826e806e806e806e806e806e616e036e006e006e006e006e006e006e006de16de06dc16dc06dc06dc06d256d206cc36cc06c256c206bc36ba16b246b206a856a806a806a806a616a606a416a406a406a406a216a0169e169c169a16981698069426829680167a3674366e3668366046600660065c264e764e064a263c76382634262676203620061c2614461406121612060e260e060e060e060a260a060a060a060a060a060a060a060626060606060606060606060225fa45fa05f625f605f415f405f405f405f025ea35ea05ea05ea05ea05ea05ea05ea05e625e605e225e205e205e015de15dc15da15da05d055ce15ce05cc15cc05ca15c625c605c225c015be15bc15ba15b815b615ae45ac15aa15aa05a245a0159e159e059e058aa580557c257c057825780574257215720572057205720570156a356a056a056a056a056a056a056a056a056a056815680566156605660566055c555c05563556054c554c05463544153c453c05325530152a352a052a052a052a052a0520552005200520051e151e051c151c051c051c051254eb44afe4893461443943fde3d733af4389335f533742fbe2d532ab5287226ae247222ae20341c7e1a1317751532136e11320f6e0d320a3807b403fe003e0001 0xb780a16e8142de01c5ba020b718a16e31a2dc6345b9260b6a4d16c98e2d801c5b7268b6e4b16d3102d431459a010b64cd16b8082d93285b0668b5c0416c1942d70285ac650b54c71678082d60305aa060b3c0c16a31a2d46285a6050b48071678082d30305a4060b3c0c1688062d000c5a2650b40c716701a2cf01059e060b3809166b1a2cd628531268ac59014cb1a2cc31c596038930cd0ff81a2c7934584c68af4cd162b142c0328576050b118a1650122c9018590018b0cc715f80e2c7c3858d258b158d96231aaba6204666287180216198e2be01c585870b064b16031b2b96204e26287140215f98e2be01c57b870af24b15db1b2b86204e06288c80215d49a2b9634570668adc0615b18c26ec3846125870d880d818a1af00856a648ad189158ca029663452ec50accca1590142b1c3c52ac5090cca0fb0142af94054ec50a84ca1533142a0328560050ab58a15218e29e01c558c68aa0c715180e2afc3855d258ab58d95631aa7962045e628708021558182aa018552018aa0cd1510082a7c3854d258a958815219b278314382010a8ccd1510082a1c38541258a7d8814f19b27731445c010a4e4c14e99e29c03c533268a5d8d14d99a29a034525260a664f14c31e29563452f278a598f14ab1a293c40504c509f0ca14a01428e940502c509ecca146b2028c640527870a4a4b148b1b290635516c68a218814218f22c3144fe03c6fc02148b142909345066389f807147e1c28e92c51ac54a318a545b142766204566286f80214518e28901c511268a1c0f14300c28500c508c68a0cd013e808282c38503258a018813a98a1bd0084fec689f8d013e80827cc384f72589e98813a18a22a0084f32689e18a13b9942769404eac509d0ca13980c2723184dd8708a24b0ddb101b031435c0109c58a13819426f0284dd87089e4b0dd3101af31435c0109b4c913631226b0104d467892cca13499e24231c4d06787a4c70f500e26ac384d32589a18813219924a32a48263c8e4c5103808a670084c6c809798d12a98e25d6344a863899807130b1a25331c4ca038980ca12d98e26403c4a202097cca12b808263c384c52589858813019b2383143cc01a6e00212f99a2560104bd8709764b12e31025b33646e628794034db80425a0304b20489600312b81a2560283ac6307900312ae1c25492c4a6c40948c512881b21f00e46c0109418f12781e24c93449cc6892ccd12681a24c93c47c650900c7125c9e24a03c49265092004123c9e24603c48b26890d8a12119424402847e668900ca121b1e24263c4820789018c11fb1223e33047a6688f00411d9a023a0104726788e18d11bb1423631c46a0208d00411861c22892c36ac406c0c50d68042336284646508c40a11861c22792c368c406bcc50d680422f63445c6388b40711631222c934456c808a8c711480e228c3844f2586cd880d718a1ad00844c0388940711200e22363c3fc0508898f0fa80e22163c3ce0387a004111e1c22292c442c40880c510d0191fd02a3e803c87c048e600421e03c43268084ccd1061942123344166508740410b99a20a328438020858cd10819421b0104346788540a10780e2080104280508380710ce1c21892c42ec40858c510a81b1e300e3960108500d10680e213c384252588458810818a20f0363c401c728020ea80c1e100c41c0688340a10661c20b92c414c40824c510401b20700e3920108180c102812204018406c78808cf0ffc9a2016344006687f80d0ffc9e1f10283e60387fa4f0fe81e1fc0283f60387ea4f0fc99e1f89343ecc507dcca0fa8141f20343e60507d98f0fab1e1f403c3e6c607c9890f89981f00343de0387b8100f680e1e03183be630778030ee98c1ec6343d6c507a8c70f400e1dc00c3b6018768030ec98c1ea33c3d20787a0cf0f381e1e06283b008077d8a0eb8201de31c3bac507998d0f2b141e431c3ac03876ccd0ed1941e33343c4650784c70ea8081db3343b46507830e0efc961de62b3bac40770cc8ed9951da31e3b26287500d8e68041d89353aec6a758cf0ea81e1d40103a60687480a0e88201d002839e0807380d0e698e1cc33c396668728ca0e498e1c801c38e03870f0e0ddc961b56203606286b0020e33141c532838805070f0e0dd4961b462035e6286b0020e131a1c131c3800386fd890dfc9a1be64037a6386f0070dde1c1ba92c366c406b8c50d60041b903c3706686dcca0db0081b5c383692586cd880d698a1ac0083640386c4070d861c1af92c35cc406b4c50d6004199c4132b87a5f70e0b8ca096b93d26d2584999048f31e8d362017a6822d0cf41e18a1ab0363540646a40a8d40131a701e34c034694048d2007188c392f98705764dcaa49994492d26b25843d8dc82b198fb62b1dec4e391884693100a4337132666238cac4099387531f0ce636140c541d98a1a30373440666840acd001399f01f33c03667404cce00799b00903e01066bd10cce1c19493232726261e4b0ae32099863d2dec6a5658a49a31010e34132e67a42cca46898a0a304132c07a2800a43300783a00832be88653108c9e20986c383252586458a8c831498f628298c4a4cd880c719518d3293186503fcc946818a18b02a3140526240a049012839008311e8861f108c361f1589352a72624ca4b08531a90463119ec4027ccd44c19883831430a0846100f8c181518202630203c600068bf80917e00e2fb8725f30e0b749b96a93328725a4c64b09231b91d6331f4c563b989c71b108ce62017666e2ccccc469958803270e863e194c6c2798a8373142f606e5e80ccbc8159780272ee03e5d806cba80997400f2e601207c020b97a2171c382b92825c24f4b7c9a96e92c2d2c645a18c4abb151426201f26825b4cf47a18e8cd3141180825b00f44380e86400f06c0105afd10b561c1699422d12825064b0b3b1b1666352cac685318c8b231016331e2c463a584c707498c8cc3142c003c57c074af00e07a01906a010577d10ae62115bc3e2b5870566508ac4961576422a4c4c545894a83121406201ee66a558cc46598a08a0352aa0621cc04c318078340082a9e8854f0e0a949b1519352a12684fe4b0a7b2114e64129ac805318f8a5b1014a31e29263a520c707398c8ca31428e03c518074a280e078019066010513d10a1e1c14294228327c5024d89fc990f36291dac4a3258804319487f3250646284f81089e81f13c0362760644e80789c80d13801226e01c4db0e49ae1c1349372672664ca4b498c96122637238c664218ac81b138e2621190c402e4cdc5919989d32b12e64e1c8c7c3118d84e3150626284c00dc9781992e02b25a04e4b007c9580d92a01325201e4a00240f804127f4424d87043a50492c9e92492c1f2c8248d8f49131011b33223466241cca87918f0e13140e20824840f89001e91f03c0d40220c00208f7a211dc3823925846d9088d3208e062023266c460cd48b99a0ff33222c654454ca48a1940e9326226628184064890091110112200201580341780410ff4421d8844370f88661c10b9422152583dd8d484b1890862020e684408c98809928f131e1be6281bc0d48301886000d05c010417d108261c10392c204c6c4058d46f3101003421fe67c3f8ca8739930fd3141f8022150034168040fbf441f58703e65087c49f0f79361ed2643d64b07a3210f36201e46843c4cd87618d0eb3191ba6281b40a47801285f00d0580103bfd107761c0ed92c1d8c543ad8a46e3100ea3421d267c3a0cd8739990e63141ca022148034158040e4f441c787038a4b070b210e063e1bec6c3798c86eb150dc6260d263a178c641518a0db0421b407c3640d86c0190d702a1ac04c3540486a0070d3c391a58703464dc684998cf92d19d2583358dc663198cb62b194c4e325884643100b533716266626ccac4b19388431f0fc636134c541498a0c703718c0663140ac620138c301f18403630404c600078bf00903e0102fbd105ee1c0a394117927a2ee4b0463208ba63d172c401c4d045c19f0b733d16c6782d4c50580190af03113405420c0783400904c008169e882cf0e0594960b16201606842bcd042e98d04b31415c06c2b40d45601a0920321560542a80a45481407a02615003c29c0745300e05601a14a010293d1051e210a2c3e1438702825084fc9608a63513cc622758803799a89c3311366282681084a81309402510403c17003825004099f4413187025e4b04b31009533612866a124c504982109203e1220541e00984800f05401a11e01023bd1046e1c08c94211727c22a4d844c9908892c10ec842198803699488532510862820c1084101b07d01a0f803216c03824004081f441018701fe4b03f31007d32a0f865211cc503d82107a03e0f206c1e00c83b80f05201a0ec0101d7d103a61c0739370e52581c59083831f06f6360dcc641b58a83631306b6200d46841a4c503402105a00e0b201a16003023004067f440cd8861970e0324a18639370c52581858f83031b05f62a0bcc40174cf82e19b05b32a0b463c164c742c18e0453140ae0841580f82a81b0540320a605414809828804050f4409f87013a4b026b1004c34209667c128cd82499904832a08e64c118c782298d04404208607c1080d82081904002a07e04c0f80781e80d03cc390778700ea4dc1cc9983892d06f2580d98dc1ab1983462b066c4e0c988418b1003033705e6660b8cac1699382c31f0566360a8c541498a02803704e0660980ac1281382401f04603608804c1080782000903e01007b0e40ee1c01c93703726606a4b40cc9601863702ec660598ac0ab13814621026c40048cdc0899981032b01e64e038c7c0698d80c3150166280280dc0481980802b00e04e01807c0280d80401300601e0080240080400001f 16 5 12 10 1 7
def d4Data : Forest := fun i => decodeNode 10 22 0x72cf010b3e4c29692ca318828c328a10ca27f0289f80c2610309718a22c0308580c210328774c71dd030754091d56286fcc719901c6640919301864c03193c386424b1906366418d59031c63f0e18d92c6358d98d31c6300718cc3862a4b18a63662a4d18763461ccd187018608c61803245e1891763285c40a171c3c5c00a16bc3859a4b1666365998d5660305940616500c594cd164c3858a4b162620588cd96233458404161c3857e4b15f62057ccd95f33c5740f15d3345700d15c93c5698f15a93c5618f1586345600a155c385464b1516285424d14fc3853a4b14e62a5398a54e628538c714d01c5364d14c03c5300614c00c5318d14b34052f0e14992c52588149634520d01480105230e14692c519881469345098a14232850a50140628500ca1400184ecc61396284d0ca1340284d30e1323244b58912b0104a30e12092c481881200084800711e01c4740f11cc384624b118620460cd91833445b0e11592c455881153364540c1140244500311403444c0a113c384464b111620444c51110364458f10f03c43d8d10e03443a4f10c93c4200f1083284000410093c3e80f0fa9343e40a0f963c3d58f0f303c3cd8c0f26243c8cc0f23343a8040ea3403a0040e833c3898d0e1628384c70e1010364040d7628344ca0d10283470e0cf634334c70cd01c3364d0cb64032cc70cb01c32f0e0c992c324070c501c30c070bfc382de4b0b76202dcc50b70122dc0f0b60102d0040b30102c8cf0b1c382b64b0ad6202b4c50ad0362b40d0abc382aa4b0aa6202a8c50aa0362a80d0a80282a30e0a792c29d880a731429c0d8a700e29c0c0a6024298060a663c290cf0a463428ccd0a393c2864f09b03c26c0a09301c24e4f08d33c2364d08c3282318f08863c2100f08463020d8908333020c0d07b01c1ec1007901c1e58d0716281c4cf06b03c1accf06903c1a58d062628188c7062334178ca05e31c17b0e05992c1658ac59620164cc85932a164c78593141664d458635160cf05803c1600405803415c0a0570401540a05504014c0d05331c148cf04d334130ca04c31c1300704201c1018a03a3280e80a03ac380e18d03631c0d8070369340d19003431c0d007034c380ca4b03203c0c4cd0303280c004030c380aa4b02a6200a80702601c0930e02092c081880203140800202003607c0c81f02a07c0981f01e07c0681f01207c0381f0370780cc1e02b07809c1e01f07806c1e01307803c1e00907bd101dc380758f41d33d0740f41df440731081cc410724b01c62a0718a41c628070ca81c329070ca01c02a0700a41c028073d101bc4206f0f81b04206c0f81b02a06c0981b01e06c0681b01206c0381bc3906b0e01a0370680cc1a02b06809c1a01f06806c1a01306803c1a00906bd1019c380664f4199350664b01933d0640f419f440630e018942062504186360618d4186340618801831e060c741831c0600781801d06007018f4405f10817c3e05f0e01794205e4b01764205ccc41703105fd1016c3805a4d81693505a4d016642059904166400598f816620058c781631d058c701601e0580741601c05bd1015c380565081593e0564d8159320541081503e0540d8150320540781501a0540481500e0570e414c380524dc149330524b41492c0500dc140330500ac1402705007c1401b05004c1400f05002414f4404f0e01393d04e4b01363d04d8801303e04c0f41303c04fd1012c3804a4b01264204990412336048cd412334048ca812329048ca0123140480481201104804012f4404710811c3e0470e0119420464b011631045880113420440c411f440430e01092c0418d810635040d081033e040ca81031404004410f4403f0e00f94203e4f80f93603e4c80f92c03d9080f62003cd080f33603c0940ff4403b0e00e92c0398a80e629038d080e33e038cd80e332038c500e01103bd100dc380364b00d6420358f80d6360358c80d62a0358980d0420340f80d0360340c80d02a0340980d0120340380dc390330e00c9370324cc0c92d0324b00c6370318cc0c62b03189c0c6210318800c0370300cc0c02b03009c0c01f03006c0c01303003c0c009033d100bc3802e4f40b92c02d8f40b62002ccf80b33d02ccf00b31402fd100ac3802a4b00a620028d080a3410280d80a0350280d00a02a0280a40a0280280780a01d0280700a00802bd1009c420270f809c380265080992c0258c409620024cc40931402410809f440230e00892c02188008336020cd4080420200f80802a02007808008023d1007c3801e5080793e01e4d80793201e4b00764201d8800732501cc500704201c0d807f4401b0e00692c0198800632a018ca4060420180f8060360180c80601e01802006f440170e0059370164b0056420158f8056360158c80562a01589805620014d080531401410805f4401310c04c3801250c049370124b00463e0118d80462a0118800433e010cd80432a010c780431d010c70040420100f8040360100c80402a01009804008013d1003c3800e4b00362000cd080333e00ccd80333200cca80332600cc780331a00c1080303e00c0d80303200c0a80302600c0780301a00f0e402c3800a4dc0293300a4b40292c0098dc026330098ac0262700988402620008cdc02333008cac02327008c7c0231b008c54023140080dc020330080ac0202700807c0201b00804c0200f0080240200800b0e401c380064dc019330064b40192c0058dc016330058ac0162700588401620004cdc01333004cac01327004c7c0131b004c54013140040dc010330040ac0102700407c0101b00404c0100f0040240100800407c00 i
def d4Tags := dagTraceTagged d4Mask 47 (dagTagBases d4Stock 0x69f1ad7e4e10a810e76363d0c9996b1ec61c7c71600e537861f8148747f 0x240c000200633121c0038d290c840c0e67e00e116862187c8705e 47) 8 d4Data
def d4States := dagTrace d4Mask d4Stock 8 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNodeFast d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 735 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 8 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 735 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_0 : treeBlock 0 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_32 : treeBlock 32 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_64 : treeBlock 64 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_96 : treeBlock 96 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_128 : treeBlock 128 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_160 : treeBlock 160 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_192 : treeBlock 192 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_224 : treeBlock 224 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_256 : treeBlock 256 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_288 : treeBlock 288 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_320 : treeBlock 320 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_352 : treeBlock 352 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_384 : treeBlock 384 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_416 : treeBlock 416 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_448 : treeBlock 448 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_480 : treeBlock 480 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_512 : treeBlock 512 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_544 : treeBlock 544 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_576 : treeBlock 576 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_608 : treeBlock 608 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_640 : treeBlock 640 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_672 : treeBlock 672 32 d4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Blk_704 : treeBlock 704 31 d4Check = true := by decide +kernel
theorem d4Mrg_0_0 : treeBlock 0 64 d4Check = true := @treeBlock_merge 0 32 32 d4Check d4Blk_0 d4Blk_32
theorem d4Mrg_0_64 : treeBlock 64 64 d4Check = true := @treeBlock_merge 64 32 32 d4Check d4Blk_64 d4Blk_96
theorem d4Mrg_0_128 : treeBlock 128 64 d4Check = true := @treeBlock_merge 128 32 32 d4Check d4Blk_128 d4Blk_160
theorem d4Mrg_0_192 : treeBlock 192 64 d4Check = true := @treeBlock_merge 192 32 32 d4Check d4Blk_192 d4Blk_224
theorem d4Mrg_0_256 : treeBlock 256 64 d4Check = true := @treeBlock_merge 256 32 32 d4Check d4Blk_256 d4Blk_288
theorem d4Mrg_0_320 : treeBlock 320 64 d4Check = true := @treeBlock_merge 320 32 32 d4Check d4Blk_320 d4Blk_352
theorem d4Mrg_0_384 : treeBlock 384 64 d4Check = true := @treeBlock_merge 384 32 32 d4Check d4Blk_384 d4Blk_416
theorem d4Mrg_0_448 : treeBlock 448 64 d4Check = true := @treeBlock_merge 448 32 32 d4Check d4Blk_448 d4Blk_480
theorem d4Mrg_0_512 : treeBlock 512 64 d4Check = true := @treeBlock_merge 512 32 32 d4Check d4Blk_512 d4Blk_544
theorem d4Mrg_0_576 : treeBlock 576 64 d4Check = true := @treeBlock_merge 576 32 32 d4Check d4Blk_576 d4Blk_608
theorem d4Mrg_0_640 : treeBlock 640 64 d4Check = true := @treeBlock_merge 640 32 32 d4Check d4Blk_640 d4Blk_672
theorem d4Mrg_1_0 : treeBlock 0 128 d4Check = true := @treeBlock_merge 0 64 64 d4Check d4Mrg_0_0 d4Mrg_0_64
theorem d4Mrg_1_128 : treeBlock 128 128 d4Check = true := @treeBlock_merge 128 64 64 d4Check d4Mrg_0_128 d4Mrg_0_192
theorem d4Mrg_1_256 : treeBlock 256 128 d4Check = true := @treeBlock_merge 256 64 64 d4Check d4Mrg_0_256 d4Mrg_0_320
theorem d4Mrg_1_384 : treeBlock 384 128 d4Check = true := @treeBlock_merge 384 64 64 d4Check d4Mrg_0_384 d4Mrg_0_448
theorem d4Mrg_1_512 : treeBlock 512 128 d4Check = true := @treeBlock_merge 512 64 64 d4Check d4Mrg_0_512 d4Mrg_0_576
theorem d4Mrg_1_640 : treeBlock 640 95 d4Check = true := @treeBlock_merge 640 64 31 d4Check d4Mrg_0_640 d4Blk_704
theorem d4Mrg_2_0 : treeBlock 0 256 d4Check = true := @treeBlock_merge 0 128 128 d4Check d4Mrg_1_0 d4Mrg_1_128
theorem d4Mrg_2_256 : treeBlock 256 256 d4Check = true := @treeBlock_merge 256 128 128 d4Check d4Mrg_1_256 d4Mrg_1_384
theorem d4Mrg_2_512 : treeBlock 512 223 d4Check = true := @treeBlock_merge 512 128 95 d4Check d4Mrg_1_512 d4Mrg_1_640
theorem d4Mrg_3_0 : treeBlock 0 512 d4Check = true := @treeBlock_merge 0 256 256 d4Check d4Mrg_2_0 d4Mrg_2_256
theorem d4Mrg_4_0 : treeBlock 0 735 d4Check = true := @treeBlock_merge 0 512 223 d4Check d4Mrg_3_0 d4Mrg_2_512
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 735 d4States d4Moves d4Links 0) d4Stock 8 = true := d4RootAll
theorem d4Known : Known d4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Lower : Lower d4Mask d4Stock d4Goal 9 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d4Autos _ _ _ d4Known _ d4Roots d4Mrg_4_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d4Fact : Bound := (d4Mask, d4Stock, 9, d4Goal)

def d5Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
def d5Goal : Word := 0xaaaa0000aaa80000aa8000000000
def d5Stock : List Word := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [20005, 282147, 545313, 806407, 1082883]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[39, 41, 43, 45, 67, 69, 73, 97, 47, 75, 77, 79, 65, 37, 35, 13, 15, 33, 7, 9, 11, 5, 3, 1], rfl⟩
def d5Sample : DagSample := (0x16430789c0e43068a44a65128a41a4d0391416291198c46290592c8261109844643049241a2d209240e47058ac4a2d029141229118ac82452090c06430389c42291189c4a27, 31)
def d5Links : DagLinks := dagLookupLinks 0x910244091024409102440910244091024409102440910244091024409102440910244091023c28e063418d023408d023408d023408c063008c023008b062818906240870a1c087021c087021c0870218186021808602180850610183060c0810a04081020407d11f407d01f017b05ec07b01ec07b01ec07b01ec07b01d07710db836e019c765098836201745591148751053834e013804d050ca42050803b1ce81370cdc03700d812c28ac12a04a0228008470180001 0x6531c6201c61010640106601c6031c5f31c5e31c65334640106331c6031c5f31c5d31c62334610106092c5f6205e3145d0085c01c5c01055c384c92c4462a3d6203432a27314210085b63c5a33c5903c58628573285602855c384b92c4362a3c6203332a26314210084131c3101c546345331c5201c51640403285031c300284f01c3f6282f3284e0184d00c4cc384b92c3b620253144a0194900d210084803c4733446328450102d01c44c384392c4262041336403263f3142e012350112c010240083e0103dc383c92c3b6202b31e233143a01e210083933c38034370283601c3531c34c383392c3262031336303262f3142e0122d0112c0102b0082a01c2900c2931c2802827c382692c256202431e233142201e2100820c391fc381e9371d9331c92d1b92c1a637196331862b17627166211562014337133331232b113271031f0f31e0e31b0d3150c3140b0370a0330902b080270701f0601e0501b040130300f02009010080001f 14 6 12 7 1 8
def d5Data : Forest := fun i => decodeNode 7 19 0x3924cd208084131c74668c40418c962d6205a628b402168082963c3e6787c0f0fb141e3283c0507b0e0e31a1a31c3403869900c18e1801c300305c030be1c1692c2c03258034b01e153342865050040a61c1092c20c4040cd8819310314200203f0e06c960d6201a03c34cf0601a0b028160382cc70461c0792c0ec401ccd83993073140e0241c0443808070080e03818c70201404c380525809880118f023140403c08020161c81c380326e064cc0c968192c02c6e058cc0b158162702c4205880099b813330265604c9c098f8131e0263604c54098a0103702066040ac08138101f0203c0406c08098100f0201204020080f80 i
def d5Tags := dagTraceTagged d5Mask 31 (dagTagBases d5Stock 0x55afb2705cec9b1e2d63b6112c02b25f02918bb 0x420600c66090fa5232401fc02b04f0f9189a 31) 7 d5Data
def d5States := dagTrace d5Mask d5Stock 7 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNodeFast d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 103 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 7 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 103 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 32 d5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_32 : treeBlock 32 32 d5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_64 : treeBlock 64 32 d5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_96 : treeBlock 96 7 d5Check = true := by decide +kernel
theorem d5Mrg_0_0 : treeBlock 0 64 d5Check = true := @treeBlock_merge 0 32 32 d5Check d5Blk_0 d5Blk_32
theorem d5Mrg_0_64 : treeBlock 64 39 d5Check = true := @treeBlock_merge 64 32 7 d5Check d5Blk_64 d5Blk_96
theorem d5Mrg_1_0 : treeBlock 0 103 d5Check = true := @treeBlock_merge 0 64 39 d5Check d5Mrg_0_0 d5Mrg_0_64
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 103 d5States d5Moves d5Links 0) d5Stock 7 = true := d5RootAll
theorem d5Known : Known d5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Lower : Lower d5Mask d5Stock d5Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d5Autos _ _ _ d5Known _ d5Roots d5Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d5Fact : Bound := (d5Mask, d5Stock, 8, d5Goal)

def d6Mask : Word := 0xaaaaaaaa00000000aaaaaaaa
def d6Goal : Word := 0xaaaaaaa80000000080800000
def d6Stock : List Word := [0x888888880000000088888888, 0xa0a0a0a000000000a0a0a0a0, 0xaa00aa0000000000aa00aa00, 0xaaaa000000000000aaaa0000, 0xaaaaaaaa0000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [11797, 273939, 561729, 798215, 1082883]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[23, 31, 67, 69, 73, 81, 75, 77, 79, 71, 83, 85, 65, 15, 19, 21, 27, 29, 7, 17, 3, 9, 25, 11], rfl⟩
def d6Sample : DagSample := (0x2251049240e472094482452090c0a450787c361f0e87c06430385c82490985c2a17, 15)
def d6Links : DagLinks := dagLookupLinks 0xd0d0d0d0d0a3a0a0a0a0a0a01901 0xc628598e280713870892c3b19198a8ac40431d198a080742010001f 8 4 12 4 1 6
def d6Data : Forest := fun i => decodeNode 4 16 0x628831c801c8c38192c1632162a1620131d1314101d1008101f0 i
def d6Tags := dagTraceTagged d6Mask 15 (dagTagBases d6Stock 0x7f1491d68390af592fb 0xe0480c683808d490da 15) 6 d6Data
def d6States := dagTrace d6Mask d6Stock 6 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNodeFast d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 13 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 6 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 13 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Blk_0 : treeBlock 0 13 d6Check = true := by decide +kernel
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 13 d6States d6Moves d6Links 0) d6Stock 6 = true := d6RootAll
theorem d6Known : Known d6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Lower : Lower d6Mask d6Stock d6Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d6Autos _ _ _ d6Known _ d6Roots d6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d6Fact : Bound := (d6Mask, d6Stock, 7, d6Goal)

def d7Mask : Word := 0xaaaaaaaaaaaaaaaa
def d7Goal : Word := 0xaaaaaa8080800000
def d7Stock : List Word := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def d7Witnesses := unpackWitnesses d7Stock [11797, 273939, 545313, 798215, 1068551]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[23, 31, 39, 41, 43, 45, 49, 51, 53, 47, 57, 59, 35, 37, 19, 21, 27, 29, 33, 7, 15, 9, 17, 11], rfl⟩
def d7Sample : DagSample := (0xd8a41a2d118cc162b108c44a2d1189c4a27048a41e1f118ac361f0e87c0e270385c42290985c2a17, 18)
def d7Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d7Data : Forest := fun i => decodeNode 1 6 0x67e i
def d7Tags := dagTraceTagged d7Mask 18 (dagTagBases d7Stock 0x3fe94285af53e4475eccdfb 0xbc848018f4360454e6c9da 18) 5 d7Data
def d7States := dagTrace d7Mask d7Stock 5 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNodeFast d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 2 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 5 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 2 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 2 d7Check = true := by decide +kernel
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 2 d7States d7Moves d7Links 0) d7Stock 5 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d7Autos _ _ _ d7Known _ d7Roots d7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d7Fact : Bound := (d7Mask, d7Stock, 6, d7Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaaaaaaaaaaa8aaaaaa8080800000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [11797, 273939, 545313, 798215, 1068551, 1345027]
def c1Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact, d6Fact, d7Fact]
def c1Chart : Option RowChart := some ⟨[23, 31, 39, 41, 43, 45, 49, 51, 53, 67, 69, 73, 65, 37, 35, 21, 27, 29, 33, 7, 15, 19, 17, 11], rfl⟩
def c1Sample : DagSample := (0x49241a2d118cc82492091482430391c162b108c44a2d1189c4a270291412290787c462b0d87c3a1f0190c0e270385c42290985c2a17, 24)
def c1Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c1Data : Forest := fun i => decodeNode 1 2 0x0 i
def c1Tags := dagTraceTagged c1Mask 24 (dagTagBases c1Stock 0x9e082061f5142082cbd147c44a7adb2733fb 0x1c000020f1040000c3c106c0425a592323ba 24) 9 c1Data
def c1States := dagTrace c1Mask c1Stock 9 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNodeFast c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 0 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 9 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 0 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
theorem c1Blk_0 : treeBlock 0 0 c1Check = true := rfl
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 0 c1States c1Moves c1Links 0) c1Stock 9 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d7Lower) d6Lower) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 10 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c1Autos _ _ _ c1Known _ c1Roots c1Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 10, c1Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333322333333203333330000000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [35396, 297537, 544800, 811040, 1069064, 1346053]
def c2Cuts : List Bound := []
def c2Chart : Option RowChart := some ⟨[69, 97, 44, 45, 48, 49, 52, 53, 40, 72, 73, 76, 65, 37, 33, 68, 96, 100, 20, 21, 24, 25, 28, 29], rfl⟩
def c2Sample : DagSample := (0x4a450a9148261061301a2d128d44a2d04924182c120d0482c321941048048a44231108a4c061029141028100c04028209148845, 23)
def c2Links : DagLinks := dagLookupLinks 0x119 0x38a003f 3 1 11 2 1 3
def c2Data : Forest := fun i => decodeNode 1 12 0xc5107e i
def c2Tags := dagTraceTagged c2Mask 23 (dagTagBases c2Stock 0x3c4631977bdc044210375a537bc11f78be3 0x80421c339cc4000003318437bc10f783a2 23) 6 c2Data
def c2States := dagTrace c2Mask c2Stock 6 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNodeFast c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 2 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 6 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 2 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Blk_0 : treeBlock 0 2 c2Check = true := by decide +kernel
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 2 c2States c2Moves c2Links 0) c2Stock 6 = true := c2RootAll
theorem c2Known : Known c2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c2Autos _ _ _ c2Known _ c2Roots c2Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c2Fact : Bound := (c2Mask, c2Stock, 7, c2Goal)

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccccc8cccccc88ccccccc0c0c00000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [34370, 273426, 545826, 797702, 1068038, 1345027]
def c3Cuts : List Bound := []
def c3Chart : Option RowChart := some ⟨[22, 23, 30, 31, 38, 39, 42, 43, 50, 51, 67, 71, 35, 70, 98, 18, 19, 26, 27, 34, 7, 66, 14, 15], rfl⟩
def c3Sample : DagSample := (0x8c52118c88c661198c8c2621148245223058243231198443211098164b058ac1e1f23138361f05128142a07078844a0d078c4630391c0e270385c462b0985c8c470190c0c2603058442a090588443, 35)
def c3Links : DagLinks := dagLookupLinks 0xd86c34391c0dc6e170b85c2a550994c2613089441e4f0783c03c01 0x1662858cc15334558a1362850cf1363648c65293444d0100283c070ef44370e0c9372e4b0a62a2588083371ccac632714c50403e0c0a8201e04020003f 9 4 12 5 1 6
def c3Data : Forest := fun i => decodeNode 5 17 0x198518a24678d6365c9a1cd00e050501c2fa2070e0326e192c0b1505880266e132b099384c50207c102a080f04020207e0 i
def c3Tags := dagTraceTagged c3Mask 35 (dagTagBases c3Stock 0x2d9252c30bc7a11514c7a294514001ff8410a54e576d080741fe1 0x2b5042820a83801104028084104001de8002a40c472c280740fa0 35) 7 c3Data
def c3States := dagTrace c3Mask c3Stock 7 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNodeFast c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 23 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 7 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 23 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_0 : treeBlock 0 23 c3Check = true := by decide +kernel
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 23 c3States c3Moves c3Links 0) c3Stock 7 = true := c3RootAll
theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c3Autos _ _ _ c3Known _ c3Roots c3Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c3Fact : Bound := (c3Mask, c3Stock, 8, c3Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def c4Goal : Word := 0xf0f0f0a0f0f0f080f0f0f0000000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [34370, 296513, 544800, 811040, 1069064, 1345027]
def c4Cuts : List Bound := []
def c4Chart : Option RowChart := some ⟨[67, 97, 42, 43, 48, 49, 50, 51, 40, 72, 73, 74, 65, 35, 33, 66, 96, 98, 18, 19, 24, 25, 26, 27], rfl⟩
def c4Sample : DagSample := (0x46430990c826105128162b118cc462b04924142a110c8442a3118c1048048a44231108a4c0610190c1028100c040282090c8443, 23)
def c4Links : DagLinks := dagLookupLinks 0x119 0x38a003f 3 1 11 2 1 3
def c4Data : Forest := fun i => decodeNode 1 12 0xc5107e i
def c4Tags := dagTraceTagged c4Mask 23 (dagTagBases c4Stock 0x3c4631977bdc044210375a537bc11f78be3 0x80421c339cc4000003318437bc10f783a2 23) 6 c4Data
def c4States := dagTrace c4Mask c4Stock 6 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNodeFast c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 2 c4States c4Moves c4Links c4Sample c4Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c4Autos _ _ _ c4Known _ c4Roots c4Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c4Fact : Bound := (c4Mask, c4Stock, 7, c4Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0e0f0f0f0a0f0f0f0c0c0c00000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [35396, 273428, 546852, 797702, 1068038, 1346053]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[22, 23, 30, 31, 38, 39, 44, 45, 52, 53, 69, 71, 37, 70, 100, 20, 21, 28, 29, 36, 7, 68, 14, 15], rfl⟩
def c5Sample : DagSample := (0x8c54128d08c66129948c26221502854230582834321984834120981a4d068b41e1f231383a1f06130182c07078884c0e078c8650391c0e270385c4a2d0a85c8c47029140c2603058482c0a0588845, 35)
def c5Links : DagLinks := dagLookupLinks 0xd86c34391c0dc6e170b85c2a550994c2613089441e4f0783c03c01 0x1662858cc15334558a1362850cf1363648c65293444d0100283c070ef44370e0c9372e4b0a62a2588083371ccac632714c50403e0c0a8201e04020003f 9 4 12 5 1 6
def c5Data : Forest := fun i => decodeNode 5 17 0x198518a24678d6365c9a1cd00e050501c2fa2070e0326e192c0b1505880266e132b099384c50207c102a080f04020207e0 i
def c5Tags := dagTraceTagged c5Mask 35 (dagTagBases c5Stock 0x2d9252c30bc7a11514c7a294514001ff8410a54e576d080741fe1 0x2b5042820a83801104028084104001de8002a40c472c280740fa0 35) 7 c5Data
def c5States := dagTrace c5Mask c5Stock 7 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNodeFast c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 23 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 7 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 23 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 23 c5Check = true := by decide +kernel
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 23 c5States c5Moves c5Links 0) c5Stock 7 = true := c5RootAll
theorem c5Known : Known c5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c5Autos _ _ _ c5Known _ c5Roots c5Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c5Fact : Bound := (c5Mask, c5Stock, 8, c5Goal)

def d8Mask : Word := 0x550055005500550055005500550055
def d8Goal : Word := 0x550040005500000055004000400000
def d8Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [11284, 273426, 535558, 805894, 1089552]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[22, 38, 102, 50, 52, 80, 82, 84, 48, 86, 112, 114, 18, 20, 6, 16, 34, 36, 70, 98, 100, 68, 32, 96], rfl⟩
def d8Sample : DagSample := (0x230982834120d02854090c8443231198c866091482030100c04426120982050030980c16090582816, 18)
def d8Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d8Data : Forest := fun i => decodeNode 1 6 0x67e i
def d8Tags := dagTraceTagged d8Mask 18 (dagTagBases d8Stock 0x4e10ef7a1f397f31be3e6f 0x20c00273816313f10b63a4e 18) 5 d8Data
def d8States := dagTrace d8Mask d8Stock 5 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNodeFast d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 2 d8States d8Moves d8Links d8Sample d8Tags
def d8RootAt (token : Nat) : Bool :=
  let s := rootState d8Stock 5 token
  !dagAllowedRoot d8Witnesses s.2.1 || dagLocal d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) s ||
  dagRef 2 d8States d8Moves d8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8RootAll : treeBlock 0 32 d8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Blk_0 : treeBlock 0 2 d8Check = true := by decide +kernel
theorem d8Roots : dagCheckRoots d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) d8Witnesses (dagRef 2 d8States d8Moves d8Links 0) d8Stock 5 = true := d8RootAll
theorem d8Known : Known d8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8Lower : Lower d8Mask d8Stock d8Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d8Autos _ _ _ d8Known _ d8Roots d8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d8Fact : Bound := (d8Mask, d8Stock, 6, d8Goal)

def d9Mask : Word := 0x330033003300330033003300330033
def d9Goal : Word := 0x330022003300200033000000000000
def d9Stock : List Word := [0x220022002200220022002200220022, 0x300030003000300030003000300030, 0x330000003300000033000000330000, 0x330033000000000033003300000000, 0x330033003300330000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [35396, 297537, 548896, 811024, 1083909]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[69, 97, 52, 53, 48, 80, 81, 84, 49, 101, 85, 112, 65, 17, 20, 21, 33, 37, 16, 68, 96, 100, 5, 36], rfl⟩
def d9Sample : DagSample := (0x1291482610a1502a35128d422510a0d04834321942050088c44231301840a45080c04030209148845, 18)
def d9Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d9Data : Forest := fun i => decodeNode 1 6 0x3e i
def d9Tags := dagTraceTagged d9Mask 18 (dagTagBases d9Stock 0x393335bbb0fdccbb84f72f3 0x1022389990d988bb84770d2 18) 5 d9Data
def d9States := dagTrace d9Mask d9Stock 5 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNodeFast d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 1 d9States d9Moves d9Links d9Sample d9Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d9Autos _ _ _ d9Known _ d9Roots d9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d9Fact : Bound := (d9Mask, d9Stock, 6, d9Goal)

def d10Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc
def d10Goal : Word := 0xcc00c800cc008800cc00c000c00000
def d10Stock : List Word := [0x880088008800880088008800880088, 0xc000c000c000c000c000c000c000c0, 0xcc000000cc000000cc000000cc0000, 0xcc00cc0000000000cc00cc00000000, 0xcc00cc00cc00cc0000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [34370, 273426, 535558, 805894, 1082883]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[22, 23, 38, 39, 50, 51, 67, 71, 82, 99, 102, 83, 7, 18, 19, 35, 70, 98, 66, 34, 6, 3, 2, 7], rfl⟩
def d10Sample : DagSample := (0x231984663230988452311982653098cc46331189c2452090c8443211098c4630391c0e270385c26172311c0643030980c16090588443, 24)
def d10Links : DagLinks := dagLookupLinks 0x142850a1428498300781 0x1203886303e1c1a4b0ac4043141819080782010001f 7 3 12 4 1 5
def d10Data : Forest := fun i => decodeNode 3 15 0x723183c383258588098a1032203c402080f8 i
def d10Tags := dagTraceTagged d10Mask 24 (dagTagBases d10Stock 0xdc4631ebbd081770c6a88bee4787f1 0xb80421499c00066042a003ac4783d0 24) 6 d10Data
def d10States := dagTrace d10Mask d10Stock 6 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNodeFast d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 10 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 6 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 10 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 10 d10Check = true := by decide +kernel
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 10 d10States d10Moves d10Links 0) d10Stock 6 = true := d10RootAll
theorem d10Known : Known d10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Lower : Lower d10Mask d10Stock d10Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d10Autos _ _ _ d10Known _ d10Roots d10Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d10Fact : Bound := (d10Mask, d10Stock, 7, d10Goal)

def d11Mask : Word := 0xf000f000f000f000f000f000f000f
def d11Goal : Word := 0xf000a000f0008000f000000000000
def d11Stock : List Word := [0xa000a000a000a000a000a000a000a, 0xc000c000c000c000c000c000c000c, 0xf0000000f0000000f0000000f0000, 0xf000f00000000000f000f00000000, 0xf000f000f000f0000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [34370, 296513, 548896, 811024, 1082883]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[67, 97, 50, 51, 48, 80, 81, 82, 49, 99, 83, 112, 65, 17, 18, 19, 33, 35, 16, 66, 96, 98, 3, 34], rfl⟩
def d11Sample : DagSample := (0x1190c8261091482633118cc2251090c844323118c2050088c44231301840643080c040302090c8443, 18)
def d11Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d11Data : Forest := fun i => decodeNode 1 6 0x3e i
def d11Tags := dagTraceTagged d11Mask 18 (dagTagBases d11Stock 0x393335bbb0fdccbb84f72f3 0x1022389990d988bb84770d2 18) 5 d11Data
def d11States := dagTrace d11Mask d11Stock 5 d11Data
def d11MoveCert : List (DagMoveRecord 128) := []
def d11Moves := dagMoves d11MoveCert
theorem d11Autos : DagMovesOK d11Mask d11Goal 128 d11Moves := dagMovesOfCheck (by decide +kernel)
def d11Check := dagCheckNodeFast d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) 1 d11States d11Moves d11Links d11Sample d11Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d11Autos _ _ _ d11Known _ d11Roots d11Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d11Fact : Bound := (d11Mask, d11Stock, 6, d11Goal)

def d12Mask : Word := 0xf000f000f000f000f000f000f000f0
def d12Goal : Word := 0xf000e000f000a000f000c000c00000
def d12Stock : List Word := [0xa000a000a000a000a000a000a000a0, 0xc000c000c000c000c000c000c000c0, 0xf0000000f0000000f0000000f00000, 0xf000f00000000000f000f000000000, 0xf000f000f000f00000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [35396, 273428, 535558, 805894, 1083909]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[22, 23, 38, 39, 52, 53, 69, 71, 84, 101, 102, 85, 7, 20, 21, 37, 70, 100, 68, 36, 6, 5, 4, 7], rfl⟩
def d12Sample : DagSample := (0x231984a65230988854321982a550a8d44a351289c28540a0d0483412098c8650391c0e270385c2a172311c0a45030980c160a0588845, 24)
def d12Links : DagLinks := dagLookupLinks 0x142850a1428498300781 0x1203886303e1c1a4b0ac4043141819080782010001f 7 3 12 4 1 5
def d12Data : Forest := fun i => decodeNode 3 15 0x723183c383258588098a1032203c402080f8 i
def d12Tags := dagTraceTagged d12Mask 24 (dagTagBases d12Stock 0xdc4631ebbd081770c6a88bee4787f1 0xb80421499c00066042a003ac4783d0 24) 6 d12Data
def d12States := dagTrace d12Mask d12Stock 6 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNodeFast d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 10 d12States d12Moves d12Links d12Sample d12Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d12Autos _ _ _ d12Known _ d12Roots d12Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d12Fact : Bound := (d12Mask, d12Stock, 7, d12Goal)

def d13Mask : Word := 0xff000000ff000000ff000000ff
def d13Goal : Word := 0xea000000a8000000c000000000
def d13Stock : List Word := [0xaa000000aa000000aa000000aa, 0xcc000000cc000000cc000000cc, 0xf0000000f0000000f0000000f0, 0xff00000000000000ff00000000, 0xff000000ff0000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [34370, 281636, 543778, 805894, 1082883]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[38, 39, 67, 69, 97, 102, 99, 101, 71, 103, 38, 39, 65, 35, 37, 7, 70, 98, 100, 36, 6, 3, 66, 68], rfl⟩
def d13Sample : DagSample := (0x109848c6631198c866301840e472098482452090c8c47029140e271189c4a27221140643030984426120988443, 20)
def d13Links : DagLinks := dagLookupLinks 0x201008040200f170b45a0d04a2403001 0x61982ccc14660c92c5b1028c5120108c383c9619880a62840321818880c02010001f 9 4 12 4 1 6
def d13Data : Forest := fun i => decodeNode 2 14 0x24b3620cc53008f0e192c588131440c903140c1008407c i
def d13Tags := dagTraceTagged d13Mask 20 (dagTagBases d13Stock 0xffe31fa1ce757ee74ddf8fff1 0x7bc21b80c65476a6459d87bd0 20) 6 d13Data
def d13States := dagTrace d13Mask d13Stock 6 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNodeFast d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 13 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 6 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 13 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Blk_0 : treeBlock 0 13 d13Check = true := by decide +kernel
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 13 d13States d13Moves d13Links 0) d13Stock 6 = true := d13RootAll
theorem d13Known : Known d13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Lower : Lower d13Mask d13Stock d13Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d13Autos _ _ _ d13Known _ d13Roots d13Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d13Fact : Bound := (d13Mask, d13Stock, 7, d13Goal)

def d14Mask : Word := 0xff00ff0000000000ff00ff
def d14Goal : Word := 0xff00a80000000000c00000
def d14Stock : List Word := [0xaa00aa0000000000aa00aa, 0xcc00cc0000000000cc00cc, 0xf000f00000000000f000f0, 0xff00000000000000ff0000, 0xff00ff0000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [34370, 273428, 535570, 797702, 1082883]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[22, 23, 67, 69, 71, 80, 81, 82, 84, 83, 85, 86, 65, 18, 19, 20, 21, 7, 66, 68, 70, 16, 64, 17], rfl⟩
def d14Sample : DagSample := (0x2050209440e472014082452090c8c47029140e170985c2a172211406430305824160a0588443, 17)
def d14Links : DagLinks := dagLookupLinks 0x244891224488300781 0x89303e1c1a4b0ac4043141819080a82010001f 7 3 12 4 1 5
def d14Data : Forest := fun i => decodeNode 2 14 0x24c3c3864b16204c5103240a9008407c i
def d14Tags := dagTraceTagged d14Mask 17 (dagTagBases d14Stock 0x1fe31d0e715fb89bbedff1 0xbc21806311da88b3adbd0 17) 6 d14Data
def d14States := dagTrace d14Mask d14Stock 6 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNodeFast d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 9 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 6 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 9 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 9 d14Check = true := by decide +kernel
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 9 d14States d14Moves d14Links 0) d14Stock 6 = true := d14RootAll
theorem d14Known : Known d14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Lower : Lower d14Mask d14Stock d14Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d14Autos _ _ _ d14Known _ d14Roots d14Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d14Fact : Bound := (d14Mask, d14Stock, 7, d14Goal)

def d15Mask : Word := 0xff00ff00ff00ff0000000000000000
def d15Goal : Word := 0xff00ea00ff00a80000000000000000
def d15Stock : List Word := [0xaa00aa00aa00aa0000000000000000, 0xcc00cc00cc00cc0000000000000000, 0xf000f000f000f00000000000000000, 0xff000000ff00000000000000000000, 0xff00ff000000000000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [34370, 296513, 559681, 827456, 1098305]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[102, 69, 97, 67, 81, 82, 84, 86, 71, 99, 101, 80, 65, 70, 98, 100, 96, 68, 66, 64, 65, 70, 98, 100], rfl⟩
def d15Sample : DagSample := (0x321508c52301c0c45222150c061211488c4723198825131198c8662211482612014082452090c8443, 18)
def d15Links : DagLinks := dagLookupLinks 0x2010080401e2f070b81a2d051a803201 0x60142c0714038c634598e28071387089353c96198a8ac40432a198a080a82010001f 9 4 12 4 1 6
def d15Data : Forest := fun i => decodeNode 2 14 0x18d331cc073c3864d592c58a96204ca931440a9008407c i
def d15Tags := dagTraceTagged d15Mask 18 (dagTagBases d15Stock 0x92d0fa42226e453b0c1537 0x2d0c000003266053a040116 18) 6 d15Data
def d15States := dagTrace d15Mask d15Stock 6 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNodeFast d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 13 d15States d15Moves d15Links d15Sample d15Tags
def d15RootAt (token : Nat) : Bool :=
  let s := rootState d15Stock 6 token
  !dagAllowedRoot d15Witnesses s.2.1 || dagLocal d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) s ||
  dagRef 13 d15States d15Moves d15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15RootAll : treeBlock 0 32 d15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_0 : treeBlock 0 13 d15Check = true := by decide +kernel
theorem d15Roots : dagCheckRoots d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) d15Witnesses (dagRef 13 d15States d15Moves d15Links 0) d15Stock 6 = true := d15RootAll
theorem d15Known : Known d15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Lower : Lower d15Mask d15Stock d15Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d15Autos _ _ _ d15Known _ d15Roots d15Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d15Fact : Bound := (d15Mask, d15Stock, 7, d15Goal)

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c6Goal : Word := 0xff00ea00ff00a800ff00c000c00000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [34370, 273428, 535570, 797702, 1068038, 1345027]
def c6Cuts : List Bound := [d8Fact, d4Fact, d9Fact, d10Fact, d11Fact, d12Fact, d13Fact, d14Fact, d15Fact]
def c6Chart : Option RowChart := some ⟨[22, 23, 38, 39, 67, 69, 97, 102, 52, 53, 48, 49, 65, 18, 19, 20, 21, 35, 37, 7, 70, 98, 100, 36], rfl⟩
def c6Sample : DagSample := (0x81402231108c446271289cc0610391c2030100c04426120988c47029140e270385c26170a85c88450190c0c260305824160a0588443, 24)
def c6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c6Data : Forest := fun i => decodeNode 1 2 0x0 i
def c6Tags := dagTraceTagged c6Mask 24 (dagTagBases c6Stock 0x8618617de410e1838e1a7fde1a77bf7e1fe1 0x410413ce000c101860a3eda12573d7a0fa0 24) 9 c6Data
def c6States := dagTrace c6Mask c6Stock 9 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNodeFast c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 0 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 9 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 0 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
theorem c6Blk_0 : treeBlock 0 0 c6Check = true := rfl
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 0 c6States c6Moves c6Links 0) c6Stock 9 = true := c6RootAll
theorem c6Known : Known c6Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d15Lower) d14Lower) d13Lower) d12Lower) d11Lower) d10Lower) d9Lower) d4Lower) d8Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 10 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c6Autos _ _ _ c6Known _ c6Roots c6Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c6Fact : Bound := (c6Mask, c6Stock, 10, c6Goal)

def d16Mask : Word := 0x3333000033330000333300003333
def d16Goal : Word := 0x3322000033200000330000000000
def d16Stock : List Word := [0x2222000022220000222200002222, 0x3030000030300000303000003030, 0x3300000033000000330000003300, 0x3333000000000000333300000000, 0x3333000033330000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [35396, 297537, 544800, 806920, 1083909]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[69, 97, 44, 45, 40, 72, 73, 76, 41, 101, 77, 104, 65, 9, 12, 13, 33, 37, 8, 68, 96, 100, 5, 36], rfl⟩
def d16Sample : DagSample := (0x129148261061301a2d128b41249060b0482c321941048048a44229301840a45040a04028209148845, 18)
def d16Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d16Data : Forest := fun i => decodeNode 1 6 0x3e i
def d16Tags := dagTraceTagged d16Mask 18 (dagTagBases d16Stock 0x393335bbb0fdccbb84f72f3 0x1022389990d988bb84770d2 18) 5 d16Data
def d16States := dagTrace d16Mask d16Stock 5 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNodeFast d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 1 d16States d16Moves d16Links d16Sample d16Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d16Autos _ _ _ d16Known _ d16Roots d16Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d16Fact : Bound := (d16Mask, d16Stock, 6, d16Goal)

def d17Mask : Word := 0xf0f00000f0f00000f0f00000f0f
def d17Goal : Word := 0xf0a00000f0800000f0000000000
def d17Stock : List Word := [0xa0a00000a0a00000a0a00000a0a, 0xc0c00000c0c00000c0c00000c0c, 0xf0000000f0000000f0000000f00, 0xf0f0000000000000f0f00000000, 0xf0f00000f0f0000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [34370, 296513, 544800, 806920, 1082883]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[67, 97, 42, 43, 40, 72, 73, 74, 41, 99, 75, 104, 65, 9, 10, 11, 33, 35, 8, 66, 96, 98, 3, 34], rfl⟩
def d17Sample : DagSample := (0x1190c826105128162b118ac1249050a8442a3118c1048048a44229301840643040a040282090c8443, 18)
def d17Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d17Data : Forest := fun i => decodeNode 1 6 0x3e i
def d17Tags := dagTraceTagged d17Mask 18 (dagTagBases d17Stock 0x393335bbb0fdccbb84f72f3 0x1022389990d988bb84770d2 18) 5 d17Data
def d17States := dagTrace d17Mask d17Stock 5 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNodeFast d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 1 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 5 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 1 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Blk_0 : treeBlock 0 1 d17Check = true := by decide +kernel
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 1 d17States d17Moves d17Links 0) d17Stock 5 = true := d17RootAll
theorem d17Known : Known d17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Lower : Lower d17Mask d17Stock d17Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d17Autos _ _ _ d17Known _ d17Roots d17Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d17Fact : Bound := (d17Mask, d17Stock, 6, d17Goal)

def d18Mask : Word := 0xffff0000ffff0000000000000000
def d18Goal : Word := 0xffea0000ffa80000000000000000
def d18Stock : List Word := [0xaaaa0000aaaa0000000000000000, 0xcccc0000cccc0000000000000000, 0xf0f00000f0f00000000000000000, 0xff000000ff000000000000000000, 0xffff000000000000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [34370, 296513, 559681, 823360, 1098305]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[102, 69, 97, 67, 73, 74, 76, 78, 71, 99, 101, 72, 65, 70, 98, 100, 96, 68, 66, 64, 65, 70, 98, 100], rfl⟩
def d18Sample : DagSample := (0x321308c4a301a0c44a22130c061211288c4723198824931198c8662211482612012082452090c8443, 18)
def d18Links : DagLinks := dagLookupLinks 0x2010080401e2f070b81a2d051a803201 0x60142c0714038c634598e28071387089353c96198a8ac40432a198a080a82010001f 9 4 12 4 1 6
def d18Data : Forest := fun i => decodeNode 2 14 0x18d331cc073c3864d592c58a96204ca931440a9008407c i
def d18Tags := dagTraceTagged d18Mask 18 (dagTagBases d18Stock 0x92d0fa42226e453b0c1537 0x2d0c000003266053a040116 18) 6 d18Data
def d18States := dagTrace d18Mask d18Stock 6 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNodeFast d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 13 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 6 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 13 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 13 d18Check = true := by decide +kernel
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 13 d18States d18Moves d18Links 0) d18Stock 6 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d18Autos _ _ _ d18Known _ d18Roots d18Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def d18Fact : Bound := (d18Mask, d18Stock, 7, d18Goal)

def c7Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c7Goal : Word := 0xffea0000ffa80000ffc000000000
def c7Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [34370, 281636, 543778, 806944, 1068038, 1345027]
def c7Cuts : List Bound := [d5Fact, d16Fact, d17Fact, d13Fact, d18Fact]
def c7Chart : Option RowChart := some ⟨[38, 39, 67, 69, 97, 102, 44, 45, 40, 41, 71, 72, 65, 37, 35, 70, 98, 100, 13, 14, 15, 33, 34, 7], rfl⟩
def c7Sample : DagSample := (0x41201229118acc46632198c0610391c1028110a882452090c8c47029140e27108a446271289c88450190c0c26100a04426120988443, 24)
def c7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c7Data : Forest := fun i => decodeNode 1 2 0x0 i
def c7Tags := dagTraceTagged c7Mask 24 (dagTagBases c7Stock 0x9e78617d879ee182081a5dd63ab5b7667fe1 0x1c70413c838ec100000a1cd2329535626fa0 24) 8 c7Data
def c7States := dagTrace c7Mask c7Stock 8 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNodeFast c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 0 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 8 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 0 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
theorem c7Blk_0 : treeBlock 0 0 c7Check = true := rfl
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 0 c7States c7Moves c7Links 0) c7Stock 8 = true := c7RootAll
theorem c7Known : Known c7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d18Lower) d13Lower) d17Lower) d16Lower) d5Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 9 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c7Autos _ _ _ c7Known _ c7Roots c7Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c7Fact : Bound := (c7Mask, c7Stock, 9, c7Goal)

def c8Mask : Word := 0xffffffff00000000ffffffff
def c8Goal : Word := 0xffffffa800000000c0c00000
def c8Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa, 0xcccccccc00000000cccccccc, 0xf0f0f0f000000000f0f0f0f0, 0xff00ff0000000000ff00ff00, 0xffff000000000000ffff0000, 0xffffffff0000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [34370, 273428, 535570, 823360, 1059846, 1345027]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[22, 23, 30, 31, 67, 69, 71, 72, 73, 74, 76, 78, 65, 66, 68, 70, 19, 20, 21, 26, 27, 28, 29, 64], rfl⟩
def c8Sample : DagSample := (0x2094020502014082452090c10480787c884c0d87c3a1f0391c1c1e21128341e0e0788c47029140e172092426170a85c88450190c0c162012024160a0588443, 28)
def c8Links : DagLinks := dagLookupLinks 0x1b0d0e472190c85cac360b0546a150a0d02631280c020100804003e01 0x1700c5c0715318580a15018524d133484992103184409106283fd10ec38364f8c9362e4b0a6432588083431cc7c631b14c50403e0c0d8202a04020003f 9 4 12 5 1 6
def c8Data : Forest := fun i => decodeNode 5 17 0x1cb014480623268e3485b24240910c507f440e1c064f8326c192c0b21858802686131f098d84c50207c1036081504020207e0 i
def c8Tags := dagTraceTagged c8Mask 28 (dagTagBases c8Stock 0xfd29a69e2d659607de20813f7dd60aff5b71ae1fe1 0xb90924940c618606d60000373cd202bd5359ae0fa0 28) 7 c8Data
def c8States := dagTrace c8Mask c8Stock 7 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNodeFast c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 24 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 7 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 24 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 24 c8Check = true := by decide +kernel
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 24 c8States c8Moves c8Links 0) c8Stock 7 = true := c8RootAll
theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c8Fact : Bound := (c8Mask, c8Stock, 8, c8Goal)

def c9Mask : Word := 0xffffffffffffffff
def c9Goal : Word := 0xffffffc0c0c00000
def c9Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def c9Witnesses := unpackWitnesses c9Stock [273428, 535570, 806944, 1059846, 1330182]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[22, 23, 30, 31, 38, 39, 40, 41, 42, 43, 44, 45, 34, 35, 36, 37, 18, 19, 20, 21, 26, 27, 28, 29], rfl⟩
def c9Sample : DagSample := (0x90c048280c0a04426110c04826048a41e1f118ac361f0e87c102807078442a0d078381e0389c0e17108a426170a85c0c26030584028090582816, 26)
def c9Links : DagLinks := dagLookupLinks 0x888881727070706259585843391502 0x680c6b1c60105e28500c480c53264b1e40113b1836322e2a200e180d100c083f003e 8 3 11 4 1 5
def c9Data : Forest := fun i => decodeNode 4 15 0x18e5810bc50ec98d8f1811363058c8715080e101a203041f803e0 i
def c9Tags := dagTraceTagged c9Mask 26 (dagTagBases c9Stock 0xfe94a5225ad6b63ff21055af7b15efdec0f83e0 0x5c84212818c63237b00114a73999ced680f83e0 26) 5 c9Data
def c9States := dagTrace c9Mask c9Stock 5 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNodeFast c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 14 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 5 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 14 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 14 c9Check = true := by decide +kernel
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 14 c9States c9Moves c9Links 0) c9Stock 5 = true := c9RootAll
theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c9Autos _ _ _ c9Known _ c9Roots c9Blk_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c9Fact : Bound := (c9Mask, c9Stock, 6, c9Goal)

def c10Mask : Word := 0xffffffffffffffff0000000000000000
def c10Goal : Word := 0xffffffeaffffffa80000000000000000
def c10Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c10Witnesses := unpackWitnesses c10Stock [34370, 296513, 559681, 823360, 1089600, 1360449]
def c10Cuts : List Bound := []
def c10Chart : Option RowChart := some ⟨[102, 69, 97, 67, 73, 74, 76, 78, 80, 81, 82, 84, 65, 70, 98, 100, 96, 68, 66, 64, 65, 70, 98, 100], rfl⟩
def c10Sample : DagSample := (0xc85032130c450231408c4a301c0c050301a0c44a22150884c301848452211288c4723198825120924c4663219888452098480502012082452090c8443, 27)
def c10Links : DagLinks := dagLookupLinks 0x8208208208208208208018007e17c17637607607607607607607607607607607607607607607607417027006c26445c44a94a04624224013c23823612e4264241031001 0x2b02854038a40715b1a2a31c520389b101449a1a0344f268580a144a0206283a650640a13ca01f62838650540a1361c25935492588d8a8f3102232a36628840a8900420628300507d8d0a00e1e9343ac505c0a0e31a1301c372686a500cb14183282e05059900ab1a1431c260384a4d08fa210c411f8703a5046c9b0c935172682a4b04b1b0862a0ec4018cd82995043140606c080a808040003f 12 5 12 6 1 7
def c10Data : Forest := fun i => decodeNode 6 18 0x63488c72201c8a500e940370e0c935324b0c62a30ca8c02a318a0a634264d086281d8d0693416500462810ca040281190036340cc70301c0e4d02f44071041c38065041936064d41934064b01636058a8162004cd8132a04c501036040a81008040fc0 i
def c10Tags := dagTraceTagged c10Mask 27 (dagTagBases c10Stock 0x1444d05b2441049a441080c6710223cc18009667 0x39e40c000000000000001b0c6300e23c808000626 27) 7 c10Data
def c10States := dagTrace c10Mask c10Stock 7 c10Data
def c10MoveCert : List (DagMoveRecord 128) := []
def c10Moves := dagMoves c10MoveCert
theorem c10Autos : DagMovesOK c10Mask c10Goal 128 c10Moves := dagMovesOfCheck (by decide +kernel)
def c10Check := dagCheckNodeFast c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) 44 c10States c10Moves c10Links c10Sample c10Tags
def c10RootAt (token : Nat) : Bool :=
  let s := rootState c10Stock 7 token
  !dagAllowedRoot c10Witnesses s.2.1 || dagLocal c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) s ||
  dagRef 44 c10States c10Moves c10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootAll : treeBlock 0 64 c10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Blk_0 : treeBlock 0 32 c10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Blk_32 : treeBlock 32 12 c10Check = true := by decide +kernel
theorem c10Mrg_0_0 : treeBlock 0 44 c10Check = true := @treeBlock_merge 0 32 12 c10Check c10Blk_0 c10Blk_32
theorem c10Roots : dagCheckRoots c10Mask c10Goal c10Chart (dagKnownCloses c10Goal c10Cuts) c10Witnesses (dagRef 44 c10States c10Moves c10Links 0) c10Stock 7 = true := c10RootAll
theorem c10Known : Known c10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower c10Mask c10Stock c10Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c10Autos _ _ _ c10Known _ c10Roots c10Mrg_0_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h
def c10Fact : Bound := (c10Mask, c10Stock, 8, c10Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffeaffffffa8ffffffc0c0c00000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [34370, 273428, 535570, 806944, 1059846, 1330182, 1607171]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact, c10Fact]
def f7Chart : Option RowChart := some ⟨[22, 23, 30, 31, 38, 39, 67, 69, 97, 102, 44, 45, 65, 37, 35, 70, 98, 100, 21, 26, 27, 28, 29, 33], rfl⟩
def f7Sample : DagSample := (0x1c4806114c8450910c30300d10cc04800120082c100b0804a0c120c86c128d01c28311a84632070b84643129140e43039142016128c046300a15024520590c1c26120a04428321d0c472231581c4e3110cc8652310cc46323114c068301c0c4263219828340a0c04a6522150483432098c466231982432060b01c2c1198c8452110c88c4e06130144a209448250209248248209844261230988050081408c16080c0804811098482c1209840302091482430412012290787c462b0d87c3a1f301840e47040a01c1e110a8341e0e0788c47029140e270385c42290985c2a17221140643030980c16100a024160a0588443, 107)
def f7Links : DagLinks := dagLookupLinks 0x61a40c3481869030d2061a40c3403867070ce0619c0c3381866070ca0e18c2c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181863030c60618c0c3181862070c20e1801c2f8385e070bc061780c2f0185e030bc061780c2f0185e030bc061741c2e8185d030ba061701c2d8385a070b20e1583c2b01856030ac061580c2b01856030ac061541c2a03853070a60614c0c2981853030a60614c0c2981853030a60614c0c2903852030a4061441c278584d0b092261240c24038470708e061181c2283844070860e1081c210184107082061040c20818400707e0e0dc8c1b038340b0660e0cc0c198183303066060c81c190183203064060c80c1901832030620e0c01c178382e0705c060b80c170182e0305c060b80c168382c070560e0a81c150182a030520e0a40c148182903052060a40c148182903052060a40c148182903052060a40c148182903052060a01c140182803050060a00c140182803050060a00c14018260b0422e0840c100381f0703c0e0741c0e8181d030380e0700c0e0181c03038060700c0e0181c03038060700c0e0181c030380606c1c0d8181b030360606c0c0d8181b030360606c0c0d0381a03034060680c0d0181a03034060680c0d0181a03034060680c0c8381903032060640c0c8181903032060640c0c8181903032060640c0c038180302e0e0581c0b018160302a0e0540c0a818150302a060540c0a818150302a0604c2c088580f0b01e0603c0c078180f030142e0280c050180a030120e0201c040180803010060200c03838070300e060142c0203803070040e0080c010180203000160000c00017fe0affa0dff40bfe817fd02ff80dff00bfd057fa02ff405fe80bfd017f80aff005fe00bfb837f702fee05fdc0bfb037f602fec05fd80bfa837f406fe805fbc5bf7037ee02fdc05fb80bf6837ed02fd80dfb00bf6017ec02fd805fb00bf6017ec02fd60dfa81bf5017e516fca05f940bf2817e502fca05f940bf1857df12fbe05f742bed857db02fb605f6c0bed817da06fb405f680bed017da02fb405f680bed017da02fb405f680bed017da02fb405f641bec817d902fae15f581be78f7cf02f9e05f3c0be6857cd02f9a05f340be6037ca0af8c25f141be2817c502f8a05f140be2037c402f8805f100be1837c302f8605f0c0be1037c106f800df000be0017c002f8005f000be0017c002f7e0defc0bdf817bf02f7e05ef81bdf017be02f7c05ef80bdf017be02f7c05ef80bdf017be02f7c05ef80bdf017be02f7c05ef80bdf017be02f7a0def40bde037bb06f740dee80bdd017ba02f7405ee80bdd017ba02f7405ee80bdd017ba02f7405ee80bdd017ba02f7405ee80bdd017b906f7205ee40bdc817b902f7205ee40bdb857b606f6c05ed80bdb017b40af6805ed00bd9837b302f6605ec81bd9017b202f620dec40bd8037b002f6005ec00bd8017ae0af5c05eb41bd6817ad02f5a05eb40bd6037ab06f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5817ab02f5605eac0bd5037a906f5205ea40bd4817a902f5205ea40bd4817a902f5205ea40bd4817a902f5205ea40bd4817a902f5205ea01bd4017a802f5005ea00bd4017a802f4e0de981bd3017a602f4a0de940bd2037a20af420de7c2bce8579b0af2e25e4c4bc88579006f1e0de381bc68378d02f180de2c1bc40778802f1005e200bc40178706f0e05e1c0bc38178702f0e05e1c0bc38178702f0c0de180bc28378406f0805e100bc20178402f0805e100bc20178402f0805e100bc20178402f0805e100bc20178402f0805e100bc20178402f060de0c0bc10378202f0405e080bc10178202f0405e041bbe8977d02efa05dec2bbd817780eef005dd04bb98377302ee605dcc0bb90377202ee405dc80bb90177202ee20ddbc2bb70376d06eda05db01bb58376a06ed20dda40bb48176902ed205da40bb48176902ed205da40bb48176902ed00dda00bb40176802ed005da00bb4017660aeca0dd940bb28176502ec615d8c0bb18176206ec405d880bb08376102ec205d801bb00175f06ebe05d7c0baf8175f02eba15d740bae0375c02eb805d700bae0175c02eb805d700bae0175c02eb805d700bae0175c02eb805d700bae0175c02eb805d700bae0175c02eb805d700bae0175b06eb605d681bad0175a02eb405d680bad0175a02eb405d602bab8375606eac05d580bab0175602eac05d541ba88974532e8a05d0c2ba10374106e800dcf82b9e0573a0ae720dcd83b99877282ee4e0dc942b91857210ae3c1dc6c3b8d0371906e2c1dc502b898371206e2015c3c1b870370d06e1a05c301b858370322e0605c042b7f856fe06df815be82b7c836f902df00dbe00b7b836f702de81dbd00b79836f00edde0dbb81b77016ed06dda05bb40b76036eb06dd40dba80b75016ea02dd405ba80b75016ea02dd405ba80b74056e802dd005ba00b73836e40edc60db842b70036df06dbe05b7c0b6f816df02dbe05b7c0b6f816df02dbe05b7c0b6f816de06dba0db683b6c836d902db205b601b6c016d802dae0db5c0b6b816d606dac05b502b6a016d20ada405b480b69016d106da00db3c1b67036cd06d980db204b64016c802d9005b200b64016c802d8c15b180b63016c602d8a0db083b60836bf0ad7c0daf41b5e816bd02d7a05af40b5e816bc06d7805af00b5d836ba06d720dadc2b5a076b402d6805ad00b5a016b402d660dacc0b59816b302d6605ac81b59016b202d6405ac80b59016b106d6205ac40b58036b002d5e0dab81b57016ae02d5a0dab40b56036ac02d5415aa80b53876a702d4e05a9c0b53036a506d4a05a940b52036a306d440da7c3b4f8169f02d3e05a703b4d8369a06d320da601b4c0169706d2c0da541b4a0369306d240da441b480368f06d1c0da302b458368b02d1605a281b450168612d0c05a141b428168406cfc359dc7b3b816750acdc3d9ac3b301765e0acb81596c1b2a0f6520ac9e1d93c0b240f64706c8e059181b230164602c8c059141b228164502c880d90c1b210364106c82059040b208164102c82059040b200363e0ac7a0d8f01b1d836341ec68058d00b198363302c66058cc0b190363106c600d8bc1b178162f02c5e058bc0b178162f02c5e058b81b168362c06c521d8a01b140162706c4e058942b128162502c480d8882b108362006c3e0d8607b0c0161706c2e0585c0b0b8161702c2e0585c0b0b8161606c2c058580b0b0161602c2a0d8501b0a0161402c221d8440b088161102c22058440b088161006c20058400b080161002c200583c1b078160f02c1e0583c0b070360e02c1c058380b070160e02c1a0d8340b068160d02c180d8300b060160c02c18058300b060160b06c160582c0b058160a06c14058241b048160902c12058240b048160902c12058201b040160802c10058200b038360606c0c058180b03016030ec060580c0b018160302c06058081b010160202c04058080b008360102c02058040b008160006c00058000b000160002bfe0d7fc0aff815ff02bfc0d7f80aff015fe02bfc057f80afe835fd02bfa057f40afe035fc02bf60d7ec0afd815fb02bf6057ec0afd815fb02bf40d7e80afd015f80abf0057dc1afb815f606bec057d80afb015f602bec057d80afb015f602bec057d80afb015f602bec057d80afb015f602bec057d80afb015f602bec057d80afa835f406be60d7b85af6835ec06bce2d7981af2835e502bca057940aef8d5df02bbc0d7780aef015de02bbc057780aef015de02bbc057780aee835dc06bb8057700aee015dc02bb60d7642aec035d60abaa0d7501ae9835d206ba20d7344ae6815cc06b960d7203ae4015c802b8e0d7181ae2835c502b8a057140ae2035c402b880570c1ae1035c00ab7e0d6fc0ade855bc06b760d6e42adb855b50ab680d6cc1ad9035b202b64056c80ad9015b202b5c256b80ad7015ac0ab560d6ac0ad5815aa06b501569c1ad3815a702b4c0d6980ad3015a602b4c056980ad1875992ab300d65c1ac71358d06b1a056187ac2835820eafe1d5f81abf0157e02afa0d5e83abb8757702aee055dc0abb0357602aec055bc7ab60756812acc155845aae895522ea9a2d5244aa18d53f12a72354e40a9a8953406a64154c80a990153202a5c254ac3a950352516a402d46c5a8d0351906a300d44c5a898150f12a1a1542c2a850350906a100d3fc9a7f034f9169ea253d01a79834ed1a9d6153a42a73854e6069c81538c1a70854e0069ae4d3542a66914c32a982152fc2a5e854b71a962352b05a55834a3229401d27c1a4f814981e92a1d2348a4291484068fe2d1dc8a3a074692e8cc1d1884a2c934560e8a425120aa24014480288a1d1140a21074400a880051000a200144002880051000a20014400287e0d0fc0a1f8143c0e878050e43a1b854370286e050dc0a1b814370286e050dc0a1b814360686c050d80a1a834330a862150c40a178542c0e858050b00a160142c02858050b00a14874280684c150884a11014220283e1d07c0a0d0b4190682c1d0406a08014100281a1d0340a0489409028120501c2a03814070280c0d0141a02034001280004ffc19ff813ff027fe04ffc09fe853fd027f224fd449fa033f4027e60cfc819f8833f0067cc54f9809f3013e6027ca0cf9409f2813e4067c804f9009f2013e4027c804f8c19f1813e3027c214f8409f0033df067bc0cf7809ef013de027bc04f7419ee813dd027ba04f7019ec093d8027b004f6009ec013d8027b004f6009ec013d8027b004f5c19eb033d6027ac04f5419ea813d40679c34f3809e7013ce0279c04f3809e7013ce0279c04f3809e6053cc0279804f3009e6013cc0279804f3009e6013cc0279804f3009e5833ca067920cf2409e4813c90279204f2409e4813c9027900cf2009e3833c70278e04f1819e2833c50278a04f1409e2813c5027880cf0c19e1813be1677a0cef409de813bd0277a04ef409de813b71a76e04ed819db013b40a7660cecc09d9033af0e75c0ceb809d6053ab067501ce9c19d3813a60674814e8c19d1033a10673e14e7429ce8139d027341ce6419ca0b3901271e0ce3819c40d387067042ce0809bf0937d066ea44dc059b393367026ce04d9c09b303365066c80cd9009af0d35e026bc04d7809af0135e026bc04d7419ae0335c026ac34d5419aa81355026aa04d5409aa81355026aa04d5019a9053500a6a004d3829a58734b0269604d2c09a58134b0269604d2039a3833450a68224d0409a08133e0e67c04cf8099f0133e0267a0ccf0199d8333b0266c2ccd419990732c1a65804cb009960132c0264e2cc9c0993813240e64804c804990013200264004c80098f8331e0663a0cc68398d013190662e14c58198b013160262c04c58098a83315026280cc50098a013140262804c4c19898130f1261a14c24498403307066081cc0c198181303026040cc041980032ff065ec4cbd4197a032f3065e604bcc0979812f3025e604bcc0979032f2025e404bc80979012f1065e204bc40977852ee065da0cbb01975832eb025d604bac0975812ea065d404ba80975012e70e5c624b8c0971812e3025c604b881970832e0065c004b800970012e0025c004b800970012df065ba14b74096e812dd025ba04b74096e032dc025b804b70096e012dc025b804b70096e012dc025b60cb68196d012da025b404b60296b832d3125a40cb480968832d1025a204b401967832cf0259c0cb1c7962852c4065860cb0c0961812c30258604b0c0961812c30258604b0c0960852c10258204b040960812c00658004b000960012bf0657c0caf8095f012bd0657a04af4095e812bd025780caec195d032b9065700cadc195a852b4065660cac42957072ac0a5521caa01953832a60654a0ca901951832a10a53244a64094c03297065242ca4419468928c0651024a182942832840650804a10094201284025021ca00193f8327f024fc0c9f8093f0127e024f61c9ec093c852770a4e6249c8193883270064de0c9b819368326c064d414974d92e0325b064b60496c092d8125b024b40c968092b872511a4a00c94009280124f0649a1493409258524a064940491c3923812470248e049142922812450248a04914092281245024880c91009208723f0a47c0c8f4191e812371a46c0c8d8091b0123506466148cc09180722f0645e048ac4915032280a450048a009140122802450048982912832250244a04888390f0921b0e4340c86419090f20f0e4123481058fd151ed363d6147a428f3071e30e3c60478c08f1811e2063c40478418f0811de0e3b81477008ee011dc023b80475c58eb811d7023ae0475c08eb031d6023aa0c75408ea811d5023aa0475018e9051d2023a40473c38e6851cd0239a0473408e6811cd0239a0473408e6811cd023980c72c18e5031c9063920472408e4811c9023863470c08e1811c3023860470c08e1811c3023860470818e0831c0063800470008e0011c0023800470008e0011c00237e0c6fc08df811bf0237c0c6f808df011bd0637a046f408de031bc023760c6ec08dd811bb02376046ec08dd811bb02376046ec08dd811bb02376046ec08dd811bb02376046e818dc831b9023682c6cc18d9031b202364046c808d9011b202364046b068d6011ab06356046a428d4031a80234e0c69038d1831a3023421468018ce8719c063380466c18cc851980632e0c65818ca051920a3240464808c78718e063122c61448c203183062fa345f018bb8b177022e6245c818b511165162b84c57008ae0115c022b60c56818ac83154162a80455008aa01153062a60454818a901152022a40454808a901152022a40454808a883150062a00454008a801150022a00454008a78314f0229e0453c08a70314d062941c52028a401148022882450828a08313e0e26c444d4189a8113406268044cc18990313106262044c018950d12a02254044a808950112a02254044a8089483128062500448868908312006240044800890011200224004480088d0d1180a22e0c44468860b10c022180441c5883811001e200044000880010fe0a1f61c3e428790f0f00a1da1c3a83873090e2121c404380286d8b0d22618a6c30c285f890b52a1602c27d184d890951a12224218b83a250710e0de141b0383505069060b86c160482c01058020ac14150282905052020a20c14408288104f0a09e0413c08278104d0a0941c1241824030470608c0c1102822010440208804110082105042020840410808208304102076340d0781a010320a0563c0a038118b0173202e04058180b010160202c04058080a05013060260404428078500f0201c0c03808070100b0e0160402c0805030080a010040200804010060a00a0c0101802010010e0000bffc17ff02ffd05ff613fe817fc04ff705fec0bfd417fa02fef15fdc0bfac37f502fe611fcc03f9417f106fe105fb43bf6417e98cfd00dfa003f3c17e48cfc60df726bee017dc00fb705f6c0bed417d516faa01f5403ea807d500fa809f5003ea007d400fa801f5003e9c17d380fa119f343be6807cc04f911df1c1be2457be98f7d01efa03df407be02f7c01eea3bdd407ba02f7401ee803dd007ba00f7401ee413dc807b786f6f01edc0bdb807b700f6d05ed613d9c47b380f640debe2bd6c47ac06f5411ea21bd2c67a20ef4011e7823cec179c84f3805e6a1bcd0179904f1d55e3613c68178c82f1709e2a13c50178808f0f05e1a13c20577f92ef625de813bc0477410ee50ddbe33b78176a14ec831d4b1ba8c275006e9e09d3813a60474792e8e05d0c43a10274086e7f09cfa139e4473812e6d0dcca43990172e10e5b05cb40b964172c02e5609ca81394c172884e462dc8c03914172184e3f11c781b8e4371a0ae3011c5a1b8a4471288e2111c382b860470714e0b0dc02537d8b6f80cdef05bdc0b7b416f602dea09bd01379c16f380de509bb45b76416eb84dd605ba42373c36e606dc715b86236fc46dd88db711b642b6bc36d312da30db344b640a6c50cd8905b120362406c402d8801b100362006c382d8605b0a0b61406c280d7d21af80b5d866ba04d7011ad0435a006b400d6801ad00358866b100d6201ac40358416b002d6001ab43356806ab08d5601aac0353496a488d3f29a703b4c866960cd2421a384342536820acfd1d9f41b3c0a67410ce0219b23b348766492cba3d95c63288c64b18c92119144321456400ac70418d823190862f8ac5c0d8aa3b15016268ec4911886330ec861b88c32158544309846108ac182582043004f5fd0ebf6117d852f7105e818bb7657546ae8885c99eb79696e04ad6d55a61eb4031656aac2e057a2eacf9558662ad8d55518a9d355341aa4c754788a8a15504429ec753990a643d4b452964152c02a4d2d4902a8fc951722a2c0943492864150794a0a154101281434ff8c9f2353d63a78c84ef0a9d9153a43a714d4de129ba09368326c824d7089a52533a4266c24cb889940d3260a64424c490981212f82a5e824b89296f092de025b814b292963092c40a56884a61c9442127c324dc74988c9282522e8a43c84848c8fe2d1dc823a45470128d041168e22b864531089f1d1303a25434470e88a1110a2a1f4843b0e86e210d61a1a8143386866050c42214cf424948480508e0a0f0b41c0882f2503e82070340d04814190241204414039480508fe691fc813f4927e708fc429f7c33ec8c7cf28f9039f0083dd8a7b614f5e39e84e3cf0679914f2049e2083c10c78104ef631de423b98c77108eda21d9093b18275c1ceb219d6403a98c74a24e9011d1043a08674004e7c11cd883978e72c0ce5411c9063908671c14e3609c5c43898870f10e1621c281384047011cdfa21bd093778a6e528db651b489361206bd14d6a41ac443502269b14d14899f4d3332e65a30c8e998f0b3189662530c249981cb2fba05f310bda31780d2e99a5cc1cb82596d8b2da045ab24b52116a402d40259f24b3a1167012ca1058638b0a0961012c18258300b040960412bc1257020ad43157cb2ac0e55218a92494e112981052a18a3e5943d02850a501249e281355c268884c728982312ec625b884ae24938912586247104871c900391a572292e44b1c87879089a208a23f86479f48f10b1db1c3a93473c58e3cf1bab436b286b488d34d1a11633828636e8c30f179342df4c5a858af96150ba29338506809d4e1331e25a30488b08b5710c2a2054c3ec7877590e42a1b840334f061550b24215734280b84b920909a111401f4b8391606b9a0c05c15c90284d048a0084340d2d8149701e2c01c80002d80001 0x161e3345870cd161e01c587007161e31c587007160e33c5830cf160a03c58200f160403c57f8cf161a940586250161a93458624d161a63c5860cf161631858598d161662858598d15fc33c583310160a64058500a160864058480a1610940581990161432858480a15f833458400d15f601c57d00715f2028581250160264057c0cd160ec3c58000a160ec3858324b160a62a57f988160832a57f0c5160602a57a002160493c58124d160202858098f160064058024f15fe94057b0ca15fe93c57f25015ea32857f24f15fa01057e8cf15f294057d8ca15f402857e30e15f092c57b98815ec31457a80215f664057d19015f2c4057cb0f15f0c4057ba5015ec94057aa5015e894057a24f15e693457924d15c0c405598d215be64055901215bc64055881215e4c3857624b15e662056b8c515740085578d215e4334578b1315ccc4c5570d215e20485568121558048572993155604857219315540485718d3155204856ea501550048571313154a34856db1015e00285778cd15dc334577bd115dcc3857698815ac31455c80215d83345758cd15d43345748d015d0340574bd115d0c38573a4b15aa62055c0c515ca6285720ca15ccc3857124b15a862055b8c515ca6405718c715c86405718c715c4c4055101215c2c485508cf1540048570b0e15c092c56f98a95a662056f0ca956c31454f80f15ba93c54f01215b8c4c56ea4d153a04856e30e15b692c569188156a31456db13153633c5650c655923185650c9159231a56d00a15b202856c25315b0c4056c0cf559031856b98a15a69405478d215ae32856a253151c34856925015ac02856a80d15a8940569a52151a33c56925315a232856898a158e3185630c615a033456819315a09345628c61588318567a52951804a5620c6159c94a545812959ec40566a53159cc405662531596940567992159c3485618c6159693456699215983485610c615969405608c6158031855f8c61594934564a4d159433c5648cf159494c5649931588628564012158e64c563993158c048562a4d1588934562992158664a5620cf957c33554501295869345611901586942560990957e62856124d558262a55e8d0558003e55f98a157a64255f18a157c93455d8cd157c94055e993157802455d8d0157631c55da50157462855b250150c34855d0ca156e94c5428d2156a94055c80a157003455ba50156c9485420cf156a94c55a0ca1568628550b1014e434054d3101532c4053800a1552c4c550253152e03453780a155ef44556b105566c38551250953e94055918d951e6205588cd950c31455800d94fe029517002155ef485370cd14da33453619014d664054a80d14d402854a00a14d201c54980a14d001c5338cd1550c4854f25014cc02855598d155433453280a155cf44556b0f954ac38556250951c6205428c5152403654c00d54fc02953200a145a0085318cd155694c531007155494c5308071552f4c53000a1552f4854880d14be028554310153a94c55380d14bc01c52e807154e94854e190154c634552bd314b833455200a14b664054db1014b433452c99014b033455180d1542f4c5512521542c3855024f553e93c54da4b151a6205420c5152002a516002153ac3c54f250153ac4854e00a1536c4c5460ca553401d54598a953201152680a149802854c313152ec48548a50152064054b00a152a94054a0ca15260285492531522c4c54831314f602853d00a14f2028546a4d149433452498d151ec48546a50149032852398d151cc4c5230ca148a634546b131518c40545b1015186485458d2151431854518a148402852080a151201154524d1480034545250947e0285448ca14ee03454101014ec03454081014ea034544bd355103195438c6150004254224d147c33451e98d150cc48542250147832851d98d150ac4c51d0ca1472634542313146e6285418c6150401054080415066485400041504640540810150001c52a80a14aa02853a00a14e602853ea4d14f893453fb1214fcc4c53e98f14f833c53d81014f401c53c80414f093453c25214ee01053b00414ea01053ba4d14ec63453a80d14aa03453a00714e601052a98a14e862853998a14e062853724d14da93453631014d6c4052b98a14ac62852a98d14a831c5298c714a4c40538b1014a293452831014e4f4c53930e14e292c5250c5147c00852a98a14e2c4c5363d114b6c3852924b149262051e8c514e004253730e14de93d52fa4d54b492c528988149031451e00214dcf4c53681214d8f44533b0f54b2c3852824b148e62051d8c514d603d53525014d232853400a14cef4452e30e14cc942532a5054c8940531a4b149e6205310ca948c31453080a94740085303d214bec4c52f0ca14ba02852e31214b6f4452d31054b2c3852724b148a62051c8c514b004152b8cf14ac03c52a98d14a831c52980714a4f44528b1054a0c38527a4f549c92c5221881470314526b121498c48521003549602452598a146833451a18a14929345252501490628523a4d14889345253131492f44524310548ec3852324f548a92c522188146e314520803948632452198a146003451818a148000c51f803148031c521190948234251f8c7148462852098a148094251f98a147a93451f250147862851da4d147093451f313147af4451e3105476c3851d24f547292c51c188146e31451b98a146c02851b006146c62851a8101468034519804146a02851a98a146802851a18a146802851a18a146602851998a14640285190c614646285188101460034517807146202851898a146002851818a146002851818a145e02851798a14589345173121458940516b131458c4c50e24d143693450ca4d1450f44515b0e14306284b08c511300085150c91452624513bd11442c3850ba4d92c062044b8c5142cc4050ab101440f44509b1092be92c44b18814503425138c51424934508b1010b03544ea31013a6c405130d513a4f4c4e8bd3144a6544e0bd3137e9344df3d3137893451301512bc92c44a988144431451281254483245119891444f444ae98811283144dda4d13749344dca4d1370f4c4db24d136a9344da31010ae3484d8bd3133c9344798c6533af4c4ce3d31334c404790c61332c404798c913309344790c6932ef4c4cb3d310a83545103d112b892c449988144231451019510a664842919510a29544adbd11124c38428255109e0544fe313136694c4270151428f44504b10543ec384dba50936494050f18d92b462050e8cd9122314426812143863450d8cd1426f444f330e136c9424ac988112031450d00d943202950c00a142e00850b313142d25050abd113c892c4ac18811e231b4478c5109804a4d8bd61428f545098d510963484e9b16109435450900d1360c4c42499513c72504abb0e111c92c4e8bd6109065450881014203545083d1141cc494fb30e135e9424ab188111a3145078021418f58501a5013fe6404e831614049404ff1901088354505313141c0544fd312139e958506a53135c940421815139c95850218d14023344210151419250505bd11414c4d504b0f93eac384e6a5314109424aa988111831442381290820484e63161080354503809140c018502803140894c4e5996140032841f81514072505013d113e892c4d69909116314423012940294c4e5196140032841f01513ff2504ff3d113e692c4d619092a831442281293f8f4c4e4256139294c41e81513fa0344fe3d510780484d5b1613f09404fb99013f60404fd310135294c41d81513f2c584fcb1053e4c384d425012a46204448c513f12504f8a4b138e64e4440c5107404a4fbc9413e092c4e319392a231441c81293d43184f48c613ec3544fabd3138ac584fa25013e664041b8d513e4f584d3b1313e29404f819013de03441b003134c9404f701213da0344f600d13d60344f549413d2f444e2253934a9424a7988110c31441b01293d00294f380a106a6544f1c941348f4e4a730e110a92c4ec0c65344c404f30d510683484f281513c8c404d0bd313c72504e1bd3929ac3844224b106664a4eb8c653c43544190d213c20404188061340c404f00d213be0404ef18c13ba3304ee01013b69304ed0c913b20404ec49413aef444e1313933ec424a624b110662041881293ac0354ea80d13a80544e981213a0c3d4e1b0e13829494a5a4b137c64944118813a40494e880f53a0f444e2b0e139e9424e7250539a9404e624b139662a4a5188139432a4408c51392f544e43d2138e6284e30ca138ac484e20031386c384e0252529292c4de99251006204e10035382f444e030e13249364df990922034343f8c5137cf444deb0e129092c4c698d93783424180d513712504d8bd11356c3d4d230e133a9494a3a4b132e64943f18813766544dd0d513720544dab1613712504da3d39354c3d4d1b0e128c92c43e988105e34a4dba55136c054417012136ac3d4da30e13669494d9252134492c4a298810f831441680f13632504d0b0e133893d4a224b132c63d43d988105834a4d800c935e0544d4b0f135c9404d698a135832841581513572504d53d11352c4a4d3b0e135094c4a198810f4314415012934ec3c4d3010134a00c4d24941346f444d13139342c384cda4f528492c4ca98f50f26204148d293400354cf803533c63c4cc8cf51e03194cf253133434d47f0ca51dc3194cec941338f444cdb0e12d69424c8a4d921e34347e8ca50f0314414012933463d4cc0cf11de31a4cca53533064c47e18a91dc3264cbc94132cf444cab0e12f094b4b5250d28292c487190931863647d98a904e04a4c9a5613289404130151328c544c9b1213246544c899211da3194c8003131c9584c7a5010480544c7b15131cc484c68d513183484760c6931600c4c524d13129544c119513106544c08d5130e6544c00d51314f544c30d512fe0544c4bd11310c424c2988130c9344c4bd113086204c43d1130ec384c325093063144c2bd11308c384c1a4d9304f444c0b1090ee6204be8d092f63144bfa4d1304f4443b18812f43144c0bd11300c384bfa5090ea3144bf00d92f20084bebd112f8c3843a00212f6f444bd30e12f29364398c512f0f4c4bb25612e49404b8a5012e09404b799312ea6404bc0d251d63254bb99312ea9344bb0d252de94c4baa50121633d4750c652e63484850cf11d23184ba01512e66584b931012e2c404b7a4d12dcc404b949412e2f444b830e12de9424b724b12cc6204868d0d1d03194390c5102604a4848d212da9344738c652d89344730c651ca3194b5a4d12d4c404b6a5312d8f544b599212d43494860cd51c83194b4a5012d09404b4b1012cec404b4c9412d0c384b3a4b12ca6204388c5102404a4840cf51c63194b20d012c63404b10d012cc9344b324d12ca9344b2a4d12c8c404b1b1012c92504b1bd112c4c384380c5102004a4078d512bef444ae30e12b293643798812c23364b00c512b09344af995101c64840699510189544adc9412aef4e43730e10169544a5b1012bc6544a431012bcf4443698812ba3144a3b10128cc404a2a4d10143484a23101282c40404a5512b725043630e12b865440419212b7250435b0e100e94a40319512af2504a73d1128ec4e43524b12763354ad315128a9404ac8d5100a3484ac2501288c4c4abc94129af444a5b1390d292c40219292743354ab0d512aac4c4a525612a86344018d512a60344a9316128694c4a898d12a00344a7806129d2504a6bd11292c4e4a131090d092c40119292723354a60065296c384a524f529292c4a419250ce6204a3c94128cf444a2b139288c384a1a4c528492c4a098f50cc6204008d2928065449f995127c3544a03d1127ec3849f24d90ca62049e8cd927831449db101274c4049dc941274f4449cb0e12706254321880ffe34a49c310126e93449b315125e65449aa55125c35449a255125a35449bbd51266654496015126cf4449ab10926492c499a4d126cf44498a4b126af4449a30e12669424981881264f44498b0e126093649519512526544940d5125ef44497310925492c4938d0924831449624d125ef44494a4b12463144973d1125ac38496250925062049580d92440084953d11252c3849424d924a3364908c5124ef4449330e124a3144923d11246c3849124d924262048c990123064048b99011c262648b0d3123e3404900d311c062448f0d6123635848a18d122633448fa4d122c94c48fa50123663d46f8c6923c65846f0c9123864848d18f11ba31848e815123895846e0c61236c4248d2538ffc05646d8c61232c4048c310122c93448ab10123325048c3d1122ec3848b250922a92c48a18811b431a44f0c50ffa04a48a24d1226358489992122493446c8c6922293446c0c69220c4046b8c6921ec4048724d122494c488bd5122065546b0c6921e64948618d521c34846a8c6921a63446a0c6121a93448624d12189404698c60ff8056483990120c640485a56120834048498a1216c4248519392063423fd81592126584844961204634483b10120ac40483c94120cc38482a4b120864b481188113a3143fd0129208c404819960ff205648124d120263d4690c691a0318480c960ff00563fb815919e3184670c6119a3184659891194930464a4c1200c404640c6118e31847fb1011fcc404630c611fac4047d2558fea05647e310118c31847db1011f29563fa015918a93046224c11866244611891182318460189120095445f8c611f095647fa5211fc64a47e99211f834a47d8d2117c3183f9815917a62445e18911f0c4047ba5311f465447c8d5117631845d18911f0c4e47b25391e893445c8c6117031847bb1051ec93645b8c611ea04a47a24d116c31845a989119e628473a5391b264e46698a11e2c4046618a1194c40472a5391ae64e46398a11e09344798d211de9344790d211dcc40479a5611e465846318a118ac404623101186934478b13118493446098a118093446b190917e628475a5591e094e47225091da93647099591de64e46a99091d863645f18a11dc34a4560d051503403f901591da94e47625391d6c40475b1391d494e47424d11d493647019591d264e46a19091a06363f881591d093445a0d351ce0603f801511cd26047281811c893447225091a66423f781591c6f4e4710d011c2c40470b1391be64e46d18d11c094e46f19391b864246d99391be93646f19591ba64e46e19091b66363f701591b49344598d351b20603f681511b126046b24d11ae06046aa4d11ac95a46aa5091a66423f601591a864246998a8fd60564693d391a2340468193917a9543f50d5119e04e465494118af44461b109146620467195119a0543f4812119834146580911952504623d11184c4245e25291446203f40d2919202545fa4d1190654463815117c93445d995918c34a4558d0514c3353f3815918b2504623d1117494a4509880fcc34a461c941184f44460b10d180c3845fa53917c94245c99291543434500c50fca04a45ec941178f4445db10d174c3845ca4d917064345b990916c63645a988116234d4548d0d16431d44f8c5116926045801811672604578181164654458992115c054458253915e64e45718a115a334456a4d1158c4045598a114a3404563131154628455b10515493645499591483363f20159150934454250114e93445318a114a34c453bd1114cc4e4520d3914ac4c4520c7114693445124d114293445018a11472504513d11142c3845024d913e64a3f18d2913834044d8d0113434044c8cd113c63444f24d113a63444ea4d1138c4044db10113925044dbd11134c3844c9880fb404a44ca4d0fb235444b3d11126c3844824d90de62044c0cd912e314447a4d112c6543ec1920fae6543eb25511252504473d390dcc383eaa551104c4044a99510fec4044abd110da62044a0c510fcc4043eb1010f89343ea0d210f6c4043c3100fa695444949410d8c384499950fa464844949410d6c383e8a528fa0654447494110af4443f31390d492c42e8cd5122c5443e25011203543e78d2111e94043db13111d2504423d11104c4e434a4b0f9c64a42e0cd511a354446313110295844598d0f9a35444500d1112c5843d253111063444380d110c018442c941108f4444031390f2c4243424b0f9864a42d8cd510601944130e110293d44024b10fe64943398810fd25043ebd110f8c4e43db0e10f493143ca4b10f063d4331880f9634a43b99510ec65443a8d510eef4443b30e10ea93643a0cd90e631443918d10e493443898d10e293443800d10e09343e4a5510dd2504363d110d4c424379950f9064843749410d6f44434b108f8e94a433a4d10da65443324d10d9250435bd10f8c94a43549410d2f4443430e10ce94e4332508f8a64a42c8ca50c802943299510c893443199510c46544308d510c0654431bd110c4c38430a4d90c062042f8cd90bc31442eb1010b8c4042ec9410b8f4442db0e10b462542c9880f8834a42d31010b293442c3d110a8c38427a4d901e6203ec8c50f1603642624d0f1403442c01610a6f44425b10901c92c3ec1880f123423590c510a4f44425310901a92c3eb9880f10342428c941092f4e40630e0fac92c3c399390a12504243d39016c383eaa4b0f0c64e35898810b00084183100ef834042bc96105ec403bd8d0105c9343bd00d10aef44416a4d10146203ea0c50f4c0353bc80d0d600084163100ef03404143100fea32942b007504ec403fa18a90aa011428c941012c383e9a4b10a804e429bd1101092c3e91880d5e314429c9610a4054428c94100ec383e8a4b0d5c620428012509325041abd11060c4e40324b0fa06204108d08f4a3353ba0cd109e04e425bd1109cc49426b121078c4141a30e105c942416a50100a6203e78c510400363d200a4ee602835680210989403b900a10972584163130ee233442501510932504223d25066f4440224b0f9c62040f8d08f463353b80cd0d58314424012508ec4c42318d108a33440e8100ede0284224941076f4a41bbd11086c4e4213135082c4c42030e105694e41f98d900662041f0cd8f9a31440e01090440413d100a4edc028355802107b25441e3d610360343b680a1076f54415253107463441c8cd10700343b600a106ef5440d0d00ed633441b003106b25041a3d35066f44414b10900492c3e61880f423353b50cd0d54314419013506200d418494105ef44417313505ac4c41630e105694941524c505292c41418f50026204138cf4fe631f3f90c6cf963143d00104f8603540c80a8d520084133d510300343b280a0ec80344128071048f5440b80d0ec60283b100d104601041131510432504103d3503ef4440f30e103a94a40e252503694240d24b103264240c0ca500031440b80a4f940083cf0cd102c04c40a80a102801c40998d0ec20343fd8cf4fe2319409a4d0ec00343f80c64fde3193af80a10246343af00d10249343fc0cd4eba0343768048eb03403ab80d0eac3403fe19390220113a98cd102003440824d1019250404bd1100cc423e4a4b0ea4642407813901cf444053105010c38402a4d8f906203a88cd8d4e314407496101a054406494100ef444023108f8e92c3a81908d4c6204058125014f58400a4d0e9c334404c941010f4d403bd10f8c92c352988100d250402bd35008f44401b125004c38400a508f8a6204000cd8f363293a68ca0d483143ff80a4ffe9343fe8cd0e980343ff0d60ffc63d3f70c68ffa9343a580d0fda31a3f60c68f320293a500a0fd63183fe0cf0e920343fd0cd0e900343fda560ff23403fd24d0ff26353a380d0e4e02a3a10d00e820343a00d00fee63c39f00d0ff06403fba538fec01d39e8cd0fd46243f48c60fd06243f9b100fea6543fa0d50fce31839d8100fcc6243f9b138fca31839d00d0fd49343f82538fda64e3f498a0fc20113f424d0fe4c403f398a0e720403f324d0fe4c4e3f7a538fd864e3f298a0f2c03539c00d0fc00113f8a538fe0f593f7a4d8fd66423e08104e6e0363ef8044f2a03539b00d0fbc0113f71938fdaf593f624d8fd66423e00104e6a0363ee8044f2803539a00d0fb80113f54940fd2f4d3f43d10fcec433f330e0fca9363f20d0cfc63143df810ce660363f1004cfb60113518020fc862839900d0fc66283f118d0fc32593f03108fbe94e3ef2508dc86253ee8d38fb83423ed8ca0e3c31a3df0138f260423988cd0fb40343ed24d0fad2503e9bd10fa0c423e4a4b0e606423ec8138fb0f443ea3104fa4c383e7a4d8f906203978cd8d443143ec4960fae0543eb4940fa2f443e73108f8e92c3971908d426203ea8124fa8f583e5a4d0e583343e9c940fa4f4d3e8bd10f8c92c3501880fa12503e7bd34f9cf443e6b124f98c383e5a508f8a6203e50cd8f243293958ca0d3e3143e200a4e543343e4c940f90f4d3e3bd10f8cc383e2a4d8e5263634f1880f889343e1a4d0f220343d02530f869403c800a0f823193e00c68f849543df8c60f8294c3e01930f7e6283df0040f683403d70cd0f563283c78cd0f660403dd00d0f5a0283d50070f6e3403d88cd0f523283de8040f6c04c3d80100f7801c3da8d00f5e3343d60ca0f760103d9a500f749343bb80d0f72c383dc24d8f6e6203db0c6cf6a3143bb80d8f68c383d9a4d8f6492c3d89880f6031b3d78c50f1c0363d730e0f5a9363d60c50f1a0363d5b0e0f549363d49880f180363d2b100f4cc4c3d224d0f46c403d024d0f506483d38d20f3ec403d33d60f220403d2c940f48f4d3d1bd10f44c493d0b0e0f409423cfa4b0f3a6253cd9880f323433cc0c94f2c31b3c90c50f200423c780f8f3c03238e0078e3001a3710048dba00e35b0020f3ac403ce18d0f2a3193cda4d0f34f543cca4d0f30c403cb8cd0f2831a3cb3100f2a9403ca1900f260103c924d0f229403c818a0f1e9343bb80d0f1c0283c68070f180103c3c940f00f443be3138ee89343ac18d4ea46203a10cd4e603143c58138f12f443bfb0e0ef49423bca500ee66283ab8ca4ea23143a080a4e5e0083c52500ee46283c4c960ef0c4c3b8a4d0f100543c3c940efcf443b824d0eac6353a81880e803353970c50f0c0493b498a0f0a3483c20120eec94c3bba4d0f066343b418a0f043343c080d0ece9343c04940efef4d3bf3d10eeac423b324d0eaa6353a79880e7e3353968c50efa0353be4940ef6f443bd3134ef2c4c3bc30e0eee93d3bb24c4eea92c3a70c50e7601339c803ce580083ba3d10ee6c413b930fcee2c393b830e0ede93f3b724f4eda9373b624cced692d3b524b0ed26373b418ccece6213b31880ec233f3af8cdcebc3333b28cacec83273ae0c7ceb431b3a98c54e9a3143a600fce940373a400ccec602b3b1009ce8c01f3a2006ce7401339c003ce620093958020ec29343b00cd0ebe62839f00a4e6e00d3af24d0eba3343ae18a0eb603c3ad24d0ea86343800cd0eb23283ac4940eaef4d3ab3d10e009313aaa4b0ea83263a4810ce6c00d3950020ea69343a94940ea2f4d3a83d10e9ec383a72508e9a62839e8ca4e523143a624d0e960343a518a0e9232939a8038e909343a380d0e8c6283a28cf0e8893439e0cd0d900343a180a0e852503a0bd34e80f4436424c4e7e92c39f0d0ce7a31439e0098e6800e39db138e749343998030e72c4e39c24d0e6e64e39b18d0e6a34e39a0cd0e6631c39900d0e629343984940e5ef4d3973d10e5ac383962508e566283950ca4e5231439298c0e4832439198c0e446303908c90e380343942550e4c3243938040e4c64e3700044e4b2503923d34e46f4439130e0e429363900d0ce3e31438e810ce3603638f004cd6a00838e8c90e3893438d8060e2804c3848100dfe03437a0070e1034c37f0d00de63283890d30dfa3403790ca0e303343888130df804038500d0de201c3880d30e0a34037d0cd0de032838b8130e0804037c80d0e2c0583818130df004038d0070e2a04e3868130e0404037b80d0e1834c3808d00dec33438c8040e309343858130e0003437a80a0dde01038a3d60e2e34138b0cf4e2a31938a3d34e26f4438930e0e229363881880e1e3433870cfce1a3193860c50e1603637e2500e1493438000d0e12f4d3843d10e0ec3838324d8e0a6203820d0ce0633f3810c64e0231438000d8dfef4d37f3d10dfac3837e24d8df692c37d1880df234337c0cfcdee31937b0c50dea03637a3d34de6f4437930e0de29363781880dde036375a4c0dd4624374a4c0dd09303739890dc40343771950dd862437680a0dd894e3700074dd72503753d34dd2f4437430e0dce936373190cdca620371810cdc2036372007cd680083719890dc49343708c60dc063036d0130da004036380d0d7a0283678d30d8c34035e0cd0db034c3628d00d7633436e8cd0dae04c3620100da203435d00a0db80583660130d8404036f80a0daa34c3658d00d8233436f0040db604e36a0130d9404036000d0da634c3648d00d7e33435c8ca0dba9343690130d9003435f00a0d7001c36d3d60db863d36d8c68db4f4d36cbd10db0c3836ba4d8dac63f36a9880da831a3698c50da40363622500da293436400d0da0f4d367bd10d9cc38366a4d8d9863f3659880d9431a3648c50d90036363bd34d8cf44362b0e0d88936361a4b0d8463f3609880d8031a35f8c50d7c03635ebd34d78f4435db0e0d7493635c8c50d7003635b8150d6c33435b24d0d6a32435a1890d64f443583104d5ec38356a4d8d4e6203510c50d6604934e80d8d652583573d10d58c4235324b0d4262034e0d08d620493583d60d52934357bd34d5cf44352a4b0d40620356bd34d58f44355b124d54c38354a508d4862034f8c50d50036353bd34d4cf44352b0e0d4893634f1880d363363518c60d466283513d34d42f4435030e0d3e93634f1880d3433634ebd34d38f4434d8c50d3400833cbd10cccc4d32730e0c7893628c188082031f1f88c6c64c3141570150cff2503333d38a2e6201928c50d0b55c344c940ccaf59326bd10c74c4234ca554a2c92c34c195464862034a8108cfd55c332c968d2e94928aa4b0d2c6491919880d2a05a33ed570c9925031c3d38d286311f7989464462033e5570c9725031bbd38a28c38349a4c87dc6323444940c94f4431a3108ada94e2b79938d246422398d3c640314343c940c92f44319b108ad894f28924b08e464e23a8d38d223423433d10cb6c4332430e0c649362b5990ca8c63729c1884a226202388d0c8543372070c7c7d831b1ac8c5463e31434800dcd1e036347007cd1a0133460020d16f4d323bd10c62c4228824b063c620345d570d15250317a4d0a1e6201f58c6c63a31415681585586603428d80cf205832c4964c8d2503173d38ad4c5928730e08e095918e24b0d063323408c98d12059322bd10c5ac423442554a1a92c34399546366203430d50556348342d570ce6f593223d10c58c4228624b06346201550d50d08042341d570c86f443153108a8894218c98805523563410108d0355c3213d10c52c42285a4b08506421540d58d00042320c940c50f4e2c8b154a14c38253255463092c1539950cf635533f8138c81250313bd38a86c4f29bb0e4a12c38213a53c8189371f424cc6b092d18ba4b0cf033333b0c9ccfc04f33e80dccf802b33dd570ce325931fc940c4cf4e28430e062c92c153195854a65433d0138b200322528098cf200833c5570c7d2503123d38a82c4e29b30e07ce93118aa4b05486562c80158cee04e1f28098a3e00833b5570c7b250311bd38a0ec38212a5387cc9321aba4b05466562528158cea04e1f280c865e0082f5b100cd836033a0180ce60542f53100ce095528324b0cdc65518a1880cd63543390154ce20493384940bc8c4033799388da34f1898c50cdd2502f1b100ace94f282a4b0cda34e3363d14cd6f442b3190caa263f29a9884a086202360d0c88433f2048c7c7c831b1ab0c54624314335010ccd201f334004ccce0083305580bc4c401508d80ccc05832f5570cb12502f0b100caa955281a4b0ca06551889880cca059330c950bc09343321980cc63603310180cc356432d3d90bbe9343305570cbf25032e3d64caef4428118807c631b1880c50bbcc4032f5570cb325a2eeb100a0292c187988054035632e8158cb92542ee24d0cb606014f8150cb4f4932cbd10bb6934280188061c31414f0120cb155c32bc958bb4c4032a25249fe92c327992461a62014e8d58ba893432b1920ca43491f10c64ba6c4032b2560ca63592038ca47c031932ad570ca92502e93100aca94e2358d3c80c3291860c505380562e8a4d0ca66493288d207c231a2e83100ca4959328996080a62a1f00c98ca155c327c940b9ec402c7a55cac894f27f24b08d464e20218a8536056323c954c832502c731549fac38252255461692c14d1950c9c04e3234944c812502b1b13caa0c4b29a30e49f8c38234a53c88294b201a4dc7be9331aaa4b461492c326813cc9803732580acc8af4432525549f692c32499546126203240d50532348323d5709f492c18418805303563235570c8b25a2b0b1349f2c38233a53460e92c14b9958c8805632180c8c84026320c944c812502d6b13cb1ac4b299b0e49f0c38267253c94694b20124dc7bc9331aa24b460c92c14b1928c7e04b31f00ccc7a027318c954c5125030f3d54bf4f442f13138b1895527ba4b0944655182988052a35431e0138c760423174944c4f250309bd3cc18f4b3033d14bf2f442f0b138ac094f2a7a52cb9c9432e3a4fca6492d27b24b08cc64f220192cb7e6432dc18fc80262b1ee989c6a66211821880c7404f31c810cc7002b31b807cc5af4431b3154c6ac543083104bf0c382ee2508bb694031a19549ea6203198d546063143190150528048318d570c60c412fbb0e0c5e94027a18807b831b1810c505260563175570c5b25a307bd34becf442f5b168bb4c4c2af25349e692c23219346026201490d58c5805631580f8c540263148068c51251313c940c44f4f30ebd2cc0af452fabd10bd4c4e2d6253cb1694b2e6a50cb8c93f298a4b49e492c266993c94264b2df190cb6e63f20018ac7b66271a918846006201488d28c4c04b31280fcc48027311806cc44f4430e3124c08c382eca508c426552789880c4035517f8c50c3e05430f5570c3b25030e3d64c16f4a301bd10c36c4e30d3134c32c4c30c30e0bd29582ec2538c2e63630b18d0b0e6312781880c2a33630a0cd093a33117f0c505200561478150c2755c3094958c232503083d68c1ef4430530f4c04c382f42568c1c6492779880c1a3491ff8c7c7b431b17e8c5051c0563065570c16f563053d34c02f44304b160bce95a2eba530c106342771880c0e33417e0c5051a0563035570c0b2503023d68c06f563013d38c02f4a2f33168bacc4e2e5a504b8a93d276a4b0b786412db18f45f66201460d58c000562ff8138bfc0262fe8068bf800d2fd8030bf52512fcc940bf0f4f2fbbd2cbecf452fabd10bcac4e2eab108b5494f2c5252cab89432a724fca6092d27624b099664f250192c8c464321f98fc7fc62b1ec989c6a262117d188051634a2fa013cbe604b2f9010cbe203f2f800acbde0272f7007cbda01b2f60034bd6c392f530e0bd293d2f424dcbce9332f324b4bca92c2f21924ab66372a698ccb9462b2e2189ca5e6212759880bc63492308cdc87c3332dd8cacb6a3271fe8c7c7b031b1a80c545f23142f14944bc32502f03d3cbbef4b2ef3d14bbaf442ee313cbb6c4e2ed30e0bb294f2ec252cbae9312eb24b4baa92c2d4993cb1264b2ea190cba663f2e918f4ab46372e498acb8662729718849d46202650d3c93e34b2e88d0cba033f2e78cf48c03372dd0cacb683271fe0c7c7ae31b1a78c545f03141450128b9d55c2e6c940b98f562e5b0e0b9495a2e4a538b8463222f8d3cb9033d1eb0c645ee3141448158b8f55c2e34940b8af442e23168b86c4e2e12508a5a92c2c39958b8264e2e018807a631917b0c505100562dfd570b7d2502debd58b78c382dda568b7494e2ac993cb7263d2749880b663321ea8c6850e0562dc5570b6f2502db3d10b6ac5a2da31389d092c2d9990869c62024e8d58b6434e1e98c98b623141430158b466602cd8d80b600602d6bd10b58c422d41954b4465417a1880b343542d78154b5d2602d4a4d0b423602cc8180b5af442d39954b406541799880b303542d63d10b56c552d530e0b529422d30d54b3e3541790c50b2e0542d44940b4ef442d331088ba64e20f9908b4a34e2d20d08b46f452d13d10b42c432d030e0b3e9362cf0d0cb3a3372ce0c50b36f452cd3d10b32c432cc30e0b2e93622e0d0c87833f20f0cdc6983151788c50b2c0432ca80dcb280362c9804cb240082c8d570b1d2502c63d38a56c382c32568af894e29ca4b07a46311c618945e06202c21960b069582c8d570b1b2502c5bd38a54c382bda538aee92c1e898c471662517798805043562c80094b12c402bd1960b0464c2c78d547a03252c75570b1b250294b0e0b0294e2bb24b079e6311c518945dc6201408d58b1955c2c5c940b14f442c4b138a5092c2c01938b106422c398f8afa6352bc18d0aea62022d8d3c87634b1e70c947123191768c5050005621d0d24ae831d2c35570b0b2502c23d58b06f442bd3134b04c412c0b0e0b0093629398809383572bf8d3cafc34b22d0d0c87233d20e8cdc79a3191760c504fe0562beb100af955c2bdc940af4f4e2bcbd10af093429318808b234f1e60c645d631413f0158a7355c2bbc940aecf442bab1085d46202ba19688703562b9d58079662513e8d80ad52502b1bd10ac0c422ac19547946251749880ae755c2b94940adcf592b7bd34ad2f442b8b134ac4c382afa4d8ae034f2298d0c8383371e48c645d03142b7c980add2542b69980ad83611e40c64ad606013e0150ad555c2b4c958ac2f442af3108aae6491e398945ce62013d8d58ad12602ada4d0ace3611e30c64acc0602ad24d0aca6542b20d548a23411e28c64ac755c2b14958ac2f442ab192478862517318804f43562b05570abf2562af3d10abac492ae30e0ab695a2ad2508aaa3492280d0cab23371e18c645ca31413c8158ab155c2abc940aacf442aab10889c64e20d19088a434e2aa0d084f005613b8d80aa60282a84940a9ef4e292b0e0a9694e1721880aa40292a6b100aa20602a85570a48c3817198804ec3562a7d570a9cf442a6b168a4692c2a61908a9063424d8d5c5c431413a8158a9755c2a53d58a92f442a424d0a4462020c0cd45c231413a0158a812601390d80a8755c29e19247846251701880a8ef602a301804e20541e08c64a8a0482a20090a8755c29fc958a766491e018945be6201380d58a840492a08094a8155c29fc940a7cf4e29ebd1089a34f21b0d2c77e31916f0c50a7955c29dc94089464e29d0d384de056295b1804dc66029bd570a692502993d38a4ac561df24c45ba92c2908d68a3834e29c8044a703601368d50a3e35829bd570a67250298bd38a54c561dea4c45b892c1361958a3634e29b00c4a5ec4029a8d80a5cc4029a5570a67250294b158a48c4a1de24c45b692c1359958a3c34e2995570a632502983d10a5ec5a2973138a50956291a528a5a93e1dd98945b46201350d58a3a04e2960108a32034295d570a55250294bd10a50c42293a538a4c94216c98804d2356292d570a48f44291b108a4494216c18804d0356290d570a4125628fbd10a3cc3828ea4d85ae3141338158a3955c28dc940a34f5628ca4d05ac3141330158a2125528549409faf4427bb10893295516aa4b04c865428c0138a2e0422874944a13250281bd3c9f8f4427b310889294f21aa52c8269431a5a4b45a892c2708d3c9b634326b0caca2c04f28a810ca2802b289804ca1af4428031049f6c3827aa4d8a246551699880a223541318d20a2155c287b1049f4c3827a24d85a46201310d58a1d55c286c9689fef4d27cbd109e6c42223a5345a292c13099589be34d2860158a160262854944a132502833d3c9f0f44279310897094f24c252c8249431a524b45a092c13019289cc34f26d0d0c9aa32b284012ca0e0272833d109d6934282995459e6202820d50a0755c2814958a032502803d689fef4427524d09fc64916718804be35627ec9449f925027dbd3c9f4f4b27cbd149f0f4425ba53c92e94b223250c86893f1a4a4b459a92c12f19289ca34f26f0d0c9a832b27bc9449ed25027abd3c9e8f4b279bd149e4f44278b13c9e0c4b277b10c9dcc3f276b0e49d8c38275a5389d494225b193c92c64b222990c86663f27498dc9d06331a4188459862012e8d289c804f26e810c9ce03726c00a49a601f2733d109cac3827224d89c665516598809c4354270d5709c125626fbd109bcc3826ea4d89b864916518804b835626dd5709b525026cbd589b093426b98f459262012d8d589ad55c26ac9409a8f44269b1089a495624a99584b4356262258096a360268818099cf44266b108992955261a55097092c25a0d509a0055267c98099493426119809660602673d10990955260a55096e92c2590d5099af442663154996c38265250898e655260195096c62025881509932502643d1098ec4225da538972942263193898a6422623d14986f44261310c982c3826024d897e64325f18dc97a62025e4980976660258018095e06025d3d80972660257018095a36025c3d1096ec3825b24d895835425abd14968f44259b10c964c38258a4d896064325798fc95c6372569884958620255810c95403725480d895001f253802094d55c2524940944f4e24cb0e07749321a3a4b092665a24219387186321ad1880922358248196094d55c251c940942f4e24c30e07729321a324b090664e1c598c88f862012c0d5894a01924fb1007706262410d6091e34c252557094725024bb0e076e9321a2a4b091c64e1c518c88f662012b8d5894555c250c940940f4424fb13893694b24b24b076c6261a2188091a34e24f0d0893a33e2428cd49003341c48c988f431412b015893895a1da98c091835a1da189091234e24dbd389283592440d608fc33524d0ca04aa0621d9989090e35a1d924c093355c24c494092ef4424b310868692c24319388fe64223c98804a835624a80a492894923e8ca892755c2494940922f562483d10904c4d247b10491cc38246a4d8918657245993c91464b244990c91063d24398dc90c6201d88c68684314129815890ac4024255709072502413d38902f4424024d08fe6201d80c6868231412901588fc95623e8d686b555c23e49408f6f4423d31088f292c23c558075e6261288d808e1250234bd108ccc4222c255489292c1d718988f155c23bc9408e8f5923abd348def4423b31348d0c38232a4d88906201d68c688eb26023a49508e66612390d8075831a23881804a005423855708df256233bd108c8c4222ba52488e92c1d5989849e35623749808c2934236998475431a23601808c093423599548a26412350d5075231a234d5708d1256233bd108ac94922324b07506261270d588cd55c232c9588c8f44231b1248c4c38230a5688c094222d995c8aa649228190c8be637222988074e31a12681588bd26022e8d808b806022db1088b464e22c990874c32412601888b155c22bc9408acf4422ab10889e94e225a5088a464e22a1908496056229d5888a5254228b1048a0936227992089c3541d28c60494062226bd88898f54225995089433c1d20c604920621d1989089355c224495888ef4422330e088a9361240d5848e36022200708832502203d3886ac381a024b086464e221807487cc40221018088355c21a30e067e92c1230d5888155c21fbd1087cc5a21da55c86692c19f188087a3422178cd048a05621e0180876f4e21d256487295821c18a885c34e21b8ca048806221b498885a340121818886b55c21a3d10866c4219ea4b08586421210d5886555c218bd58860f44217a4d085c65721698d485862019e0c50482056212498047e360213d57082e949209a4b0744626215bd8085406011f015074231a2148120850018213d57084725620b252482492c1d0189847a356213012484a01921255708472502113d38842f4420c992c8226201cf8c68840f6020f8d8083c06020e996873c32420e5588836f5420a98f08343541ce8c6047806220cc98883064011d818882f55c20b494082a94e20a19384740561ce189082755c2094940822f5611c8d587f4c601cd9890470360208016881955c201c940802f4e1cd189081e9601cc8c6081c06011b81507303181cb989081a03020655708052502003d387f2c561cb189046c35620580c47fac40205258072a31820481807f8c401fc2588810954203995880c6542028d588083541ca0c6046a062201d5708052501fbb15872662411a0d5880355c20049407fef4f1ff3d107fac5a1fe31387ec9561fda4f872431811981587f555c1fcc9407f0f4f1fbbd107ecc421faa53c7e894e1f9a5087e492c1c88c607a4c601e5b1687749601d7a5687369341c619804643601f881687e001c1f455707bf2501eebd38794c5a1e1313877cc381d7256874494e1cd24d067692c1bf19686da64e1b218807de0351f700a47da01d1e4253875864e1cc98a07d806011881507d6f4d1ee31087829421d099087306281f50d347d234c118018878ec581d5a56072e9341bd99607d155c1ef49407b6f4e1e8b158780c4e1deb0e07729561d0253872c93419d24b07166561b619386c66201178d587ce0311f300947ca0191ec310078c94e1d5193872a6281f201807c75621ebb1007a09621f1256878a94e1dc19887c265a1d499387286281ba0d646d43581f00d5870a34d1bd0d306e43411b40d0045c0621efd5707bd2501e7b158788c4e1de30e076e9561d4253872693419ca4b07146561bc99386c46201168d587bb55c1ee495c7b72501ed3d3c7b2f441ec31687aec4e1e7255878694e1eb250877692c1db195874e64e1ea990872462819c18807123561c20d3c6f034e1ea0d087a633e1b08c504580561e955707a32501e83d3c79ef441e7310879a94e1e6250876a6561d3193873c64219b98804560561e5d57479555c1e4c958790f5b1e3bd1078cc5b1e2b10c788c381e1a4d87686561d2990873a63619b188072035b1c18d0c6e23371b38cd86c0314115015878555c1e0c95c7812501dfbd587666561d2193866a6201c10d3c6ee34e1af8c504520561df557077b2501de3d10776c421d9255874694e1ce250866892c1bb19386cc6421140d5877555c1dcc940770f4f1dbbd1076cc421daa55876894e1d9a50876492c1d89938760642113815875f55d1d7557075b2561d63d6c756f441d5316c752c431d430e074e9361d3195874a6421d218d87466201c78d6c7023431b80cdc6ca3361af0c5044c0561d155707432571d0494073ef561cf195873a64e1ce188070034f1ba8d386ba31411281587372511cd4940732f4f1cc3d2c72ef451cb3d1072ac4f1ca310c726c381c924d872264a1c70d3c6fe3431b78cdc6b8314112012872094e1c7993871c6281c6818071955c1c5c940714f441c4b10871034e1c38d0870d5621ba3d6470af4d1c2310870695a1c1a5387049421c0996870264e1c019086fe6281b70d084460621bf55706fb2561be49406f6f441b531346f4c411bcb0e06f09361bb98d86ec6201ba8cd866631411101586e925a1b9c9406e4f5a1b8a5686e065a1b798a06dc35a1b6d5706d92501b5bd586d4f4e1b4bd106d0c4e1b399386cc6201b28d3866431411081586c955c1b1c9406c4f441b0b1086c094e1afa5086bc64e1ae99086b86281100d586b60561a3a58043a6601ac55706ab2501a9bd38696c381a025586769321988d6865634e1ad00446b236010e0d5065e3581ac55706a92501a93d38694c381a3255867493210d995865434e1ab80946a0c401ab0d8069ec401aad5706a92501a4b0e068a95619fa52867293210d195865c34e1a9d5706a52501a8bd106a0c5a1a7b13869092c1a2195867c64a1a718f867062610c8d5865a04e1a681086500341a60d8066e63019b189066a62419a24c069755c1a54940692f441a4310868695619ea5284306561960d3864e3421a3d57068d2501a2bd10688c421a1a4b068464e1a0990842e3561a0557067ef4419f310867a92c19e190842c35619dd57067525019cbd10670c4219ba55866c94e19aa50866892c199993866464210a8d5866355c198495865ef4419730e065a9361961880428056195d570655250194bd58650934193988042605618f4954631250185bd1060ac4217825545aa92c108995064c04e192810863925118bc940622f4f1853d10608c42174a53c5c894b170250c5ba92d16a24b058234f15d0d0c56832b192013c64604319100ac64201318dbd1061cc41184b0e060693619019545a662018f8d5042034818f557063ac4118430e0604936169188041e35618e557063725a186bd3460ef44180b1085ce94d168a4b041c65615f8d3463405618c809863125118bc940628f4f1833d10600c4217a253c5de94b16fa50c5b892d16824b041a64a1638d3c5723431598cac62c04b18a809c628f4417ca4d06266551679880624354188d570621256187c94061cf5a186bd105f0934186192459c6201060d586172511854940612f4f1843d2c60ef451833d105e694f177252c5cc943171a4fc5b692d166a4b041664a1630d3c57c3431590cac60b2511824940606f4f1813d2c602f451803d105fec4f17f312c5fac4317e30fc5f6c3917d30e05f294e17c25085e464f176992c5ca64317118fc5ee63717b18cc5b4621166188041434a162813c57a04317a80dc56e029158807c5e8f44179b0e05e49361788d505e155c177c9405dcf44176b1085b292c17619385d6642175188041235615780a45d355c17449585cef4417330e05ca9361040d585c955c171bd105c4c4216c24b05c26421038d585c155c16fc9405bcf561030d585bb55c16e49405b6f4416d31085b295616c252840a65616b81385ac04216ac9445a9250169bd3c5a4f4b168bd145a0f44167b13c59cc43166b0e0598936102192858634f15d8d0c56a337165813c59404316480dc590013163bd1058cc38162a4d85886551619880584354160d57058125615fbd1057cc3815ea4d857864915d988040635615d557057325015c3d5856e93415b18f456a6201010d5856955c159c940564f44158b1085609561579958402356156494454f250150bd3c534f4414ab1084fa94f13ba52c4e494313724b44c892c128993c48e64b11f990c47062b119189c43a62110898803fe34f0f38d0c3ac3420dc8cac33a31f1570138556f4414fb10c53cc4114cb0e052893613e190c4e263713698844c66201280d0c47c33711b8c7c46231b10e0c544203140f300dc3aa0360dc007c35a01b0ce004c32000f0c080242ea008156b104530c38149a4d84c46201180c6c41e3140ea00d855955c155c96053af4d14bbd10524c4213da5344c292c127993441c6200fe8d343a63420ba0c50554054154809855001a153c94052cf44148b10850494b138250c4d892d13024b04b064b11e990c46c62b117989c43662110698803ca3430e90d0836e32b0d60c9c33631f0c78c6c3003150b98c5054c04b1528124548027151806c54400f150d57054125014fbd6453cf5814ebd1051493414e19244be62014d8d2446a31f1170c6c4183140f201343f80410f100d439a0340b9002053525014cbd34530f4b14bbd1452cf44140a52c4f494313b24fc4d692d12f24b04ae64b127190c48c63f11a18ac45a62710d18844166200fd8d0c3e233f0db0cac3563270cd0c7c31c31b0bf8c542e231414ac940528f4d149bd2c524f45148bd10520c4b147b12451cc43146b0fc518c39145b0e0514942140192c4f264313a98fc51263714418cc4d462112e98804ac34b1268d0c48a33f1438cdc50c3331198c7c45831b10c8c544143140fd010c3e003f14280dc50803614180cc3c20290e600a036a01f0d5006c3320130c6803c2fc0090b80020505250140bd10500c42134a4b04fe64e13f190849834f1220d2c4563251048c5039604213ed5704f8f5913dbd104f4c3813ca4d84f03491250d0c4783371150c644103140fc01043940360cc004c2de00813bd5704ecf4413ab1084d092c13a19084aa35711d8d0c40e3140e481084e601d0cb804c31800f0b700204e555c138c9644e12501248d3c48634b1378cf44523191030c503be0350e300d02da00813755704db25913649404d6f4413531084d29561342528450625102988038a3420d48c942d831413381384cc04213280484c9250131bd344c4f4b130bd144c0f4412fb10c4bcc3812ea4d84a864b124190c48463f11c98dc43062110218803ee3430f78cfc3bc3370e20cd832c31f0c58c6c2fa3150b58c504b804312d80dc4b401f12c804c4b125012bbd104acc4212aa52c4a892c113989842e6201298d384a43420e181084a355c1283d6449ef4412730e049a936126195c496649125190c492637124188044c31a0fa81043ba0370e100d836801f0d4006c2d4008123d57048cf44122b108488957121a50c48492c10b18804823420e0810836602b0d3809c4800110b4802047f55c11f496447b25011e193c47664b11d18f44726201128c683b60350df00d02d000811c557046f25911b494046af4f11a3d10466c421120c603e804f0de81082ce0081195570463259118495c45f2501173d3c45af441163108456956115253845294211424b044e656113193844a64211218a042a6201118d3c44434e1108d084403140f9813c3dc04b0ed010c3780420d3009431401910f804c43c0110b3002043b55c10e496443725010d3d10432c4210c24b042e65610b192842a6260dd8d083123190b28c5042804e1098108424012108c940420f4d107bd2c41cf45106bd10418c43105b0e0414936104992c41064310398fc40c63710298844086200f90d0c3da33f0ec8cdc3743360d80c7c34a31b0be0c542c8314101810c404037100807c4000130ffd5703fd2500febd103c8c4d0fe31043f6c380fd24d83f26490fc19043ee6200fb0d243ea3410fa0c7c3e631b0f90c503b00360d7807c3260130bd80203e2f440f831083de92c0f7189c3da6200eb8d083d80420f581003d40340f480a03d001c0f3d5703cd2590f2c9403c8f4e0f1bd103c4c4e0f0a4d03c063d0ef98d43bc6200ee8d3c3b833d0ed8cd43b431b0ec8c503b004e0eb812835c01e0d200683240120c400382f40080eb49403aaf4d0ea3d2c3a6f450e93d103a2c430e830fc39ec390e730e039a9420e618a039634b0e50d0c39233f0e40cdc38e3330e30ca438a3150e20c5038604b0e1010c38203f0e000dc37e0330df00a437a0130de003c3760090dd002037355c0dc496436f2500db3d1036ac420da0d3c36634b0d90c943623240d80c5035e04f0d701083220130bc802035b2590d64940356f440d5310835292c0d4193c34e64b0d3189434a6200d20d0834604e0d101303420420d0010033e0340cf007033b55c0ce49643372500cd3d10332c420cc253c32e94b0cb24b032a6260ca189032604f0c9010832202b0bc00203212590c7c94031cf440c6b10831894b0c5a4b03146260c498803103420c3813830c04c0c281083080400c180d03040280c0c9643012500bfbd102fcc420bea4b02f86200bd8d382f43420bc8ca82f031e0bb80982ec01a0babd342e8f450b9bd102e4c430b8b0e02e09360b7990c2dc63f0b698dc2d86210b598802d43430b48cfc2d03370b38c7c2cc31b0b28c542c83140b180fc2c40360b0806c2c000f0ab49542a92510a74940288f4f09a3d1025cc4208a255420e94f07ea52c1ee943077a4b41c292c063195416664f051992c13064304518ac0fe62703318840a062001d8d502be04e0af01082a72510a6c940286f4f099bd1025ac42083253c1f894b07b250c1dc92d07024b016464f051192c12e64304498ac0fc627032988409e6200ae813c2b80430ad80ac2b401f0a93d1027ac4309e3104264c3809624d82b2655082190c1ea63707698841be6200ac0d5416034304b0cdc11031f03e8c6c0c83150270c502ae05401d01202ad55c0aab104262c38095a4d822665707a18dc1d862106f188018a35704a8cdc10e31f03e0c6c0c63150268c500720560aa55742a755c0a94968292f5b09dbd34260f44095310823895b089255c20694d079a50c1d692d06ea4b01a665b062195c15e64d04a190c10c62b03d989c0c462102618800703560a881582a00260a7806829d2510a6c940290f4f097bd10252c4208da53c22294b079250c1d492d06e24b01a464f061992c12664304298ac0f4627030988409662001b8d2829804b0a5809c29401b0a4bd14290f4409124d028e655081190c1f663f07498841b66200a30d5415c3430508cfc10831f03c8c6c0c03150250c5028a0540a2557428755c0a1496c2832570a0495827f25109f494027af5b09e3d68276f44090a4d023465b088195c27464f09c992c270649080990c1d062106d18801a235b0610d5c26e34f09b0d2c26a3490568d0c10631f03c0c6c0be3150248c5006c05609a49442672500993d3c262f4b0983d1425ef4408ca53c21e94b080250c1f493f073a4b41b292c068193c18264b056190c14063f04118ac0ee62702f188409062001a8d2825d251096c940258f4f095bd2c254f45094bd10250c4f093b12c24cc43092b0fc248c39091b0e024494e090a50823064f087192c1fe64307c98fc24063708f98cc1cc62106c188019e34f0600d2c15634304f8cfc23c33708e8ccc10231f03b0c6c0ba3150238c5006804a08e3d14236f4408d310c232c3808c24d822e35508b0d5015434304f0cfc12233702e0c5408c31408a815022955c089c95c225251088c940220f4f087bd1021cc42072a4b021a64f0861938216643085190821262005f8d5c15234f04e8d2c12034303a8c9421031f0360c640b63150228c50066056083d57420d55c082c958208f5b081bd10204c5b080b10c200c3807fa4d819835b05f0d5c1fc3490538d0c11e33703a0c640b43150220c5006405607ed5741f955c07dbd6c1f4f4407cb1081c892c07c190819635b05e8d5c11c34302c8c5408631401881581ef55d07b55701eb25b07a495c1e725107949401e2f560650d6c1783570530d3c13834b0780cf40e631902c0c5408431401801581df55d07755701db25b076495c1d725107549401d2f5b0743d3c1cef4407331081ca956072252819265b05d995c14a64f04d992c11864303918940ae621020988005e35607181381c4042070c9441c125006fbd3c1bcf4b06ebd141b8f4406db13c1b4c4306cb0e01b0936064193c17464b052190c13463f04598dc0ac621020188005c34a06b813c1ac04306a80dc1a801f069bd141a4f44068b10c1a0c38067a4d819c655066995019864306598fc1946370649884190620063815018d55c062c95c189251061c940184f4f060bd10180c4205fa55c17c94f05ea52c17894305da4b417492c03898980aa62005c8d3c17034e05b8d0c16c34205a8cac0d832605a0c5005a056059d57416555c058c958160f5b057bd1015cc5b056b10c158c38055a4d815465b054995c150649053990c14c63705298841486200380c68058056051d57414555c050bd6c140f4404fb10813c95b04ea55c13894304da4b413492c02a1880132342015815813155d04bd57012d25b04ac95c129251049c940124f56048996c120657047993c11c64b04698f411862104598800de31a015015811555d044d57011125b043c95c10d251042c940108f5b041bd3c104f44040b1081009560370c6005205603fd5740fd55c03ec96c0f925703dc9440f525003cbd6c0f0f4f03bbd100ecc4203aa5580e894e039a5080e492c03899580e064e03799080dc62802998800da35b0360d580d634f0350d380d23430340d080ce31401401580cd55d032d5700c925b031c95c0c5251030c9400c0f5b02fbd3c0bcf4402eb1080b895b02da55c0b494f02ca52c0b094302ba4b40ac92c02a99580a864a029989804e35602901380a2042028494409f2500273d3c09af4b0263d14096f44025313c092c4302430e008e936023193c08a64b022190c08663f02118dc082621020188004c34a01f813c07c04301e80dc07801f01dc940074f4d01cbd2c070f4501bbd1006cc4301ab0e0068936019992c06464301898fc060637017988405c6200168d2c0583430158cfc0543370148c7c05031b0138c5404c314012810c04803f01180dc044036010807c04001b00f804c03c00f00e802403800800dc94403525000cbd3c030f4b00bbd1402cf4400ab13c028c43009b0e0024936008993c02064b007990c01c63f00698dc018621005988001434f0048d2c0103430038cfc00c3370028c7c00831b0018c54004314000812800007f 19 6 13 12 1 8
def f7Data : Forest := fun i => decodeNode 12 25 0x18e5820072c10c7959833cacc31a5610ca2ac4051562034aae61c55024b2a80c5554032aaa001555024d2a78c7953a93ca9149e54724f2a14679502c38a6532053199029898794c0c40a5d4a0528250291d28147693ca2d31050c8cd28500914160289ef7a24f430e27a0c413d03349e719a4f18cd2785e893acc389d64964eb30e2738c813986409cb18e4e5b10271987136692c9b33154d98caa6cd269354c389a96264d400a264405131833d9761944ad00a254006929a94094b4a44a32532510c5127c93490432447c8d223e4c911f03488f84a047ba5323bcc991de0488ea32646f8122378c9118033e8bf4a145d24d62e0c5517003e8b831445ba5022acc991540248a84a04528ca224405110e0348844a044125221f52990f662886061c42718da13866d09c03684e7a44263d1210987d0849428424a642025320fde9107ac4083c4a441c98d20e5e9907002883701a41925220bd87105c93d82e49e41725020b189105602882b62641500760a4023050c4c82362441080a207d28103c32881e01440f2532075899038c4c81a62440331320118990046487f41a43fa2509f99e9afb83197dc18c3ee3121f41898f9cc4c7cc3243e01901efc080f7e01c7bf6243d2b131e8cc78f4233c7a10203cf8071e7c020f3e94879a49a3ca18d1e50068f2862878e3143c6b0e1de9898eec04277549ebba3d31dc8090ee4f4477101ebb8a501dc0650ee00287707a23b7a509dbd282ede94076f4963b78ca9dbc054edef4876e6263b70ca1db4050edac4876c7a23b5b105dad870ed604176b19e3b500f1da8c68ed231c76900e3b4bd11d9d882ecec3876749ebb3a4b1d9d890eccc487643143ae3131d3de88e9cc4174e61c3a724f5d39258e9c62074e3143a318a1ce0c50e6c94273431439a3131cb5e88e58c4172c61c39624f5cb1258e5862072c31439518a1c70c50e186286f631437818a1b88c50da66286bf31435cb121ab9898d58c4c6aa61c3480c91a3cc48d1c34268718a34381519b4092cd832466a312334bd119a0628c9265464661c31b18d98d866cc6c63463519a31a00d98cc052c66028633004319c9418c1e88c60f5462e1aa31700d18b4080c4ef446200043100151875298c3925061a7a230d313586987cc3494261a01230c8061864018c3294c61892830bbd1185d298c2c32861692830abd11854068c24f54611020306b101831882c152506099283040d51815e98c089406043203023d61809280c0464060201a3008121800068bfe0345fe01a2fec9417f1e88bf80295fc0142fe0d517e40a8bf2c405f89282fb0d517d4080be83485f30202f918c17c4660be20405f04982f78c917bc080bdd2505ed7a22f680d57b4068bda0545ec0242f601257ac07abd6f445ea4a12f525057a9280bd492c5ea3152f50ca97a9ea8bd2f485e93142f40ca17a1890bce00c5e761c2f30035799e88bcac385e53212f2bd11791870bc83425e432a2f08d517840a8bc32505de4aa2ee815177587abb8c385dc4a4aee25217724a0bb60325db02a2ed2501764c50bb23285d99282ec3d11761894bb094c5d861e2eb810175c018baf2505d67a22eb3139759870bac0355d6006aeb25317524a0ba6f445d361c2e998f574929aba264c5d19282e83d11741870ba0c545cb6242e5995172cc90b9400c5c162a2de31216f06a8b783485bb0062d93d516a9e88b42f445a061c2d02509681e88b3ac3859d49b2cebd11665e88b30c385984a12cc00d9661e88b2ac385957a22c9b0e164d26cb2634958a3262c40d2560d280b0205458032c2bfc9415e5e88af2c385794a12bca4b15e5298ac0f5455c3242ad8d2556e4a0a92c385494962a4a4d149d268a4725051a7a228d30e146866ca2431451232a2873d11414628a0a6544fc92827cb1513d86a89ec9404f59282798d513c98989e26344f101a278b1613bcc689de0344ef00c27749413b5e889da0194ed61c27624f53b12589d86494ec928275bd113ad89c9d6c384eb498a75a4b13acc7a9d6f444e361c271a4d938c66c9c63144e392826cbd113658709b2c404d87aa265bd11309e88982c384c14a1260bd112f987097c9364be7a2259bd112c98709649424b201b2593d112b587095a9364ad7a225530e12a8628954f444a861c25424d92a0c4095034c49e4a024719612340a891895848b621244a5392264a0902f4448161c240a50920525890293448032423f2531199ea88c4655462324a308d211852688b494045162121d19390e8cb087325843792821830e10c1258860c4042f32c217a4d10b64b08349543fe4a41fe9928ff4c907fa34a3fd1a41fe9950fe46a87f2c4e3f76209faa4d8fd40947ea9343f44ac1f09960f858987ba94e3d83271ec0d28f6129c7ae94e3d66271e7a4d8f38c9c79c9343cd0301e4c980f1c0c078e9423c47a71e00d00f0189c76e94e3b649b1d91958ec8c9c7646423b231b1d924d0ec40c075b2603ab0301d5a568ea12847506423a73151d33d38e8068074064e39f0271ce1950e680a87343413990121cc4940e5c04a72e65439602a1cb0d28e564a0728f443949281c9bd10e4d886726c383934a71c9a508e4e4a0724f443926219c930e0e4926c7246433923211c918d8e48c407252603919301c81950e3cc9071e94e38e3271c718a0e39268710c4c3856209c024d8e00cac7009403797a21b83138dc18986de31c36f9281aebd10d758706ba93635d3251aea4d0d0926867b2503297a2194b0e0ca526865033632018a1901950c71e8862631431332a1854940c1d8a86083543044a0181c940c046a8600c4c2ff31a17f80d0bfd8b05fa6342fd01a17e8060bf24a05f6f442fb00c97db0e0be927a5f492c2fa32497d4940be5e885f2c4e2f961c17ca4c4be52585f263d2f97a217930e0bc926c5e43362f218a17924d0bb12685c49342d732a16a4940b44ca85a12502ce7a21674940b35e8859ac382cd4a7166a508b34ca85989342ca7a2161b0e0b0d26c5866202c319b1618c50b0e4a0570f442b861c15c3100add26856c0082a67a214f8074a7402253804e29b92c14c0150a624a052e04929702714b3124a5589052a94029492c1498150a4e4a052404929262614898d0a446685232502906271483134a41898520c3829031b1480cd8a424a851ef5828f7aa14718d0a3866851c03428e7aa1468030a364a0518f4d28c7a21460134a3001a51925028b7a2145b134a2d898516c3828b4a4945a4c4a2d25851663d28b19e945bd50a28038512f54288008143b150a1a4a050af4d2857a2142b0e0a1529450a9492854a1142a4b0a14c8450a3292850149428130a1005050801c28449a13fa4d09d40224e0934267027132c9609880a84c5250261024930bd609824a04bef4d25f7a212fc940979e9a4bcf4425e62492f30e09792844bc33625e49a12e18f49512684a633c24a4ac122a4d0908c6a48464023c4a711d80748ecca846c35423662711a31388b529c458f5922b49b11599388a1eb244e936227321113c940895e9a44af44225621912b0e089526c44a62822431411098d08824b243ec4221f4a710fa50887c69c43e34221f19410fa4d085009c42525820f02a107c94083809241cf5820d9281063d34831e8841925020b7a6905bd1082d892416c3820b4a11058cd882e4a040af4d2057a2102b0e081526c40a9342034a00fda5507d52983e864c1f43140fa00407d00203e001c1ef0080f724d07b58703d89361ec3100f60c6c7b06283d8c381eb49b0f5a4b07acc403d631b1eb18a0f5b0e07a926c3d43141ea61c0f4a4d87a4c403d26481e51a40f2bd6078e4a03c4f4d1e27a20f131247898703c49421e24960f100c87898803c26341e149a0efbd507792683bcc401dd19a0eeb10076d2803b66401db0080eda4d07692803b26281d949a0ec00a07600383b00101d80270eba5007564b03a80541d49280e9812474c6903a40481d231a0e88cd07440683a32501cf7a68e7bd1073c06a39f2501ce7a20e7313473989839cc381ce49e8e724c473925839cf441cd6208e6b0fc73587239ac381cd49f8e6a4f473526e39a9331cd4968e6a4b0734c6e39a6331cd3108e6988073465639a3271cd0158e6809c7352683983341cc3140e5a4d07286683946281c901e0e4a4d07206503912501c77a68e3bd1071d25838e3261c749a0e34940715e9a38af441c561c0e2a508714c5038a9341c401a0e218a070c6523869341c201a0e118a07046783829341c00140e049406fde9a37ef441bf4960df8d0c6fc62837e0261bf6270df24d06f989c37a9341bd3270de98d06f469c37a3341bd18e0de80d06f52683792501bb7a68ddbd106ed8703769421bb3140dd8ca46ec6283769541b50080da19386ce4a0364f4d1b27a20d930e06c926c3643431b218a0d9004c6c86483609341af00c0d780706a002034c9341a51a08d20cf4690632348f4d1a37a20d1b0e068d26c3466201a31a18d18cfc68c6323463141a301b0d1a4d0689e9a342f441a161c0d0a4d8684c403423431a119f8d08c646846283420361a17a68d03d106818703409361a04960d0188068068634033f1a018c8d00c5068006c340f4d19f7a20cfb0e067d26c33e62019f01b0cf995066405033094e1969280cabd34655e8832ac3819549b0ca990c654c4032a01f1953120ca24d064c6303266301920140c6804063126831263d18818d0c43d3461de8830ec3818749b0c398fc61cc4030e31a18718a0c380d861d26830cf4d1857a20c2b0e061526c30a63f1853100c28c6861462830a0361857a68c23d106118703089361844960c218fc610c4030831a18418a0c200d8611e9a306f4418361c0c1a4d860c62830603618302a0c124d05ec6482f46241790248bb49605d40922e8f581737a68b93d105c9e9a2e2f441716248b8b0e05c52842e20361717a68b63d105b18702d893616c3140b3bd34595e882cac3816549b0b29880595e9a2c6f4416318a0b1802058d2aa2bc65515e4a48ae99245740b42ba63115c4990ad99085686842b203715801b0ac007c5600262b0008158aae0ab49405580b22a895515332a8a98d5054eab82a4042152aae0a88108546ab82a00421500270a7813c53806e29c02b14eaae0a6813853401029b55c14c0270a6557052c09c29606014a02a0a501545240922932501483270a4494051c69c28ef451467a20a3010c51803e28c0131460040a301605140b22886601431b00a1818050eac828555c1419280a0d5704fc0ac27f25413e03009f3d244f5e8827b55c13c92b09e25604eaab827325013932489c25644dccb026f55c13692809b01384d409e26803713401589a25544cccaa266354133aae09955704c64b426205613101909880984c64a226125013002589800cc4c004e26004e12f021097813c4b808625c02b12e00f89731544b58a825a65512d1aa89681504b6ab8258c4112c4a009655704ae4b425605612b01f09580984ac03425725112a928095012c4a807e25402712a00d8953d104a4caa25235512902a094d5704a24a0250f5912862709431344a1898250c3812831b09418d04a066c250334128aae093c95849e4a024ef5a1277a2093992449c69224f55c1267ab0933d344998b024c63412619a09355704964a024af5a1257ab092bd38495e9424a056125027092809849403424a00d125006092c9444924a0248f4f1247a58923d14491e8824804f124025892010c49007e24802b124013892007c49003624800d12461c891b0e048d27a246937123499891a4b448d2582466491231a4891c94448a4a0244f4f1227a58913d14489e88244c4f12262709130e048929e24494b12249889124b448925824464312231f89118f448868624433f12219e89155704864a0242f5612161c090a56848529c24233d121aae0904940481e88240c5a1206270902508480c9c240620120aae08fc94047deac23ec3811f4ad08fa53847cc7a23f55c11e92808f3d104798b423cc4e11e32108f0d3847862823c06011d02a88e498046de88234f4411962a88cb0e04652842332501187a208c310846069c2303421187a288bbd1045d88622ec3811749b08b8d0c45c66e22e3141177a288b3d1045988622cc3811649b08b010c45806e22c03611600988b002045aab82240251121aa888d5704424a022155c10f928087bd1043d89c21e64210f31f087d5704364a021af5610d7a2086b10443587021a93610d1a78868d2c43588021955c10b928085bd3842de8821693410b9280853d1042988421465a109aae083494041989a20c34f106930082c950414cc020a361105030082d5704124ac2092601031b0881818040cca8204355102aae080c958405e8820355c10092b0803d10401892200c381004ad080250840066e20155c0ff92807fbd103fd8841fe3420ff01407f00a43f40c01f955c0fbaae07d3d103e98b41f46420faaae07cbd583e5e881f29340f97b007b01803d80901e80240f4aae07981243cc04a1e755c0f29280793d383c9e881e555c0f19280788d383c40221de3600eeaae07580c43ac6c01d555c0e8928074557039e4a01cef440e762d073b13839d27c1ce0420e7aae0734940399e881ccc420e64a7073250839aab81caf440e5621072a508396ab81c92560e47a207230e039126c1c955c0e3928071bd5838d2681c604e0e2021071013c3840861c202b0e100987099543806a81c155c0df62086fd57037a4b41bc0560de01306f49443764a01ba04b0dd01386ebd10370caa1b83540dcaae06dc95836e4a01b6f5a0db7a206d992436e4a21b52500da7a786d3d2c369e8a1b4f440da92886cc940365e9e1b2f4b0d97a286cbd1036589e1b2c4b0d962186cb0fc3658721b2c380d94a706ca508364c6e1b26330d901b86cbd103618701b09360d832a86c0d50362ab81af2560d77a206bb0e035d26c1ae6490d7aae06b4940359eac1ac9340d631e86b55703564a01aaf440d562106aa5583540c01a80550d39300693d10345e881a0c550d061c06825083424a019ef440cf621067993833cc8419ef450ce7a2067310c33987019c9360ce32186718dc338c4019d2600cd330066bd8032ccc0196f440c961c064a4d8325e8a190f440c862186430e032126c1906430c831f86418dc320c421906200c802186400dc32006c19001f0c8004064557031003218955c0c292806155703064a0182f440c16270608d0830467c18295a0c07a705f0ca02faab81772500bb7a205db1082ec0521769490baaae05cc9402e5eac172f440b962085cb0e02e526c1726570b932785c992c2e4c8617263d0b931b85c98802e588017155c0b792805bbd382dde8816e9340b731005ba5582d86b416d2500b57a205ab1082d525816b55c0b292805931342ca4c01632540b13308588d802c40c016355c0b092b05849802bccc215e0600af32a8570d502baab815b2560ad7a2056d5702b24ac158f440ac62485630e02b12b41589420ac31b85649802ac6c01560600ab62105519382a8c8415555c0a9928054bd102a58841526420a9ab105449502a18821509360a83240540d502a1ec414ef540a732a0538cf029eab814b2560a57a2052b0e029526c14a01c0a400e851818028aab814355c0a07a2050316828068414006009f7a704f25642792b013c62a09e19404f4988276ab8136f4409b62104dd570269eac134f4409a49a04d195c268c6a13462009a7b004b818025c09012a018095aae04a012425003212955c093928049bd3824de88126f600921b00490180248cb41235620907aa0480d502424c411e64008faae047494023929c11c64e08eaae0464940231eac11805a08b4b0044818022406010f55c08601884325802140c010a95408432b04219502106ac108354084aae041c94020eab81052500827a78413d102098b4104c4e08249f04155702064a0102f4f0817a2040b10820529e10294e0814a1040a4b02040b410001c08001a83f80a41fc03a0fe06007e7a683e8d341f46980fb55c07b01883d80941ec0320f606007aab103ca5681e4cb40f2356079aae03c49401e2ab80ef25707792803bbd3c1dde880eec5a07762703ba5081dcc840ee34207719f03bd5701da4a00ecf4f0767a203b31081d929c0ec942076aae83ad5701d64ac0eaf5b0757a203ab16c1d58860eac3807549b03ad5701d24ae0e92500747ab03a55701ce4a00e6f44073621039d5701ca4a00e4f4f0727a203931081c92ac0e494e0724a103924b01c8c9c0e4642072aae838d5701c64ac0e2f5b0717a2038b16c1c58860e2c3807149b03899581c4c840e2636071310038d5701c24ae0e12500707ab03819581c0c9c0e0620070928837c9401bde9e0def4b06f7a2837bd101bd89e0dec4306f61c037a4d81bcc940de94e06e32703718a01b80c00dd55c06d928036bd101b58840da34e06d1a1036d5881b1e9a0d8c4206c4a703625081b0c9c0d864206c31403655701ae4ac0d725006b7a2035b1041ad8700d693606b31b03598801ac66c0d725a06a9280353d681a92b40d465a06a3140350d681aaab80d32500697ab034bd381a5e880d2c4e06932703498801a469c0d355c0689280343d101a18840d094e0684a103419381a0c840d062806802b03400441986c00cb55c0620128310d80186ab80bf25005faae02f4940179e880bcc5a05e62702f18f81780840bc36005daae02bc94015de880aec42057aae02b4940159e880acc4205649602b1938158c840ad55c0557a202ab1081552580aa642055aae02a4940151e880a8c420544ab02a25381512840a892c05432702a1908152ab80a72560537a2029b0e014d26c0a6620053aae0294940149eac0a493405231002901381440840a204f05002182800ac1400260a065504f1aa027d57013988209d55c04d92d026815813404c09b25104c928026012c13004e098f4404b32a8258d5012eab809525604a9280253d68129e8809464904a928824c940125e9e092f4b0497a2824bd101264a20912500487a78243d2c121e8a090f44048627824312c121886090c3f04861c82430e012129c09094204831b82418cc12006e090f4404761c023a4d811c6a808f55c0469280233d1011988408c64e046321023188011aab808b2560457a2022b0e011526c08b55c0447a20223108110c8408955c043928021bd5810eab80852500427a202131081092ac08494a042027021010810a4a20832500417a7820bd2c105e8a082f44041627820b10c105870082936041027820810c10406e0820130417a202030e010126c0806550403100200d50102ab807f25603f7a201fb0e00fd26c07e64903f31001fd5700fa4a007cf5603e49a01f18f40f8c4007d55c03d92801ebd100f588407a95603d32b01e81380f188207555c03992c01c81500e404c07201a03992801c012c0e009207002703800d81c003c0e2ab806f2500377ac81bbd600dde8806e6490371a481bc9400d9e9a06cf4b0367a281b3d100da4a006af4d0357a581abd140d5e8806ac4b03562481ab10c0d587e06ac3903561c01aa5080d4c6e06a63303519b81a8ccc0d406e06a03603501981ac9400d1e88068c4203432701a19080d2ab8066f590337a2019b0e00cd26c066349033aae0193d100c988406464203200e81955700c64b206325003119e818d5700c24b20612500307a201831080c12ac06094a03002701801080c002406125002f7a6817bd2c0bde8a05ef4402f621817b0e00bd26c05e04302f01b817807c0bc02605f25002e7a201731080b929605c92c02e1a70170d080baab805af5902d7a2016b0e00b526c05a65702d324816990c0b4c6e05a62002daae0163d100b188405895702c4a181624b00b068405801102caae015c9640ae4a005664f02b32581598f40acc4005755c02a92c81549400a9e9e054f4402a62101555700a64b2053257029928014bd3c0a5e88052c420294ab014a5380a528405292c02932b01499380a4c840526280291a78148d380a468405231402900981480440a6ab80512590289280143d100a188405092c02832b01419280a0c4c05004e02802101400480a24a004ef4d0277a5813bd1409de8804ec4302761c013a4d809cc9604e64302731f81398dc09cc4204e62002702181380dc09c03e04e013027aae0134940099e8804cc4102661c01324d8098c9204c6410263100130d2409868204c31f02618d8130c50099e8804ac42025496012989c094c4004a04202502001280d009405004a01c025aae01249640924a0048f4e0247a2012313809126804863d02431a812188009069e04833d02419a8120c6c09062804804e024025012494008de9a046f4b0237a2811bd1008d886046c3f02361c811b0e008d2840466280231a58118d0c08c67e0463370231998118ca408c62a046314023025811810c08c07e04603702301981180a408c02604600f023004811802008eab80452590229280113d1008988404434f0221a58110c94088648044314022027811010808a4b20432500217a2010b10808525804264f0213258109894084c40042342021027010813008408404204002101a0108070086ab80412590209280103d1008188404094f0204a581024b0080c4c040624020027810010808005604125901f92800fbd1007d88403e94b01f49600f989807cc4003e34201f02700f813007c08403e04001f01a00f80a007e4b203d25001e7a200f310807925803c62001e1a700f0d0807865403c31e01e01300f0068079e9a03af4501d7a200eb10c07587003a93601d32180e98fc074c6e03a62101d31000e8d0c07467e03a33701d18f80e8c6c07462a03a31401d01f80e80d807403603a00f01d02700e010807009e03604301b01580d807c06ccaa03435501a02a00d557006588203355d018aae00c49680600ac03002601800d00c494405e4a002e04b01701380b806c05de8a02cf4401632a80b0d540580a802d55d015aae00ac96c0564ae02b25601592880ac940055eb602af5a0157a200a993c054c9602a6490151a780a8d2c05469202b25101492800a3d3c051e96028f450147a200a494404e4a0026f4f0137a5809bd1404de88026c4f013625809b10c04d87e026c3901361c009a53804d2840266370133198098cdc04c666026f450127a2009310c0498700249360121aa8090d500480a802555c01192b808c9440464a0022f4f0117a2008b108044c9e02264e0113218089908044c4002231f011aae80855700424ac020f5b0107a2008316c041886020c3801049b0080d24042aba01f55c00f7ad807bd1003d88401e64200faae807557003a4b601d25700e9288074940039eac01c33d00eaae806d5700364b601b25700d928806c940035eb601af4f00d7a2006b1080352ac01a94a00d02700681080364a201925000c7a78063d2c031e8a018f4400c627806310c03187001893600c027806010c03006e01801f00c7a2805bd1002d886016c3800b49b005995402cca801664300b31f80598dc02cc4201662000b02a005d57002a4ae01525100a9280053d3c029e88014c4200a4ab805253c02929601494300a49680524b002869e01434e00a1a18050d0802865601431400aaae804d5700264ac012f5b0097a2004b16c025886012c3800949b004996c024cae01264900932180498dc024c42012620009aae8045570021eb6010f44008621004256c0212ae01094300849680424b002068401155d007aae003c96c01e4ae00f251007928003bd5801ccb600e657007327803992c01cc7a00e621007310003d57401aab800d25b00692b803494401a4a000cf5b0067a78033d1001988400c956006aae802d5700164b600b257005928802c940015eb600af4f0057a2002b1080152ac00a94e0054a1002a4b0014cac00a64e00532100298a00146b600a3560051a78028d3801468600a34200518a002d574012ab800925b00492b80249440124a0008f5b0047a78023d1001188400895b0044ab802253c01129600894300449680224b0010cac00864a0043130020138010084009251003928001bd3c00de96006f450037a2001b13c00d886006c3800349b001993c00cc9600664300331f80198dc00cc42006620003027801810c00c06e00601f0039280013d34009e96004f450027a2001310c009870004936002325801190c008c7e004637002310801188000869600434300219f8010cdc00863e00431b00218a8010c5000808600403f00201b80100d800803e00401b002009801003c008012004008002928800c940005e9e002f4b0017a2800bd1000589e002c4300161c000a4d8004c9e00264b00132180098fc004c6e0026210013100008d3c00469600234300119f8008cdc00463e00231b00118a8008c5000409400207f000 i
def f7Tags := dagTraceTagged f7Mask 107 (dagTagBases f7Stock 0x1ee7278e3ffa6637fd90e0c18304233f063e2bfbfd01c5e2950a14040241f0e026c46307842c58b1683fb40062080063980a1f9f0810c198ac92d277ec6024e8b57eed85087a8e3d8c1e7a04949ebedbbba001e080f810082b0037f07fc1 0x44520003bfe2e14fb50c08102048936c61e6bcb850081e09102040e0801300006040002800c18306cc124018200006180001d9b0001c11cba9ada3fac602460953e6ca500fb2ebdc80efa04901cbad3a80025ec800010083f0037d03f40 107) 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNodeFast f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 2832 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 2832 f7States f7Moves f7Links 0 token s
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
theorem f7Blk_2272 : treeBlock 2272 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2304 : treeBlock 2304 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2336 : treeBlock 2336 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2368 : treeBlock 2368 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2400 : treeBlock 2400 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2432 : treeBlock 2432 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2464 : treeBlock 2464 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2496 : treeBlock 2496 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2528 : treeBlock 2528 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2560 : treeBlock 2560 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2592 : treeBlock 2592 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2624 : treeBlock 2624 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2656 : treeBlock 2656 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2688 : treeBlock 2688 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2720 : treeBlock 2720 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2752 : treeBlock 2752 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2784 : treeBlock 2784 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2816 : treeBlock 2816 16 f7Check = true := by decide +kernel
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
theorem f7Mrg_0_2240 : treeBlock 2240 64 f7Check = true := @treeBlock_merge 2240 32 32 f7Check f7Blk_2240 f7Blk_2272
theorem f7Mrg_0_2304 : treeBlock 2304 64 f7Check = true := @treeBlock_merge 2304 32 32 f7Check f7Blk_2304 f7Blk_2336
theorem f7Mrg_0_2368 : treeBlock 2368 64 f7Check = true := @treeBlock_merge 2368 32 32 f7Check f7Blk_2368 f7Blk_2400
theorem f7Mrg_0_2432 : treeBlock 2432 64 f7Check = true := @treeBlock_merge 2432 32 32 f7Check f7Blk_2432 f7Blk_2464
theorem f7Mrg_0_2496 : treeBlock 2496 64 f7Check = true := @treeBlock_merge 2496 32 32 f7Check f7Blk_2496 f7Blk_2528
theorem f7Mrg_0_2560 : treeBlock 2560 64 f7Check = true := @treeBlock_merge 2560 32 32 f7Check f7Blk_2560 f7Blk_2592
theorem f7Mrg_0_2624 : treeBlock 2624 64 f7Check = true := @treeBlock_merge 2624 32 32 f7Check f7Blk_2624 f7Blk_2656
theorem f7Mrg_0_2688 : treeBlock 2688 64 f7Check = true := @treeBlock_merge 2688 32 32 f7Check f7Blk_2688 f7Blk_2720
theorem f7Mrg_0_2752 : treeBlock 2752 64 f7Check = true := @treeBlock_merge 2752 32 32 f7Check f7Blk_2752 f7Blk_2784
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
theorem f7Mrg_1_2176 : treeBlock 2176 128 f7Check = true := @treeBlock_merge 2176 64 64 f7Check f7Mrg_0_2176 f7Mrg_0_2240
theorem f7Mrg_1_2304 : treeBlock 2304 128 f7Check = true := @treeBlock_merge 2304 64 64 f7Check f7Mrg_0_2304 f7Mrg_0_2368
theorem f7Mrg_1_2432 : treeBlock 2432 128 f7Check = true := @treeBlock_merge 2432 64 64 f7Check f7Mrg_0_2432 f7Mrg_0_2496
theorem f7Mrg_1_2560 : treeBlock 2560 128 f7Check = true := @treeBlock_merge 2560 64 64 f7Check f7Mrg_0_2560 f7Mrg_0_2624
theorem f7Mrg_1_2688 : treeBlock 2688 128 f7Check = true := @treeBlock_merge 2688 64 64 f7Check f7Mrg_0_2688 f7Mrg_0_2752
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_2_256 : treeBlock 256 256 f7Check = true := @treeBlock_merge 256 128 128 f7Check f7Mrg_1_256 f7Mrg_1_384
theorem f7Mrg_2_512 : treeBlock 512 256 f7Check = true := @treeBlock_merge 512 128 128 f7Check f7Mrg_1_512 f7Mrg_1_640
theorem f7Mrg_2_768 : treeBlock 768 256 f7Check = true := @treeBlock_merge 768 128 128 f7Check f7Mrg_1_768 f7Mrg_1_896
theorem f7Mrg_2_1024 : treeBlock 1024 256 f7Check = true := @treeBlock_merge 1024 128 128 f7Check f7Mrg_1_1024 f7Mrg_1_1152
theorem f7Mrg_2_1280 : treeBlock 1280 256 f7Check = true := @treeBlock_merge 1280 128 128 f7Check f7Mrg_1_1280 f7Mrg_1_1408
theorem f7Mrg_2_1536 : treeBlock 1536 256 f7Check = true := @treeBlock_merge 1536 128 128 f7Check f7Mrg_1_1536 f7Mrg_1_1664
theorem f7Mrg_2_1792 : treeBlock 1792 256 f7Check = true := @treeBlock_merge 1792 128 128 f7Check f7Mrg_1_1792 f7Mrg_1_1920
theorem f7Mrg_2_2048 : treeBlock 2048 256 f7Check = true := @treeBlock_merge 2048 128 128 f7Check f7Mrg_1_2048 f7Mrg_1_2176
theorem f7Mrg_2_2304 : treeBlock 2304 256 f7Check = true := @treeBlock_merge 2304 128 128 f7Check f7Mrg_1_2304 f7Mrg_1_2432
theorem f7Mrg_2_2560 : treeBlock 2560 256 f7Check = true := @treeBlock_merge 2560 128 128 f7Check f7Mrg_1_2560 f7Mrg_1_2688
theorem f7Mrg_3_0 : treeBlock 0 512 f7Check = true := @treeBlock_merge 0 256 256 f7Check f7Mrg_2_0 f7Mrg_2_256
theorem f7Mrg_3_512 : treeBlock 512 512 f7Check = true := @treeBlock_merge 512 256 256 f7Check f7Mrg_2_512 f7Mrg_2_768
theorem f7Mrg_3_1024 : treeBlock 1024 512 f7Check = true := @treeBlock_merge 1024 256 256 f7Check f7Mrg_2_1024 f7Mrg_2_1280
theorem f7Mrg_3_1536 : treeBlock 1536 512 f7Check = true := @treeBlock_merge 1536 256 256 f7Check f7Mrg_2_1536 f7Mrg_2_1792
theorem f7Mrg_3_2048 : treeBlock 2048 512 f7Check = true := @treeBlock_merge 2048 256 256 f7Check f7Mrg_2_2048 f7Mrg_2_2304
theorem f7Mrg_3_2560 : treeBlock 2560 272 f7Check = true := @treeBlock_merge 2560 256 16 f7Check f7Mrg_2_2560 f7Blk_2816
theorem f7Mrg_4_0 : treeBlock 0 1024 f7Check = true := @treeBlock_merge 0 512 512 f7Check f7Mrg_3_0 f7Mrg_3_512
theorem f7Mrg_4_1024 : treeBlock 1024 1024 f7Check = true := @treeBlock_merge 1024 512 512 f7Check f7Mrg_3_1024 f7Mrg_3_1536
theorem f7Mrg_4_2048 : treeBlock 2048 784 f7Check = true := @treeBlock_merge 2048 512 272 f7Check f7Mrg_3_2048 f7Mrg_3_2560
theorem f7Mrg_5_0 : treeBlock 0 2048 f7Check = true := @treeBlock_merge 0 1024 1024 f7Check f7Mrg_4_0 f7Mrg_4_1024
theorem f7Mrg_6_0 : treeBlock 0 2832 f7Check = true := @treeBlock_merge 0 2048 784 f7Check f7Mrg_5_0 f7Mrg_4_2048
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 2832 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c10Lower) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def raw7 : List (BitVec 128) := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000
]

def goal7 : BitVec 128 := 0xffffffeaffffffa8ffffffc0c0c00000

def target7 : (Fin 7 → Bool) → Bool :=
  fun x : Fin 7 → Bool => (340282365257147049058956783282970165248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem tableIndex_testBit7 (r : Nat) :
    PEqualNP.MetaComplexity.tableIndex (fun j : Fin 7 => r.testBit j.val) =
      (if r.testBit 0 = true then 1 else 0) +
      (if r.testBit 1 = true then 2 else 0) +
      (if r.testBit 2 = true then 4 else 0) +
      (if r.testBit 3 = true then 8 else 0) +
      (if r.testBit 4 = true then 16 else 0) +
      (if r.testBit 5 = true then 32 else 0) +
      (if r.testBit 6 = true then 64 else 0) := by
  simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero]
  omega

theorem hRaw7 : hcsCheckPow (fun r => (raw7.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem hGoal7 : hcsCheckPow (fun r => goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  dsimp only [target7]
  simp only [tableIndex_testBit7]
  decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target7 t → 12 ≤ t := by
  intro t h
  have root : Lower (fullMask 128) (raw7.map BitVec.toNat) goal7.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) raw7 goal7 12 target7 hRaw7 hGoal7 root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.and, [0, 6]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.and, [9, 11]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.and, [8, 13]⟩,
  ⟨.or, [3, 14]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.and, [15, 16]⟩,
  ⟨.or, [12, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem hWitnessEval : (witness.gates.foldl hcsStep raw7).getD witness.output 0 = goal7 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target7 12 := by
  have hfan : FanInTwo witness := by
    intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
  exact ⟨witness, hfan, Nat.le_refl 12, hcsWitnessEval (n := 7) raw7 goal7 witness target7 hfan hRaw7 hGoal7 hWitnessEval⟩

end PEqualNP.Outside.V_meta_112890__k12_aux

open PEqualNP.Outside.V_meta_112890__k12_aux in
theorem PEqualNP.Outside.V_meta_112890__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257147049058956783282970165248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257147049058956783282970165248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨upper, lower⟩
