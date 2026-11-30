import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113763__k11_aux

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

end PEqualNP.Outside.V_meta_113763__k11_aux
namespace PEqualNP.Outside.V_meta_113763__k11_aux.PackedRect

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

end PEqualNP.Outside.V_meta_113763__k11_aux.PackedRect
namespace PEqualNP.Outside.V_meta_113763__k11_aux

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

def d0Mask : Word := 0x11111111111111111111111111111111
def d0Goal : Word := 0x11111000100010001010000000000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [26672, 301124, 550948, 813076, 1087500]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[52, 60, 76, 92, 108, 112, 120, 116, 124, 52, 60, 76, 28, 44, 48, 56, 84, 88, 100, 104, 72, 80, 20, 12], rfl⟩
def d0Sample : DagSample := (0x60702a1d0c8742c170586c281c0c070321b0904c0e170383c160f0a85c1c0f0184c0a0d04834221306034, 19)
def d0Links : DagLinks := dagLookupLinks 0x119 0x389001f 3 1 11 2 1 3
def d0Data : Forest := fun i => decodeNode 1 12 0xc4903e i
def d0Tags := dagTraceTagged d0Mask 19 (dagTagBases d0Stock 0x7fe52ef35becfb467f93cfff 0x3bc42ab14ba8da463d834bde 19) 5 d0Data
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

def d1Mask : Word := 0x44444444444444444444444444444444
def d1Goal : Word := 0x44444444440044004040000000000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [27698, 300098, 551974, 814102, 1086474]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[54, 62, 74, 78, 90, 94, 98, 102, 114, 110, 106, 118, 30, 38, 46, 50, 58, 66, 70, 82, 86, 26, 10, 34], rfl⟩
def d1Sample : DagSample := (0xf1788c662b178345a21188a45a071383c3e170f88c4e1d0f8144a0b0d84c36211286436, 16)
def d1Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d1Data : Forest := fun i => decodeNode 1 2 0x0 i
def d1Tags := dagTraceTagged d1Mask 16 (dagTagBases d1Stock 0xfe5249adb5adb7f2e3ed 0x6c4200a5b52993b0e3cc 16) 4 d1Data
def d1States := dagTrace d1Mask d1Stock 4 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNodeFast d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 0 d1States d1Moves d1Links d1Sample d1Tags
def d1RootAt (token : Nat) : Bool :=
  let s := rootState d1Stock 4 token
  !dagAllowedRoot d1Witnesses s.2.1 || dagLocal d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) s ||
  dagRef 0 d1States d1Moves d1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1RootAll : treeBlock 0 32 d1RootAt = true := by decide +kernel
theorem d1Blk_0 : treeBlock 0 0 d1Check = true := rfl
theorem d1Roots : dagCheckRoots d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) d1Witnesses (dagRef 0 d1States d1Moves d1Links 0) d1Stock 4 = true := d1RootAll
theorem d1Known : Known d1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1Lower : Lower d1Mask d1Stock d1Goal 5 := by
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
def d1Fact : Bound := (d1Mask, d1Stock, 5, d1Goal)

def d2Mask : Word := 0x5050505050505050505050505050505
def d2Goal : Word := 0x5050404040004000000000000000000
def d2Stock : List Word := [0x4040404040404040404040404040404, 0x5000500050005000500050005000500, 0x5050000050500000505000005050000, 0x5050505000000000505050500000000, 0x5050505050505050000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [37960, 300098, 581728, 836674, 1086474]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[74, 90, 98, 112, 120, 114, 106, 122, 74, 90, 98, 112, 66, 82, 88, 96, 104, 50, 56, 58, 10, 72, 80, 26], rfl⟩
def d2Sample : DagSample := (0x151a8b078341a84462291c8c0620d168a070341e0a45a2c168144a21188c07021128904a, 16)
def d2Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d2Data : Forest := fun i => decodeNode 1 2 0x0 i
def d2Tags := dagTraceTagged d2Mask 16 (dagTagBases d2Stock 0xfffffd8c4be4e2f3be7b 0x6defb4844b60e2b19a5a 16) 4 d2Data
def d2States := dagTrace d2Mask d2Stock 4 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNodeFast d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 0 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 4 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 0 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
theorem d2Blk_0 : treeBlock 0 0 d2Check = true := rfl
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 0 d2States d2Moves d2Links 0) d2Stock 4 = true := d2RootAll
theorem d2Known : Known d2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 5 := by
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
def d2Fact : Bound := (d2Mask, d2Stock, 5, d2Goal)

def d3Mask : Word := 0x50505050505050505050505050505050
def d3Goal : Word := 0x50505040500050005050000000000000
def d3Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [52324, 301124, 550948, 813076, 1087500]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[102, 54, 60, 62, 76, 78, 92, 94, 52, 108, 116, 110, 100, 30, 38, 44, 46, 70, 84, 86, 28, 12, 68, 14], rfl⟩
def d3Sample : DagSample := (0x3c5e0f0f85c3e2b178385c0e0f0583c2a1701c4e0b0d84c3623138184c0a0d0483422130c866, 17)
def d3Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d3Data : Forest := fun i => decodeNode 1 2 0x0 i
def d3Tags := dagTraceTagged d3Mask 17 (dagTagBases d3Stock 0x133336666ffb33fe65e1e1 0x22232222eea23ba21e1e0 17) 4 d3Data
def d3States := dagTrace d3Mask d3Stock 4 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNodeFast d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 0 d3States d3Moves d3Links d3Sample d3Tags
def d3RootAt (token : Nat) : Bool :=
  let s := rootState d3Stock 4 token
  !dagAllowedRoot d3Witnesses s.2.1 || dagLocal d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) s ||
  dagRef 0 d3States d3Moves d3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3RootAll : treeBlock 0 32 d3RootAt = true := by decide +kernel
theorem d3Blk_0 : treeBlock 0 0 d3Check = true := rfl
theorem d3Roots : dagCheckRoots d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) d3Witnesses (dagRef 0 d3States d3Moves d3Links 0) d3Stock 4 = true := d3RootAll
theorem d3Known : Known d3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Lower : Lower d3Mask d3Stock d3Goal 5 := by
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
def d3Fact : Bound := (d3Mask, d3Stock, 5, d3Goal)

def d4Mask : Word := 0x550055005500550055005500550055
def d4Goal : Word := 0x550044000000000050000000000000
def d4Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [50272, 288816, 550948, 813076, 1098786]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[52, 54, 98, 102, 112, 114, 116, 118, 52, 54, 98, 102, 38, 48, 50, 96, 100, 22, 34, 66, 70, 80, 82, 84], rfl⟩
def d4Sample : DagSample := (0x191c88c66321d0607021188c070131982c36130d864363219844620a0d04834180d0c062, 16)
def d4Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d4Data : Forest := fun i => decodeNode 1 2 0x0 i
def d4Tags := dagTraceTagged d4Mask 16 (dagTagBases d4Stock 0xfe31ffffb5ce63eecbf1 0x6c21b6f7914a63accbd0 16) 4 d4Data
def d4States := dagTrace d4Mask d4Stock 4 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNodeFast d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 0 d4States d4Moves d4Links d4Sample d4Tags
def d4RootAt (token : Nat) : Bool :=
  let s := rootState d4Stock 4 token
  !dagAllowedRoot d4Witnesses s.2.1 || dagLocal d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) s ||
  dagRef 0 d4States d4Moves d4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4RootAll : treeBlock 0 32 d4RootAt = true := by decide +kernel
theorem d4Blk_0 : treeBlock 0 0 d4Check = true := rfl
theorem d4Roots : dagCheckRoots d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) d4Witnesses (dagRef 0 d4States d4Moves d4Links 0) d4Stock 4 = true := d4RootAll
theorem d4Known : Known d4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4Lower : Lower d4Mask d4Stock d4Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d4Autos _ _ _ d4Known _ d4Roots d4Blk_0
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
def d4Fact : Bound := (d4Mask, d4Stock, 5, d4Goal)

def d5Mask : Word := 0x55005500550055005500550055005500
def d5Goal : Word := 0x55005400540054005000000000000000
def d5Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [37960, 292920, 555052, 817180, 1086474]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[60, 62, 120, 76, 90, 92, 106, 108, 74, 94, 110, 78, 88, 104, 44, 46, 56, 58, 72, 28, 30, 10, 12, 42], rfl⟩
def d5Sample : DagSample := (0x1c1e0345a2c1701c4e2c1e0d07824130d06a061303c3e170f8743e2c168144a0e0f0583c1c0f0904a, 18)
def d5Links : DagLinks := dagLookupLinks 0x119 0x389001f 3 1 11 2 1 3
def d5Data : Forest := fun i => decodeNode 1 12 0xc4903e i
def d5Tags := dagTraceTagged d5Mask 18 (dagTagBases d5Stock 0x3fe318d73bb1ee32f3945f1 0xbc218531ba16a10e3141d0 18) 5 d5Data
def d5States := dagTrace d5Mask d5Stock 5 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNodeFast d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 2 d5States d5Moves d5Links d5Sample d5Tags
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
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d5Autos _ _ _ d5Known _ d5Roots d5Blk_0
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
def d5Fact : Bound := (d5Mask, d5Stock, 6, d5Goal)

def d6Mask : Word := 0x5555000055550000555500005555
def d6Goal : Word := 0x5444000054000000000000000000
def d6Stock : List Word := [0x4444000044440000444400004444, 0x5050000050500000505000005050, 0x5500000055000000550000005500, 0x5555000000000000555500000000, 0x5555000055550000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [37960, 301128, 562242, 836674, 1086474]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[74, 76, 98, 102, 108, 106, 78, 110, 74, 76, 98, 102, 66, 70, 72, 100, 104, 42, 44, 46, 10, 68, 12, 14], rfl⟩
def d6Sample : DagSample := (0x11188c86c341a81c4e23138c866061308c6622130d06c30188144a21188844a24130904a, 16)
def d6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d6Data : Forest := fun i => decodeNode 1 2 0x0 i
def d6Tags := dagTraceTagged d6Mask 16 (dagTagBases d6Stock 0xffffe5687ad75fc2bd3d 0x6defe46032535f80991c 16) 4 d6Data
def d6States := dagTrace d6Mask d6Stock 4 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNodeFast d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 0 d6States d6Moves d6Links d6Sample d6Tags
def d6RootAt (token : Nat) : Bool :=
  let s := rootState d6Stock 4 token
  !dagAllowedRoot d6Witnesses s.2.1 || dagLocal d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) s ||
  dagRef 0 d6States d6Moves d6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6RootAll : treeBlock 0 32 d6RootAt = true := by decide +kernel
theorem d6Blk_0 : treeBlock 0 0 d6Check = true := rfl
theorem d6Roots : dagCheckRoots d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) d6Witnesses (dagRef 0 d6States d6Moves d6Links 0) d6Stock 4 = true := d6RootAll
theorem d6Known : Known d6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6Lower : Lower d6Mask d6Stock d6Goal 5 := by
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
def d6Fact : Bound := (d6Mask, d6Stock, 5, d6Goal)

def d7Mask : Word := 0x55550000555500005555000055550000
def d7Goal : Word := 0x55550000540000005050000000000000
def d7Stock : List Word := [0x44440000444400004444000044440000, 0x50500000505000005050000050500000, 0x55000000550000005500000055000000, 0x55550000000000005555000000000000, 0x55550000555500000000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [46168, 288816, 570450, 813076, 1094682]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[90, 92, 60, 62, 52, 54, 94, 112, 114, 120, 118, 116, 88, 30, 48, 50, 56, 58, 82, 84, 86, 28, 20, 22], rfl⟩
def d7Sample : DagSample := (0xb05c181c03c3e1d0f83c5e0e0f0ac5e1c0f0385c0b0d8a85c190d8345a0a0d0a45a180d0b05a, 17)
def d7Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d7Data : Forest := fun i => decodeNode 1 6 0x3e i
def d7Tags := dagTraceTagged d7Mask 17 (dagTagBases d7Stock 0x1955575555fd56ffd474b5 0x1044551115ec44bb9074b4 17) 5 d7Data
def d7States := dagTrace d7Mask d7Stock 5 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNodeFast d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 1 d7States d7Moves d7Links d7Sample d7Tags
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

def d8Mask : Word := 0x55555555000000005555555500000000
def d8Goal : Word := 0x55555444000000005050000000000000
def d8Stock : List Word := [0x44444444000000004444444400000000, 0x50505050000000005050505000000000, 0x55005500000000005500550000000000, 0x55550000000000005555000000000000, 0x55555555000000000000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [50272, 288816, 579684, 813092, 1098786]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[108, 54, 60, 62, 98, 102, 106, 52, 112, 120, 114, 116, 100, 104, 46, 48, 50, 56, 58, 96, 38, 44, 36, 34], rfl⟩
def d8Sample : DagSample := (0x6462321c0d06c161b05c3e1d0f8546a160f0703c341a84c66130d86436321984462120d0c86c180d0c062, 19)
def d8Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d8Data : Forest := fun i => decodeNode 1 6 0x3e i
def d8Tags := dagTraceTagged d8Mask 19 (dagTagBases d8Stock 0x793354d9947f810f6f7473f1 0x30225848847f80164d6471d0 19) 5 d8Data
def d8States := dagTrace d8Mask d8Stock 5 d8Data
def d8MoveCert : List (DagMoveRecord 128) := []
def d8Moves := dagMoves d8MoveCert
theorem d8Autos : DagMovesOK d8Mask d8Goal 128 d8Moves := dagMovesOfCheck (by decide +kernel)
def d8Check := dagCheckNodeFast d8Mask d8Goal d8Chart (dagKnownCloses d8Goal d8Cuts) 1 d8States d8Moves d8Links d8Sample d8Tags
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

def d9Mask : Word := 0x55555555555555550000000000000000
def d9Goal : Word := 0x55555444540054000000000000000000
def d9Stock : List Word := [0x44444444444444440000000000000000, 0x50505050505050500000000000000000, 0x55005500550055000000000000000000, 0x55550000555500000000000000000000, 0x55555555000000000000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [37960, 301128, 562242, 843872, 1098818]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[74, 76, 90, 92, 98, 102, 108, 112, 116, 120, 94, 114, 88, 100, 104, 82, 84, 86, 66, 96, 70, 72, 80, 68], rfl⟩
def d9Sample : DagSample := (0x291c8a45a32198a070341e08c4e341b0c06223198c87422130b05c2c1688462301c0844a24130904a, 18)
def d9Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d9Data : Forest := fun i => decodeNode 1 2 0x0 i
def d9Tags := dagTraceTagged d9Mask 18 (dagTagBases d9Stock 0x2ef18d85a138e726f0b9635 0xad08d0180286324e031214 18) 4 d9Data
def d9States := dagTrace d9Mask d9Stock 4 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNodeFast d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 0 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 4 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 0 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
theorem d9Blk_0 : treeBlock 0 0 d9Check = true := rfl
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 0 d9States d9Moves d9Links 0) d9Stock 4 = true := d9RootAll
theorem d9Known : Known d9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Lower : Lower d9Mask d9Stock d9Goal 5 := by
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
def d9Fact : Bound := (d9Mask, d9Stock, 5, d9Goal)

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555444540054005050000000000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [37960, 288816, 562242, 813092, 1075220, 1348618]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact, d6Fact, d7Fact, d8Fact, d9Fact]
def c0Chart : Option RowChart := some ⟨[52, 54, 60, 62, 74, 76, 90, 92, 98, 102, 108, 112, 88, 100, 104, 44, 46, 48, 50, 56, 58, 66, 70, 72], rfl⟩
def c0Sample : DagSample := (0xd06c2c170b078341e0586c341a81c4a13198385c181c0a07011188546221188904c301c0b04c0d1683c3e170f8a45a1d0f8c86607138383c160f08c4e1c0f0c062061302c36130d8884c190d8b05a051282834120d0844a180d0904a, 41)
def c0Links : DagLinks := dagLookupLinks 0xec0ec0ec0ec0ec0ec0ec0ec0ec0ea1ea0ea0ea0ea0ea0ea0e81e80e61e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e60e41e40e40e40e40e40e21e01e00e00e00e00e00e00e00e00da3ca8c62b87b80b61a2a9479408298208207476e36e06e06a2681680588561487423328038001 0x4f63c4f93c4fc3c4e0284d3264d624409482a3484c01049f4447c3e42c383a92c31620203144b0294a0114693c3f64849f4441c383e93e3992c306202933e1f3144802847f4446c3e4592c3d63e4462a386202f3142803e4302a1e00842f4441c383c93e3792c2e6202733e1d31440f443fc3d3ec383d9323c92c3b6202d3142603e1c0083af4439c38389323792c2c6202533e1b31436c4835948346482101d330103201031f4430c382f9322e92c2d63e2c6202433e1a3142b6482af4429c38289322792c2663e25620243142364a226242133220f441fc381e9321d92c1c63e1b6201a3141903e18f4517f4416c3f15c381493f13933129321192c1063f0f63e0e6330d6270c6200b3430a33f09333083270731b0631505314040430303e02013010080003f 12 5 12 7 1 7
def c0Data : Forest := fun i => decodeNode 6 18 0xc3cf80a29624880419029600458f44580a14f444f0f9392c4d8a9302a4fd112c384bd110c3d430e10932424b1062043d10dc38364c8d92c37120c94831920c010240408f441b0e069321a4b0663e19880664817d104c38124c8492c118f8462010c50464a0d89033320fd102c380a4c8292c098f8262008c50203e0bd141f44070fc1c38064fc1933064c8192c058fc163e058cc162705880134304cfc133304c9c131b04c5413140410c103e0404c1008040fc0 i
def c0Tags := dagTraceTagged c0Mask 41 (dagTagBases c0Stock 0x3ffff2cb2cb7afa6db69a70e17cd36d7f417efa597260adfdf340e38fe56e5 0x3d09e28a28b3ab22cb28a60e0ec92697f457aea1842e00cf9e300638fa46a4 41) 8 c0Data
def c0States := dagTrace c0Mask c0Stock 8 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNodeFast c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 80 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 8 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 80 c0States c0Moves c0Links 0 token s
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
theorem c0Blk_64 : treeBlock 64 16 c0Check = true := by decide +kernel
theorem c0Mrg_0_0 : treeBlock 0 64 c0Check = true := @treeBlock_merge 0 32 32 c0Check c0Blk_0 c0Blk_32
theorem c0Mrg_1_0 : treeBlock 0 80 c0Check = true := @treeBlock_merge 0 64 16 c0Check c0Mrg_0_0 c0Blk_64
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 80 c0States c0Moves c0Links 0) c0Stock 8 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d9Lower) d8Lower) d7Lower) d6Lower) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 9 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Mrg_1_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact sampleOfCheck (by decide +kernel)
  · exact tagBasesOfCheck (by decide +kernel)
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 9, c0Goal)

def d10Mask : Word := 0x22222222222222222222222222222222
def d10Goal : Word := 0x22222000200020002020000020000000
def d10Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [14873, 277013, 539149, 813589, 1088013]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[29, 53, 77, 109, 113, 121, 93, 117, 61, 125, 29, 53, 13, 21, 45, 49, 57, 85, 89, 101, 105, 81, 37, 25], rfl⟩
def d10Sample : DagSample := (0x1c9e4b279309c4ca6d2493462712a9d45a3d2a974723d169b4a271128d48a4d188d41a4d0a8d41a1d0a874321d, 20)
def d10Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d10Data : Forest := fun i => decodeNode 1 6 0x3e i
def d10Tags := dagTraceTagged d10Mask 20 (dagTagBases d10Stock 0xfeb50f77a8e7dafd9e571beff 0x7a940b56a0c6d2bc961513ade 20) 5 d10Data
def d10States := dagTrace d10Mask d10Stock 5 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNodeFast d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 1 d10States d10Moves d10Links d10Sample d10Tags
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
def d10Fact : Bound := (d10Mask, d10Stock, 6, d10Goal)

def d11Mask : Word := 0x88888888888888888888888888888888
def d11Goal : Word := 0x88888888880088008880000088000000
def d11Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [28211, 275987, 538123, 814615, 1086987]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[55, 31, 27, 59, 75, 79, 99, 103, 115, 63, 91, 107, 51, 15, 23, 39, 43, 47, 11, 67, 71, 83, 87, 19], rfl⟩
def d11Sample : DagSample := (0x4e67299cc563b2192c46632399c4e37198ec1e4f2198c1e1f0b87c164b0b8dc161b0986c6637, 17)
def d11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d11Data : Forest := fun i => decodeNode 1 2 0x0 i
def d11Tags := dagTraceTagged d11Mask 17 (dagTagBases d11Stock 0x1b990ef44b19bcc6ed0d69 0xa880ab00a08ac82a90d68 17) 4 d11Data
def d11States := dagTrace d11Mask d11Stock 4 d11Data
def d11MoveCert : List (DagMoveRecord 128) := []
def d11Moves := dagMoves d11MoveCert
theorem d11Autos : DagMovesOK d11Mask d11Goal 128 d11Moves := dagMovesOfCheck (by decide +kernel)
def d11Check := dagCheckNodeFast d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) 0 d11States d11Moves d11Links d11Sample d11Tags
def d11RootAt (token : Nat) : Bool :=
  let s := rootState d11Stock 4 token
  !dagAllowedRoot d11Witnesses s.2.1 || dagLocal d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) s ||
  dagRef 0 d11States d11Moves d11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11RootAll : treeBlock 0 32 d11RootAt = true := by decide +kernel
theorem d11Blk_0 : treeBlock 0 0 d11Check = true := rfl
theorem d11Roots : dagCheckRoots d11Mask d11Goal d11Chart (dagKnownCloses d11Goal d11Cuts) d11Witnesses (dagRef 0 d11States d11Moves d11Links 0) d11Stock 4 = true := d11RootAll
theorem d11Known : Known d11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11Lower : Lower d11Mask d11Stock d11Goal 5 := by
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
def d11Fact : Bound := (d11Mask, d11Stock, 5, d11Goal)

def d12Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def d12Goal : Word := 0xa0a0808080008000800000008000000
def d12Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [13849, 275987, 538123, 837187, 1086987]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[27, 59, 75, 99, 113, 121, 91, 115, 107, 123, 27, 59, 11, 43, 51, 57, 67, 83, 89, 97, 105, 73, 81, 49], rfl⟩
def d12Sample : DagSample := (0xc263189c4b279349e4a65b2c96c566b299ccc2712192c924b1198ca271158ec663b1c8ec164b2198c161b0986c321b, 21)
def d12Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d12Data : Forest := fun i => decodeNode 1 6 0x3e i
def d12Tags := dagTraceTagged d12Mask 21 (dagTagBases d12Stock 0x1fff18f39f43ec79cf99ef1eeff 0x17bd08d297036858cd896a16ade 21) 5 d12Data
def d12States := dagTrace d12Mask d12Stock 5 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNodeFast d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 1 d12States d12Moves d12Links d12Sample d12Tags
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
def d12Fact : Bound := (d12Mask, d12Stock, 6, d12Goal)

def d13Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d13Goal : Word := 0xa0a0a080a000a000a0a00000a0000000
def d13Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [52837, 277013, 539149, 813589, 1088013]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[103, 31, 53, 55, 77, 79, 29, 109, 117, 95, 61, 63, 101, 15, 21, 23, 39, 45, 47, 71, 85, 87, 13, 37], rfl⟩
def d13Sample : DagSample := (0x5a6d2a9d44e372393c4e672399c4a35229341e4f0b8dc1e1f0b87c1a4d0a8d41a1d0a874ca67, 17)
def d13Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d13Data : Forest := fun i => decodeNode 1 2 0x0 i
def d13Tags := dagTraceTagged d13Mask 17 (dagTagBases d13Stock 0x1bb11ee44b13ba46ec79e1 0xaa01aa00a02aa02a879e0 17) 4 d13Data
def d13States := dagTrace d13Mask d13Stock 4 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNodeFast d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 0 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 4 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 0 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
theorem d13Blk_0 : treeBlock 0 0 d13Check = true := rfl
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 0 d13States d13Moves d13Links 0) d13Stock 4 = true := d13RootAll
theorem d13Known : Known d13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Lower : Lower d13Mask d13Stock d13Goal 5 := by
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
def d13Fact : Bound := (d13Mask, d13Stock, 5, d13Goal)

def d14Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
def d14Goal : Word := 0xaa00880000000000a0000000000000
def d14Stock : List Word := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [50785, 289329, 551461, 813589, 1099299]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[53, 55, 99, 103, 113, 115, 117, 119, 53, 55, 99, 103, 39, 49, 51, 97, 101, 23, 35, 67, 71, 81, 83, 85], rfl⟩
def d14Sample : DagSample := (0x199cc8e67329d462712198cc2711399c2e37138dc66373299c46630a8d44a35188d4c263, 16)
def d14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d14Data : Forest := fun i => decodeNode 1 2 0x0 i
def d14Tags := dagTraceTagged d14Mask 16 (dagTagBases d14Stock 0xfe31ffffb5ce63eecbf1 0x6c21b6f7914a63accbd0 16) 4 d14Data
def d14States := dagTrace d14Mask d14Stock 4 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNodeFast d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 0 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 4 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 0 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
theorem d14Blk_0 : treeBlock 0 0 d14Check = true := rfl
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 0 d14States d14Moves d14Links 0) d14Stock 4 = true := d14RootAll
theorem d14Known : Known d14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Lower : Lower d14Mask d14Stock d14Goal 5 := by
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
def d14Fact : Bound := (d14Mask, d14Stock, 5, d14Goal)

def d15Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def d15Goal : Word := 0xaa00a800a800a800a8000000a8000000
def d15Stock : List Word := [0x88008800880088008800880088008800, 0xa000a000a000a000a000a000a000a000, 0xaa000000aa000000aa000000aa000000, 0xaa00aa0000000000aa00aa0000000000, 0xaa00aa00aa00aa000000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [13849, 277017, 538123, 848473, 1086987]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[121, 29, 59, 61, 75, 77, 107, 109, 27, 91, 93, 31, 57, 89, 105, 25, 43, 45, 47, 11, 73, 13, 15, 41], rfl⟩
def d15Sample : DagSample := (0xd2791c9e4566b158ecb25d2c96c1e4f0787c924d2492c1a4d06874723d1c8ec164b2c9e4161b0c874321b, 19)
def d15Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def d15Data : Forest := fun i => decodeNode 1 6 0x87e i
def d15Tags := dagTraceTagged d15Mask 19 (dagTagBases d15Stock 0x77718f00d1ba3bc2ee11ba35 0x46608f00c0981ac0cc019814 19) 5 d15Data
def d15States := dagTrace d15Mask d15Stock 5 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNodeFast d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 2 d15States d15Moves d15Links d15Sample d15Tags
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
def d15Fact : Bound := (d15Mask, d15Stock, 6, d15Goal)

def d16Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
def d16Goal : Word := 0xa8880000a8000000000000000000
def d16Stock : List Word := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [38473, 301641, 562755, 837187, 1086987]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[75, 77, 99, 103, 109, 107, 79, 111, 75, 77, 99, 103, 67, 71, 73, 101, 105, 43, 45, 47, 11, 69, 13, 15], rfl⟩
def d16Sample : DagSample := (0x1198cca6d349ac1e4f2393cca67069348e6722934d26d3098c164b2198c864b24934924b, 16)
def d16Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d16Data : Forest := fun i => decodeNode 1 2 0x0 i
def d16Tags := dagTraceTagged d16Mask 16 (dagTagBases d16Stock 0xffffe5687ad75fc2bd3d 0x6defe46032535f80991c 16) 4 d16Data
def d16States := dagTrace d16Mask d16Stock 4 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNodeFast d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 0 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 4 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 0 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
theorem d16Blk_0 : treeBlock 0 0 d16Check = true := rfl
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 0 d16States d16Moves d16Links 0) d16Stock 4 = true := d16RootAll
theorem d16Known : Known d16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Lower : Lower d16Mask d16Stock d16Goal 5 := by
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
def d16Fact : Bound := (d16Mask, d16Stock, 5, d16Goal)

def d17Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def d17Goal : Word := 0xaaaa0000a8000000a8a00000a8000000
def d17Stock : List Word := [0x88880000888800008888000088880000, 0xa0a00000a0a00000a0a00000a0a00000, 0xaa000000aa000000aa000000aa000000, 0xaaaa000000000000aaaa000000000000, 0xaaaa0000aaaa00000000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [13849, 277017, 538131, 813589, 1106481]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[27, 29, 53, 55, 59, 91, 93, 113, 115, 121, 31, 61, 51, 57, 89, 49, 21, 23, 83, 85, 87, 25, 19, 81], rfl⟩
def d17Sample : DagSample := (0x299cc663b1c8f47279289c42e1f198dcb25b199cc2e370a87462351c8ec62710a8d4261b0c874321b, 18)
def d17Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d17Data : Forest := fun i => decodeNode 1 2 0x0 i
def d17Tags := dagTraceTagged d17Mask 18 (dagTagBases d17Stock 0x26610fade1d4a72672b1f25 0x22400729c0c423046231b04 18) 4 d17Data
def d17States := dagTrace d17Mask d17Stock 4 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNodeFast d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 0 d17States d17Moves d17Links d17Sample d17Tags
def d17RootAt (token : Nat) : Bool :=
  let s := rootState d17Stock 4 token
  !dagAllowedRoot d17Witnesses s.2.1 || dagLocal d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) s ||
  dagRef 0 d17States d17Moves d17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17RootAll : treeBlock 0 32 d17RootAt = true := by decide +kernel
theorem d17Blk_0 : treeBlock 0 0 d17Check = true := rfl
theorem d17Roots : dagCheckRoots d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) d17Witnesses (dagRef 0 d17States d17Moves d17Links 0) d17Stock 4 = true := d17RootAll
theorem d17Known : Known d17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17Lower : Lower d17Mask d17Stock d17Goal 5 := by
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
def d17Fact : Bound := (d17Mask, d17Stock, 5, d17Goal)

def d18Mask : Word := 0xaaaaaaaa00000000aaaaaaaa00000000
def d18Goal : Word := 0xaaaaa88800000000a8a0000000000000
def d18Stock : List Word := [0x88888888000000008888888800000000, 0xa0a0a0a000000000a0a0a0a000000000, 0xaa00aa0000000000aa00aa0000000000, 0xaaaa000000000000aaaa000000000000, 0xaaaaaaaa000000000000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [30265, 289329, 554547, 813605, 1099299]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[59, 109, 53, 61, 99, 103, 107, 55, 113, 121, 63, 115, 51, 57, 101, 105, 49, 39, 43, 97, 45, 47, 35, 37], rfl⟩
def d18Sample : DagSample := (0x1598cd279168d472791398cca75178ec7235179b44e35199ccd263198d4c271189c4ca35169b45a3d349b4d26b159ac563b1c8f4ca671399c4e37329b466373098c4663128d4663b188d4723b, 34)
def d18Links : DagLinks := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58838238207857617607417407406a56a06a06816236206016005655414e34e04e04e04c14a14814803e503e001 0x6f870d24b16b10233143e010f58f1e19e3b03c74c50e4ca1c01437c3867258b1881118a1f0086c078d4cc1a61c3392c56c4084c50f8043263062680c0ca178082e0105b870b24b15b10203143e010a98f1481a280284e038980712b1224028478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 7
def d18Data : Forest := fun i => decodeNode 5 17 0x18f3a679d03ceb1470ca38051cc38d01e64cc2f871492ca31844d020651001080083b0e19258c620631e2c0d14050a01c500e19890a0504c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def d18Tags := dagTraceTagged d18Mask 34 (dagTagBases d18Stock 0x372dae6b0776f4653d4a03f88525c9e3f2a28c07775 0x11054c4a0112a0211fce43f8012ec1c1e222ba03354 34) 7 d18Data
def d18States := dagTrace d18Mask d18Stock 7 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNodeFast d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 62 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 7 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 62 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 32 d18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_32 : treeBlock 32 30 d18Check = true := by decide +kernel
theorem d18Mrg_0_0 : treeBlock 0 62 d18Check = true := @treeBlock_merge 0 32 30 d18Check d18Blk_0 d18Blk_32
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 62 d18States d18Moves d18Links 0) d18Stock 7 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d18Autos _ _ _ d18Known _ d18Roots d18Mrg_0_0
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
def d18Fact : Bound := (d18Mask, d18Stock, 8, d18Goal)

def d19Mask : Word := 0xaaaaaaaaaaaaaaaa
def d19Goal : Word := 0xa8a00000a8000000
def d19Stock : List Word := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def d19Witnesses := unpackWitnesses d19Stock [13849, 277017, 538131, 800267, 1075733]
def d19Cuts : List Bound := []
def d19Chart : Option RowChart := some ⟨[27, 29, 53, 55, 59, 31, 61, 63, 27, 29, 53, 55, 21, 23, 25, 51, 57, 13, 15, 37, 39, 43, 45, 47], rfl⟩
def d19Sample : DagSample := (0x128d4663b1c8f41e1f0b87c66370b8dc1a1d0a87462351c8ec2a350586c261b0c874321b, 16)
def d19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d19Data : Forest := fun i => decodeNode 1 2 0x0 i
def d19Tags := dagTraceTagged d19Mask 16 (dagTagBases d19Stock 0xe670ffff79afbfd25e2d 0xe4606ef7312b9b905e0c 16) 4 d19Data
def d19States := dagTrace d19Mask d19Stock 4 d19Data
def d19MoveCert : List (DagMoveRecord 128) := []
def d19Moves := dagMoves d19MoveCert
theorem d19Autos : DagMovesOK d19Mask d19Goal 128 d19Moves := dagMovesOfCheck (by decide +kernel)
def d19Check := dagCheckNodeFast d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) 0 d19States d19Moves d19Links d19Sample d19Tags
def d19RootAt (token : Nat) : Bool :=
  let s := rootState d19Stock 4 token
  !dagAllowedRoot d19Witnesses s.2.1 || dagLocal d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) s ||
  dagRef 0 d19States d19Moves d19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19RootAll : treeBlock 0 32 d19RootAt = true := by decide +kernel
theorem d19Blk_0 : treeBlock 0 0 d19Check = true := rfl
theorem d19Roots : dagCheckRoots d19Mask d19Goal d19Chart (dagKnownCloses d19Goal d19Cuts) d19Witnesses (dagRef 0 d19States d19Moves d19Links 0) d19Stock 4 = true := d19RootAll
theorem d19Known : Known d19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19Lower : Lower d19Mask d19Stock d19Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d19Autos _ _ _ d19Known _ d19Roots d19Blk_0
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
def d19Fact : Bound := (d19Mask, d19Stock, 5, d19Goal)

def d20Mask : Word := 0xaaaaaaaaaaaaaaaa0000000000000000
def d20Goal : Word := 0xaaaaa888a800a8000000000000000000
def d20Stock : List Word := [0x88888888888888880000000000000000, 0xa0a0a0a0a0a0a0a00000000000000000, 0xaa00aa00aa00aa000000000000000000, 0xaaaa0000aaaa00000000000000000000, 0xaaaaaaaa000000000000000000000000]
def d20Witnesses := unpackWitnesses d20Stock [38473, 301641, 562755, 844385, 1099331]
def d20Cuts : List Bound := []
def d20Chart : Option RowChart := some ⟨[75, 77, 91, 93, 99, 103, 109, 113, 117, 121, 95, 115, 89, 101, 105, 83, 85, 87, 67, 97, 71, 73, 81, 69], rfl⟩
def d20Sample : DagSample := (0x299cca65b3299ca271349e48e4f349b4c2632399cca7522934b25d2c96c8663309c4864b24934924b, 18)
def d20Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d20Data : Forest := fun i => decodeNode 1 2 0x0 i
def d20Tags := dagTraceTagged d20Mask 18 (dagTagBases d20Stock 0x2ef18d85a138e726f0b9635 0xad08d0180286324e031214 18) 4 d20Data
def d20States := dagTrace d20Mask d20Stock 4 d20Data
def d20MoveCert : List (DagMoveRecord 128) := []
def d20Moves := dagMoves d20MoveCert
theorem d20Autos : DagMovesOK d20Mask d20Goal 128 d20Moves := dagMovesOfCheck (by decide +kernel)
def d20Check := dagCheckNodeFast d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) 0 d20States d20Moves d20Links d20Sample d20Tags
def d20RootAt (token : Nat) : Bool :=
  let s := rootState d20Stock 4 token
  !dagAllowedRoot d20Witnesses s.2.1 || dagLocal d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) s ||
  dagRef 0 d20States d20Moves d20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20RootAll : treeBlock 0 32 d20RootAt = true := by decide +kernel
theorem d20Blk_0 : treeBlock 0 0 d20Check = true := rfl
theorem d20Roots : dagCheckRoots d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) d20Witnesses (dagRef 0 d20States d20Moves d20Links 0) d20Stock 4 = true := d20RootAll
theorem d20Known : Known d20Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Lower : Lower d20Mask d20Stock d20Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d20Autos _ _ _ d20Known _ d20Roots d20Blk_0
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
def d20Fact : Bound := (d20Mask, d20Stock, 5, d20Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaa888a800a800a8a00000a8000000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [13849, 277017, 538131, 800267, 1075733, 1349131]
def c1Cuts : List Bound := [d10Fact, d11Fact, d12Fact, d13Fact, d14Fact, d15Fact, d16Fact, d17Fact, d18Fact, d19Fact, d20Fact]
def c1Chart : Option RowChart := some ⟨[27, 29, 53, 55, 59, 75, 77, 99, 103, 109, 113, 121, 51, 57, 89, 101, 105, 25, 39, 43, 45, 47, 49, 11], rfl⟩
def c1Sample : DagSample := (0x1198c8e67128d4663b1c8f4b25b0793c86630787c2e1f198dc924b069342e37068742a1d188d4723b0592c2a350586c261b0c874321b, 24)
def c1Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c1Data : Forest := fun i => decodeNode 1 2 0x0 i
def c1Tags := dagTraceTagged c1Mask 24 (dagTagBases c1Stock 0xc71820f924d03ce7df1edb6f6aef92d7f46d 0x451000b820c01c65d70e9a6b62cf10d3e42c 24) 8 c1Data
def c1States := dagTrace c1Mask c1Stock 8 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNodeFast c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 0 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 8 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 0 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
theorem c1Blk_0 : treeBlock 0 0 c1Check = true := rfl
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 0 c1States c1Moves c1Links 0) c1Stock 8 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d20Lower) d19Lower) d18Lower) d17Lower) d16Lower) d15Lower) d14Lower) d13Lower) d12Lower) d11Lower) d10Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 9, c1Goal)

def d21Mask : Word := 0x30303030303030303030303030303030
def d21Goal : Word := 0x30303000300030003030000020000000
def d21Stock : List Word := [0x20202020202020202020202020202020, 0x30003000300030003000300030003000, 0x30300000303000003030000030300000, 0x30303030000000003030303000000000, 0x30303030303030300000000000000000]
def d21Witnesses := unpackWitnesses d21Stock [14876, 277013, 539149, 813076, 1087500]
def d21Cuts : List Bound := []
def d21Chart : Option RowChart := some ⟨[29, 52, 53, 60, 76, 77, 92, 108, 109, 116, 117, 61, 28, 21, 13, 44, 45, 84, 85, 100, 101, 68, 69, 36], rfl⟩
def d21Sample : DagSample := (0x586c2a1d0583c2a170385c0e0f04a35229341a4d0a8d4483422130184c0a0d01a1d0a874381d, 17)
def d21Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d21Data : Forest := fun i => decodeNode 1 2 0x0 i
def d21Tags := dagTraceTagged d21Mask 17 (dagTagBases d21Stock 0x1b330e6643f33ef66e0787 0xa220a2202e22eb22a0786 17) 4 d21Data
def d21States := dagTrace d21Mask d21Stock 4 d21Data
def d21MoveCert : List (DagMoveRecord 128) := []
def d21Moves := dagMoves d21MoveCert
theorem d21Autos : DagMovesOK d21Mask d21Goal 128 d21Moves := dagMovesOfCheck (by decide +kernel)
def d21Check := dagCheckNodeFast d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) 0 d21States d21Moves d21Links d21Sample d21Tags
def d21RootAt (token : Nat) : Bool :=
  let s := rootState d21Stock 4 token
  !dagAllowedRoot d21Witnesses s.2.1 || dagLocal d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) s ||
  dagRef 0 d21States d21Moves d21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21RootAll : treeBlock 0 32 d21RootAt = true := by decide +kernel
theorem d21Blk_0 : treeBlock 0 0 d21Check = true := rfl
theorem d21Roots : dagCheckRoots d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) d21Witnesses (dagRef 0 d21States d21Moves d21Links 0) d21Stock 4 = true := d21RootAll
theorem d21Known : Known d21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Lower : Lower d21Mask d21Stock d21Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d21Autos _ _ _ d21Known _ d21Roots d21Blk_0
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
def d21Fact : Bound := (d21Mask, d21Stock, 5, d21Goal)

def d22Mask : Word := 0x33003300330033003300330033003300
def d22Goal : Word := 0x33003000300030003000000020000000
def d22Stock : List Word := [0x22002200220022002200220022002200, 0x30003000300030003000300030003000, 0x33000000330000003300000033000000, 0x33003300000000003300330000000000, 0x33003300330033000000000000000000]
def d22Witnesses := unpackWitnesses d22Stock [14876, 277017, 539149, 817180, 1087500]
def d22Cuts : List Bound := []
def d22Chart : Option RowChart := some ⟨[29, 60, 120, 121, 77, 92, 108, 109, 61, 76, 93, 124, 28, 13, 44, 45, 56, 57, 88, 89, 104, 105, 25, 12], rfl⟩
def d22Sample : DagSample := (0x1c9e07078161b0d07824130385c2c9e45a3d1c8f41a4d2c1e0583c1c0f0184c0e0f01a1d0c874381d, 18)
def d22Links : DagLinks := dagLookupLinks 0x8040200f1783c1c2e070381a2c158ac03401 0x718c30091a648c62458142b0e1325886253b1018c50a06c402a180d080382010001f 9 4 12 4 1 6
def d22Data : Forest := fun i => decodeNode 4 16 0x318c324562440283c38192c1625162013141036102a101a100e1008101f0 i
def d22Tags := dagTraceTagged d22Mask 18 (dagTagBases d22Stock 0x3f990f3ba35eef2ddfc0f07 0x6880f19831aab255760f06 18) 6 d22Data
def d22States := dagTrace d22Mask d22Stock 6 d22Data
def d22MoveCert : List (DagMoveRecord 128) := []
def d22Moves := dagMoves d22MoveCert
theorem d22Autos : DagMovesOK d22Mask d22Goal 128 d22Moves := dagMovesOfCheck (by decide +kernel)
def d22Check := dagCheckNodeFast d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) 15 d22States d22Moves d22Links d22Sample d22Tags
def d22RootAt (token : Nat) : Bool :=
  let s := rootState d22Stock 6 token
  !dagAllowedRoot d22Witnesses s.2.1 || dagLocal d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) s ||
  dagRef 15 d22States d22Moves d22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22RootAll : treeBlock 0 32 d22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Blk_0 : treeBlock 0 15 d22Check = true := by decide +kernel
theorem d22Roots : dagCheckRoots d22Mask d22Goal d22Chart (dagKnownCloses d22Goal d22Cuts) d22Witnesses (dagRef 15 d22States d22Moves d22Links 0) d22Stock 6 = true := d22RootAll
theorem d22Known : Known d22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22Lower : Lower d22Mask d22Stock d22Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d22Autos _ _ _ d22Known _ d22Roots d22Blk_0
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
def d22Fact : Bound := (d22Mask, d22Stock, 7, d22Goal)

def d23Mask : Word := 0x33330000333300003333000033330000
def d23Goal : Word := 0x33330000300000003030000020000000
def d23Stock : List Word := [0x22220000222200002222000022220000, 0x30300000303000003030000030300000, 0x33000000330000003300000033000000, 0x33330000000000003333000000000000, 0x33330000333300000000000000000000]
def d23Witnesses := unpackWitnesses d23Stock [14876, 277017, 539157, 813076, 1095708]
def d23Cuts : List Bound := []
def d23Chart : Option RowChart := some ⟨[29, 92, 53, 60, 52, 93, 112, 113, 120, 121, 117, 61, 28, 21, 48, 49, 56, 57, 84, 85, 88, 89, 25, 20], rfl⟩
def d23Sample : DagSample := (0xb21d1c1e0a0701c0f062710e0f0aa5d188d460700a8d4a85c180d0385c0a0d02a1d0c874381d, 17)
def d23Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d23Data : Forest := fun i => decodeNode 1 6 0x3e i
def d23Tags := dagTraceTagged d23Mask 17 (dagTagBases d23Stock 0xd5507dd46b15e5dff1687 0x1444059906a04c19bb1686 17) 5 d23Data
def d23States := dagTrace d23Mask d23Stock 5 d23Data
def d23MoveCert : List (DagMoveRecord 128) := []
def d23Moves := dagMoves d23MoveCert
theorem d23Autos : DagMovesOK d23Mask d23Goal 128 d23Moves := dagMovesOfCheck (by decide +kernel)
def d23Check := dagCheckNodeFast d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) 1 d23States d23Moves d23Links d23Sample d23Tags
def d23RootAt (token : Nat) : Bool :=
  let s := rootState d23Stock 5 token
  !dagAllowedRoot d23Witnesses s.2.1 || dagLocal d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) s ||
  dagRef 1 d23States d23Moves d23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23RootAll : treeBlock 0 32 d23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Blk_0 : treeBlock 0 1 d23Check = true := by decide +kernel
theorem d23Roots : dagCheckRoots d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) d23Witnesses (dagRef 1 d23States d23Moves d23Links 0) d23Stock 5 = true := d23RootAll
theorem d23Known : Known d23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Lower : Lower d23Mask d23Stock d23Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d23Autos _ _ _ d23Known _ d23Roots d23Blk_0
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
def d23Fact : Bound := (d23Mask, d23Stock, 6, d23Goal)

def d24Mask : Word := 0x33333333000000003333333300000000
def d24Goal : Word := 0x33333000000000003030000000000000
def d24Stock : List Word := [0x22222222000000002222222200000000, 0x30303030000000003030303000000000, 0x33003300000000003300330000000000, 0x33330000000000003333000000000000, 0x33333333000000000000000000000000]
def d24Witnesses := unpackWitnesses d24Stock [288816, 579684, 813092, 1103916]
def d24Cuts : List Bound := []
def d24Chart : Option RowChart := some ⟨[108, 109, 60, 61, 52, 53, 112, 113, 120, 121, 116, 117, 44, 45, 48, 49, 56, 57, 100, 101, 104, 105, 36, 37], rfl⟩
def d24Sample : DagSample := (0x321c0d06c189c45a3d1c8f46070160f0703c169b44a35329b46235161b04834321b06034, 16)
def d24Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d24Data : Forest := fun i => decodeNode 1 6 0x3c i
def d24Tags := dagTraceTagged d24Mask 16 (dagTagBases d24Stock 0xe4aabf555baa5bff38f0 0xc0222d115b8892ee38f0 16) 4 d24Data
def d24States := dagTrace d24Mask d24Stock 4 d24Data
def d24MoveCert : List (DagMoveRecord 128) := []
def d24Moves := dagMoves d24MoveCert
theorem d24Autos : DagMovesOK d24Mask d24Goal 128 d24Moves := dagMovesOfCheck (by decide +kernel)
def d24Check := dagCheckNodeFast d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) 1 d24States d24Moves d24Links d24Sample d24Tags
def d24RootAt (token : Nat) : Bool :=
  let s := rootState d24Stock 4 token
  !dagAllowedRoot d24Witnesses s.2.1 || dagLocal d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) s ||
  dagRef 1 d24States d24Moves d24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24RootAll : treeBlock 0 32 d24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Blk_0 : treeBlock 0 1 d24Check = true := by decide +kernel
theorem d24Roots : dagCheckRoots d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) d24Witnesses (dagRef 1 d24States d24Moves d24Links 0) d24Stock 4 = true := d24RootAll
theorem d24Known : Known d24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Lower : Lower d24Mask d24Stock d24Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d24Autos _ _ _ d24Known _ d24Roots d24Blk_0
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
def d24Fact : Bound := (d24Mask, d24Stock, 5, d24Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333000300030003030000020000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [14876, 277017, 539157, 801293, 1075220, 1349644]
def c2Cuts : List Bound := [d0Fact, d10Fact, d21Fact, d22Fact, d23Fact, d24Fact]
def c2Chart : Option RowChart := some ⟨[29, 52, 53, 60, 76, 77, 92, 108, 109, 112, 113, 120, 28, 21, 13, 44, 45, 48, 49, 56, 57, 84, 85, 88], rfl⟩
def c2Sample : DagSample := (0x586c281c0583c2a170703c0e170383c128d48a4d188d41a4d0a8d44834221306034061302834068742a1d0c874381d, 21)
def c2Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c2Data : Forest := fun i => decodeNode 1 2 0x0 i
def c2Tags := dagTraceTagged c2Mask 21 (dagTagBases c2Stock 0x352941d6b507f5afdf52beffffe03e0f 0x142101529405e52bd710aedef7a03e0e 21) 7 c2Data
def c2States := dagTrace c2Mask c2Stock 7 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNodeFast c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 0 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 7 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 0 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
theorem c2Blk_0 : treeBlock 0 0 c2Check = true := rfl
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 0 c2States c2Moves c2Links 0) c2Stock 7 = true := c2RootAll
theorem c2Known : Known c2Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d24Lower) d23Lower) d22Lower) d21Lower) d10Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 8 := by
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
  · simp only [c2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c2Fact : Bound := (c2Mask, c2Stock, 8, c2Goal)

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xcccccccccc00cc00c8c0000088000000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [13850, 289842, 538131, 800267, 1076246, 1348618]
def c3Cuts : List Bound := []
def c3Chart : Option RowChart := some ⟨[27, 31, 54, 55, 59, 62, 74, 75, 78, 79, 90, 94, 30, 51, 58, 26, 11, 38, 39, 43, 46, 47, 50, 15], rfl⟩
def c3Sample : DagSample := (0x3c4a0d12866620793c8462138dc844a071383c3e130d8663b1d0f8743b0592c2e370787c2e1f198dc3c1f051282c360586c261b190d8341b, 25)
def c3Links : DagLinks := dagLookupLinks 0xc183060b3628c98300781 0x549e20091267883243ca118d08a66443261821080982034003f 7 3 12 4 1 5
def c3Data : Forest := fun i => decodeNode 3 15 0x1279ccf2192394226844cc89931042204c406881f8 i
def c3Tags := dagTraceTagged c3Mask 25 (dagTagBases c3Stock 0x3ec104059f49204fbefe9dedb4574fa4285fcd 0x28000048f082e0baebe8ce9a6570ea0684f8c 25) 6 c3Data
def c3States := dagTrace c3Mask c3Stock 6 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNodeFast c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 11 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 6 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 11 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Blk_0 : treeBlock 0 11 c3Check = true := by decide +kernel
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 11 c3States c3Moves c3Links 0) c3Stock 6 = true := c3RootAll
theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower c3Mask c3Stock c3Goal 7 := by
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
def c3Fact : Bound := (c3Mask, c3Stock, 7, c3Goal)

def d25Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def d25Goal : Word := 0xc0c0c0c0c000c000800000008000000
def d25Stock : List Word := [0x8080808080808080808080808080808, 0xc000c000c000c000c000c000c000c00, 0xc0c00000c0c00000c0c00000c0c0000, 0xc0c0c0c000000000c0c0c0c00000000, 0xc0c0c0c0c0c0c0c0000000000000000]
def d25Witnesses := unpackWitnesses d25Stock [13850, 275987, 538123, 836674, 1086474]
def d25Cuts : List Bound := []
def d25Chart : Option RowChart := some ⟨[27, 59, 74, 75, 90, 98, 99, 114, 115, 107, 91, 106, 11, 26, 43, 51, 58, 66, 67, 82, 83, 10, 34, 35], rfl⟩
def d25Sample : DagSample := (0x11188a6732192c345a291c8844a0592c8663158ec663b1d0ec144a21188161b0986c341b, 16)
def d25Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d25Data : Forest := fun i => decodeNode 1 2 0x0 i
def d25Tags := dagTraceTagged d25Mask 16 (dagTagBases d25Stock 0xff18c9e858e736f763e7 0x6d0880e0586312b563c6 16) 4 d25Data
def d25States := dagTrace d25Mask d25Stock 4 d25Data
def d25MoveCert : List (DagMoveRecord 128) := []
def d25Moves := dagMoves d25MoveCert
theorem d25Autos : DagMovesOK d25Mask d25Goal 128 d25Moves := dagMovesOfCheck (by decide +kernel)
def d25Check := dagCheckNodeFast d25Mask d25Goal d25Chart (dagKnownCloses d25Goal d25Cuts) 0 d25States d25Moves d25Links d25Sample d25Tags
def d25RootAt (token : Nat) : Bool :=
  let s := rootState d25Stock 4 token
  !dagAllowedRoot d25Witnesses s.2.1 || dagLocal d25Mask d25Goal d25Chart (dagKnownCloses d25Goal d25Cuts) s ||
  dagRef 0 d25States d25Moves d25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d25RootAll : treeBlock 0 32 d25RootAt = true := by decide +kernel
theorem d25Blk_0 : treeBlock 0 0 d25Check = true := rfl
theorem d25Roots : dagCheckRoots d25Mask d25Goal d25Chart (dagKnownCloses d25Goal d25Cuts) d25Witnesses (dagRef 0 d25States d25Moves d25Links 0) d25Stock 4 = true := d25RootAll
theorem d25Known : Known d25Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d25Lower : Lower d25Mask d25Stock d25Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d25Autos _ _ _ d25Known _ d25Roots d25Blk_0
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
def d25Fact : Bound := (d25Mask, d25Stock, 5, d25Goal)

def d26Mask : Word := 0xf000f000f000f000f000f000f000f00
def d26Goal : Word := 0xf000c000c000c000800000008000000
def d26Stock : List Word := [0xa000a000a000a000a000a000a000a00, 0xc000c000c000c000c000c000c000c00, 0xf0000000f0000000f0000000f000000, 0xf000f00000000000f000f0000000000, 0xf000f000f000f000000000000000000]
def d26Witnesses := unpackWitnesses d26Stock [13850, 275993, 538123, 847960, 1086474]
def d26Cuts : List Bound := []
def d26Chart : Option RowChart := some ⟨[27, 59, 120, 121, 90, 106, 107, 74, 75, 91, 122, 123, 11, 26, 43, 57, 58, 88, 89, 104, 105, 72, 73, 25], rfl⟩
def d26Sample : DagSample := (0x151a8d2792492c345a341e0904a0592cb279158ec723b1d0ec144a2c1e0161b0c86c341b, 16)
def d26Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d26Data : Forest := fun i => decodeNode 1 6 0x3e i
def d26Tags := dagTraceTagged d26Mask 16 (dagTagBases d26Stock 0xff18c9e859efb6f763e7 0x6d08c8e0116b92b563c6 16) 5 d26Data
def d26States := dagTrace d26Mask d26Stock 5 d26Data
def d26MoveCert : List (DagMoveRecord 128) := []
def d26Moves := dagMoves d26MoveCert
theorem d26Autos : DagMovesOK d26Mask d26Goal 128 d26Moves := dagMovesOfCheck (by decide +kernel)
def d26Check := dagCheckNodeFast d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) 1 d26States d26Moves d26Links d26Sample d26Tags
def d26RootAt (token : Nat) : Bool :=
  let s := rootState d26Stock 5 token
  !dagAllowedRoot d26Witnesses s.2.1 || dagLocal d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) s ||
  dagRef 1 d26States d26Moves d26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26RootAll : treeBlock 0 32 d26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26Blk_0 : treeBlock 0 1 d26Check = true := by decide +kernel
theorem d26Roots : dagCheckRoots d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) d26Witnesses (dagRef 1 d26States d26Moves d26Links 0) d26Stock 5 = true := d26RootAll
theorem d26Known : Known d26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26Lower : Lower d26Mask d26Stock d26Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d26Autos _ _ _ d26Known _ d26Roots d26Blk_0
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
def d26Fact : Bound := (d26Mask, d26Stock, 6, d26Goal)

def d27Mask : Word := 0xf0f00000f0f00000f0f00000f0f0000
def d27Goal : Word := 0xf0f00000c0000000800000008000000
def d27Stock : List Word := [0xa0a00000a0a00000a0a00000a0a0000, 0xc0c00000c0c00000c0c00000c0c0000, 0xf0000000f0000000f0000000f000000, 0xf0f0000000000000f0f000000000000, 0xf0f00000f0f00000000000000000000]
def d27Witnesses := unpackWitnesses d27Stock [13850, 275993, 538131, 843856, 1094682]
def d27Cuts : List Bound := []
def d27Chart : Option RowChart := some ⟨[27, 59, 90, 91, 112, 113, 114, 115, 120, 121, 122, 123, 26, 51, 57, 58, 82, 83, 88, 89, 19, 48, 80, 81], rfl⟩
def d27Sample : DagSample := (0x191c8a6732996cb25b189c4a47229168b05a181c0a271198ec723b1d0ec345a281c0261b0c86c341b, 18)
def d27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d27Data : Forest := fun i => decodeNode 1 2 0x0 i
def d27Tags := dagTraceTagged d27Mask 18 (dagTagBases d27Stock 0x3ff18ccfa0ccf7f73dde1e7 0x1dd0888b804473e62d5e1c6 18) 4 d27Data
def d27States := dagTrace d27Mask d27Stock 4 d27Data
def d27MoveCert : List (DagMoveRecord 128) := []
def d27Moves := dagMoves d27MoveCert
theorem d27Autos : DagMovesOK d27Mask d27Goal 128 d27Moves := dagMovesOfCheck (by decide +kernel)
def d27Check := dagCheckNodeFast d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) 0 d27States d27Moves d27Links d27Sample d27Tags
def d27RootAt (token : Nat) : Bool :=
  let s := rootState d27Stock 4 token
  !dagAllowedRoot d27Witnesses s.2.1 || dagLocal d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) s ||
  dagRef 0 d27States d27Moves d27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27RootAll : treeBlock 0 32 d27RootAt = true := by decide +kernel
theorem d27Blk_0 : treeBlock 0 0 d27Check = true := rfl
theorem d27Roots : dagCheckRoots d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) d27Witnesses (dagRef 0 d27States d27Moves d27Links 0) d27Stock 4 = true := d27RootAll
theorem d27Known : Known d27Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27Lower : Lower d27Mask d27Stock d27Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d27Autos _ _ _ d27Known _ d27Roots d27Blk_0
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
def d27Fact : Bound := (d27Mask, d27Stock, 5, d27Goal)

def d28Mask : Word := 0xf0f0f0f000000000f0f0f0f00000000
def d28Goal : Word := 0xf0f0c0c000000000800000000000000
def d28Stock : List Word := [0xa0a0a0a000000000a0a0a0a00000000, 0xc0c0c0c000000000c0c0c0c00000000, 0xf000f00000000000f000f0000000000, 0xf0f0000000000000f0f000000000000, 0xf0f0f0f000000000000000000000000]
def d28Witnesses := unpackWitnesses d28Stock [30266, 292409, 554547, 816683, 1098786]
def d28Cuts : List Bound := []
def d28Chart : Option RowChart := some ⟨[59, 98, 99, 106, 107, 112, 113, 120, 121, 114, 115, 122, 43, 51, 57, 58, 96, 97, 104, 105, 56, 42, 34, 48], rfl⟩
def d28Sample : DagSample := (0x6670159acd078341a8546a309c4c2631198cc070301884462158ec663b1c8ec743b, 15)
def d28Links : DagLinks := dagLookupLinks 0x119 0x381f 3 1 5 2 1 3
def d28Data : Forest := fun i => decodeNode 1 6 0xc7e i
def d28Tags := dagTraceTagged d28Mask 15 (dagTagBases d28Stock 0x7ff0a49ef03d6dfa38f 0x1b60800ef02f24ee38e 15) 5 d28Data
def d28States := dagTrace d28Mask d28Stock 5 d28Data
def d28MoveCert : List (DagMoveRecord 128) := []
def d28Moves := dagMoves d28MoveCert
theorem d28Autos : DagMovesOK d28Mask d28Goal 128 d28Moves := dagMovesOfCheck (by decide +kernel)
def d28Check := dagCheckNodeFast d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) 2 d28States d28Moves d28Links d28Sample d28Tags
def d28RootAt (token : Nat) : Bool :=
  let s := rootState d28Stock 5 token
  !dagAllowedRoot d28Witnesses s.2.1 || dagLocal d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) s ||
  dagRef 2 d28States d28Moves d28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28RootAll : treeBlock 0 32 d28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28Blk_0 : treeBlock 0 2 d28Check = true := by decide +kernel
theorem d28Roots : dagCheckRoots d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) d28Witnesses (dagRef 2 d28States d28Moves d28Links 0) d28Stock 5 = true := d28RootAll
theorem d28Known : Known d28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28Lower : Lower d28Mask d28Stock d28Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d28Autos _ _ _ d28Known _ d28Roots d28Blk_0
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
def d28Fact : Bound := (d28Mask, d28Stock, 6, d28Goal)

def c4Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def c4Goal : Word := 0xf0f0c0c0c000c000800000008000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [13850, 275993, 538131, 800267, 1098818, 1348618]
def c4Cuts : List Bound := [d2Fact, d12Fact, d25Fact, d26Fact, d27Fact, d28Fact]
def c4Chart : Option RowChart := some ⟨[27, 59, 74, 75, 90, 98, 99, 112, 113, 120, 121, 106, 11, 26, 43, 51, 57, 58, 66, 67, 82, 83, 88, 89], rfl⟩
def c4Sample : DagSample := (0xd1c06270181c0c06211188a271309c4864b2492c345a281c0c07021128904a0592c8663158ec663b1c8ec743b0512884620586c261b0c86c341b, 26)
def c4Links : DagLinks := dagLookupLinks 0x982609826090a3188620809e2745d070593605715c1344c10334cd02c89206001 0x60cc17030624c17930558911018558f16334570f14040524c1333c480f1133c470f1033d3cc64c026280390f483989090183f0f8e63e34038cc3e2c108ac3e24cf88f441f0f8692c14cfc43190cc50202604038003f 10 4 12 5 1 6
def c4Data : Forest := fun i => decodeNode 5 17 0x12614930999a430f1f260c33c601e330f15e906c3e2b1f14038b87c30421e1f08cf85e881c3e0c9604cfc26321314081304038207e0 i
def c4Tags := dagTraceTagged c4Mask 26 (dagTagBases c4Stock 0xffff0c3f8c7d0e670f3c073bef19cfffc1e0fcf 0x17bd041e843c0e46071e031aeb894bdf51e0f8e 26) 7 c4Data
def c4States := dagTrace c4Mask c4Stock 7 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNodeFast c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 25 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 7 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 25 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Blk_0 : treeBlock 0 25 c4Check = true := by decide +kernel
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 25 c4States c4Moves c4Links 0) c4Stock 7 = true := c4RootAll
theorem c4Known : Known c4Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d28Lower) d27Lower) d26Lower) d25Lower) d12Lower) d2Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 8 := by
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
  · simp only [c4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c4Fact : Bound := (c4Mask, c4Stock, 8, c4Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0c0f000f000f0f00000a0000000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [14876, 314468, 539157, 801293, 1075220, 1349644]
def c5Cuts : List Bound := []
def c5Chart : Option RowChart := some ⟨[29, 31, 102, 103, 54, 55, 60, 62, 76, 77, 78, 79, 28, 30, 100, 101, 13, 15, 38, 39, 44, 45, 46, 47], rfl⟩
def c5Sample : DagSample := (0x131981e66321308c4c320d0384c231983c360793c2e37128d48a4d071382c36120d0884c069342a350787c2e1f3299c3c1f061302834068742a1d32198381d, 28)
def c5Links : DagLinks := dagLookupLinks 0xf0f0f0f0f0f0e1d1d0c1c0b1a1911801 0x73286b1c663c5e3050404834433e3b32332a2b1e204218361026081a003f 8 4 11 4 1 6
def c5Data : Forest := fun i => decodeNode 4 15 0xca258e463c6c608100c1a133e16642ca858f0842106c209840d083f0 i
def c5Tags := dagTraceTagged c5Mask 28 (dagTagBases c5Stock 0xf6998a2cb66492096675d3499b6dc3cc3c200f0fcd 0x3a11082a82208205445554588a69d3cc34040f0f8c 28) 6 c5Data
def c5States := dagTrace c5Mask c5Stock 6 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNodeFast c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 15 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 6 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 15 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Blk_0 : treeBlock 0 15 c5Check = true := by decide +kernel
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 15 c5States c5Moves c5Links 0) c5Stock 6 = true := c5RootAll
theorem c5Known : Known c5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower c5Mask c5Stock c5Goal 7 := by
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
def c5Fact : Bound := (c5Mask, c5Stock, 7, c5Goal)

def d29Mask : Word := 0xff000000ff000000ff000000ff000000
def d29Goal : Word := 0xff000000fc000000f8000000a8000000
def d29Stock : List Word := [0xaa000000aa000000aa000000aa000000, 0xcc000000cc000000cc000000cc000000, 0xf0000000f0000000f0000000f0000000, 0xff00000000000000ff00000000000000, 0xff000000ff0000000000000000000000]
def d29Witnesses := unpackWitnesses d29Stock [13850, 275993, 539161, 817180, 1094682]
def d29Cuts : List Bound := []
def d29Chart : Option RowChart := some ⟨[27, 29, 59, 60, 62, 90, 92, 120, 121, 31, 93, 94, 28, 30, 57, 58, 88, 89, 26, 56, 25, 24, 28, 30], rfl⟩
def d29Sample : DagSample := (0x72781c1e0b2791d0f8b25b1d0ec3c5e2c1e0723d2c1683c1f0e1703c3e1c0f0723b0e074345a0e0f0321d0c86c341b, 21)
def d29Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d29Data : Forest := fun i => decodeNode 1 6 0x3e i
def d29Tags := dagTraceTagged d29Mask 21 (dagTagBases d29Stock 0x1d6a10f58e4095eb079aa659467 0x52800d4860011ca058a2351046 21) 5 d29Data
def d29States := dagTrace d29Mask d29Stock 5 d29Data
def d29MoveCert : List (DagMoveRecord 128) := []
def d29Moves := dagMoves d29MoveCert
theorem d29Autos : DagMovesOK d29Mask d29Goal 128 d29Moves := dagMovesOfCheck (by decide +kernel)
def d29Check := dagCheckNodeFast d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) 1 d29States d29Moves d29Links d29Sample d29Tags
def d29RootAt (token : Nat) : Bool :=
  let s := rootState d29Stock 5 token
  !dagAllowedRoot d29Witnesses s.2.1 || dagLocal d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) s ||
  dagRef 1 d29States d29Moves d29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29RootAll : treeBlock 0 32 d29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29Blk_0 : treeBlock 0 1 d29Check = true := by decide +kernel
theorem d29Roots : dagCheckRoots d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) d29Witnesses (dagRef 1 d29States d29Moves d29Links 0) d29Stock 5 = true := d29RootAll
theorem d29Known : Known d29Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29Lower : Lower d29Mask d29Stock d29Goal 6 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d29Autos _ _ _ d29Known _ d29Roots d29Blk_0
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
def d29Fact : Bound := (d29Mask, d29Stock, 6, d29Goal)

def d30Mask : Word := 0xff00ff0000000000ff00ff0000000000
def d30Goal : Word := 0xff00fc0000000000f800000000000000
def d30Stock : List Word := [0xaa00aa0000000000aa00aa0000000000, 0xcc00cc0000000000cc00cc0000000000, 0xf000f00000000000f000f00000000000, 0xff00000000000000ff00000000000000, 0xff00ff00000000000000000000000000]
def d30Witnesses := unpackWitnesses d30Stock [30266, 292409, 555064, 816683, 1102890]
def d30Cuts : List Bound := []
def d30Chart : Option RowChart := some ⟨[59, 60, 61, 62, 106, 107, 108, 109, 120, 121, 111, 63, 57, 58, 104, 105, 47, 56, 43, 44, 45, 46, 42, 41], rfl⟩
def d30Sample : DagSample := (0x1c9e0d0781c1e0746a169b45c3e341b0586c168f4743e349ac566b160f0723d341a8546a158ec703c1c8ec743b, 20)
def d30Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700830041a060c010580e2b0e132588620398f18c50a06c4026180f080382010001f 9 4 12 4 1 6
def d30Data : Forest := fun i => decodeNode 4 16 0x10e0306010401c3c38192c1620131e131410361026101e100e1008101f0 i
def d30Tags := dagTraceTagged d30Mask 20 (dagTagBases d30Stock 0xfb330e4ccf0fcc41473b08b4b 0x42220b04470d8801451988b4a 20) 6 d30Data
def d30States := dagTrace d30Mask d30Stock 6 d30Data
def d30MoveCert : List (DagMoveRecord 128) := []
def d30Moves := dagMoves d30MoveCert
theorem d30Autos : DagMovesOK d30Mask d30Goal 128 d30Moves := dagMovesOfCheck (by decide +kernel)
def d30Check := dagCheckNodeFast d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) 15 d30States d30Moves d30Links d30Sample d30Tags
def d30RootAt (token : Nat) : Bool :=
  let s := rootState d30Stock 6 token
  !dagAllowedRoot d30Witnesses s.2.1 || dagLocal d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) s ||
  dagRef 15 d30States d30Moves d30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30RootAll : treeBlock 0 32 d30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30Blk_0 : treeBlock 0 15 d30Check = true := by decide +kernel
theorem d30Roots : dagCheckRoots d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) d30Witnesses (dagRef 15 d30States d30Moves d30Links 0) d30Stock 6 = true := d30RootAll
theorem d30Known : Known d30Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30Lower : Lower d30Mask d30Stock d30Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d30Autos _ _ _ d30Known _ d30Roots d30Blk_0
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
def d30Fact : Bound := (d30Mask, d30Stock, 7, d30Goal)

def d31Mask : Word := 0xff00ff00ff00ff00
def d31Goal : Word := 0xf8000000a8000000
def d31Stock : List Word := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def d31Witnesses := unpackWitnesses d31Stock [13850, 275993, 539161, 800267, 1079324]
def d31Cuts : List Bound := []
def d31Chart : Option RowChart := some ⟨[27, 29, 59, 60, 62, 61, 31, 63, 27, 29, 59, 60, 25, 28, 30, 57, 58, 13, 15, 43, 44, 45, 46, 47], rfl⟩
def d31Sample : DagSample := (0x158ec743e1d0ec1e1f1c8f43c1f0f0f81a1d1c0f0723b0e074383c0586c321d0c86c341b, 16)
def d31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d31Data : Forest := fun i => decodeNode 1 2 0x0 i
def d31Tags := dagTraceTagged d31Mask 16 (dagTagBases d31Stock 0xead0ffff5fb4f64bbd6f 0xe8c06ef71730f609994e 16) 4 d31Data
def d31States := dagTrace d31Mask d31Stock 4 d31Data
def d31MoveCert : List (DagMoveRecord 128) := []
def d31Moves := dagMoves d31MoveCert
theorem d31Autos : DagMovesOK d31Mask d31Goal 128 d31Moves := dagMovesOfCheck (by decide +kernel)
def d31Check := dagCheckNodeFast d31Mask d31Goal d31Chart (dagKnownCloses d31Goal d31Cuts) 0 d31States d31Moves d31Links d31Sample d31Tags
def d31RootAt (token : Nat) : Bool :=
  let s := rootState d31Stock 4 token
  !dagAllowedRoot d31Witnesses s.2.1 || dagLocal d31Mask d31Goal d31Chart (dagKnownCloses d31Goal d31Cuts) s ||
  dagRef 0 d31States d31Moves d31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d31RootAll : treeBlock 0 32 d31RootAt = true := by decide +kernel
theorem d31Blk_0 : treeBlock 0 0 d31Check = true := rfl
theorem d31Roots : dagCheckRoots d31Mask d31Goal d31Chart (dagKnownCloses d31Goal d31Cuts) d31Witnesses (dagRef 0 d31States d31Moves d31Links 0) d31Stock 4 = true := d31RootAll
theorem d31Known : Known d31Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d31Lower : Lower d31Mask d31Stock d31Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d31Autos _ _ _ d31Known _ d31Roots d31Blk_0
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
def d31Fact : Bound := (d31Mask, d31Stock, 5, d31Goal)

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
def c6Goal : Word := 0xff00fc00fc00fc00f8000000a8000000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xf000f000f000f000f000f000f000f000, 0xff000000ff000000ff000000ff000000, 0xff00ff0000000000ff00ff0000000000, 0xff00ff00ff00ff000000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [13850, 275993, 539161, 800267, 1079324, 1348618]
def c6Cuts : List Bound := [d5Fact, d15Fact, d22Fact, d26Fact, d29Fact, d30Fact, d31Fact]
def c6Chart : Option RowChart := some ⟨[27, 29, 59, 60, 62, 120, 121, 74, 75, 76, 77, 90, 28, 30, 57, 58, 88, 89, 104, 105, 44, 45, 46, 47], rfl⟩
def c6Sample : DagSample := (0x6934b279158ec743e2492c743b06130b0780787c723d241283c1f0592c3c3e06874703c1c8ec381d05128383c0586c321d0c86c341b, 24)
def c6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c6Data : Forest := fun i => decodeNode 1 2 0x0 i
def c6Tags := dagTraceTagged c6Mask 24 (dagTagBases c6Stock 0xcb282075459075d7df92d7543cbcabecdacf 0x4920003441805555d7829650349c29e8ca8e 24) 7 c6Data
def c6States := dagTrace c6Mask c6Stock 7 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNodeFast c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 0 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 7 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 0 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
theorem c6Blk_0 : treeBlock 0 0 c6Check = true := rfl
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 0 c6States c6Moves c6Links 0) c6Stock 7 = true := c6RootAll
theorem c6Known : Known c6Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d31Lower) d30Lower) d29Lower) d26Lower) d22Lower) d15Lower) d5Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 8 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c6Fact : Bound := (c6Mask, c6Stock, 8, c6Goal)

def c7Mask : Word := 0xffff0000ffff0000ffff0000ffff0000
def c7Goal : Word := 0xffff0000fc000000f8f00000a8000000
def c7Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xcccc0000cccc0000cccc0000cccc0000, 0xf0f00000f0f00000f0f00000f0f00000, 0xff000000ff000000ff000000ff000000, 0xffff000000000000ffff000000000000, 0xffff0000ffff00000000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [13850, 275993, 539161, 800275, 1075220, 1356826]
def c7Cuts : List Bound := []
def c7Chart : Option RowChart := some ⟨[27, 29, 59, 90, 92, 54, 55, 31, 60, 62, 52, 91, 28, 30, 51, 57, 58, 88, 89, 49, 50, 25, 56, 26], rfl⟩
def c7Sample : DagSample := (0xb070189c0a45a181c02e37198ec64362c96c743b0f1782c360b87c62352c1683c1f0e1702a350a87460341c8ec381d0d16828340986c321d0c86c341b, 27)
def c7Links : DagLinks := dagLookupLinks 0xd59 0x16242c7803f 3 1 11 2 1 3
def c7Data : Forest := fun i => decodeNode 2 13 0x62498f20fc i
def c7Tags := dagTraceTagged c7Mask 27 (dagTagBases c7Stock 0x3c514106f5459025d75de14f7d50bfd85586cd6cf 0x28410002b4418081c71ce10e7940bbc814a68c68e 27) 6 c7Data
def c7States := dagTrace c7Mask c7Stock 6 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNodeFast c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 3 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 6 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 3 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Blk_0 : treeBlock 0 3 c7Check = true := by decide +kernel
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 3 c7States c7Moves c7Links 0) c7Stock 6 = true := c7RootAll
theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 7 := by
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
  · intro b h; cases h
def c7Fact : Bound := (c7Mask, c7Stock, 7, c7Goal)

def c8Mask : Word := 0xffffffff00000000ffffffff00000000
def c8Goal : Word := 0xfffffccc00000000f8f0000000000000
def c8Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [30266, 292409, 550960, 816691, 1075236, 1360930]
def c8Cuts : List Bound := [d8Fact, d18Fact, d24Fact, d28Fact, d30Fact]
def c8Chart : Option RowChart := some ⟨[59, 108, 109, 55, 52, 60, 61, 62, 98, 99, 102, 103, 51, 57, 58, 100, 101, 104, 105, 48, 49, 50, 38, 56], rfl⟩
def c8Sample : DagSample := (0x1399c4e37198dcc866131984c36329b464363098c4663128d4c86c188d4c062111884834198ec60341c8ec743b, 20)
def c8Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c8Data : Forest := fun i => decodeNode 1 2 0x0 i
def c8Tags := dagTraceTagged c8Mask 20 (dagTagBases c8Stock 0x9ad606529f0210bff394fdc6be2e8b 0x129402108f00003de310ed429e2e8a 20) 8 c8Data
def c8States := dagTrace c8Mask c8Stock 8 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNodeFast c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 0 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 8 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 0 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
theorem c8Blk_0 : treeBlock 0 0 c8Check = true := rfl
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 0 c8States c8Moves c8Links 0) c8Stock 8 = true := c8RootAll
theorem c8Known : Known c8Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d30Lower) d28Lower) d24Lower) d18Lower) d8Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 9 := by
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
  · simp only [c8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c8Fact : Bound := (c8Mask, c8Stock, 9, c8Goal)

def c9Mask : Word := 0xffffffffffffffff
def c9Goal : Word := 0xf8f00000a8000000
def c9Stock : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def c9Witnesses := unpackWitnesses c9Stock [13850, 275993, 539161, 800275, 1062411, 1337364]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[27, 29, 59, 52, 53, 54, 55, 31, 60, 62, 61, 63, 21, 23, 25, 28, 30, 51, 57, 58, 15, 26, 19, 20], rfl⟩
def c9Sample : DagSample := (0xb8dc4834198ec64361d0ec2c360787c2e1f188d43c1f0a8d41a1d0a87460341c8ec381d0a0d0161b0986c321d0c86c341b, 22)
def c9Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c9Data : Forest := fun i => decodeNode 1 2 0x0 i
def c9Tags := dagTraceTagged c9Mask 22 (dagTagBases c9Stock 0xfca683fffff2b5b7f5ff64bf426eafedf 0x788602f7bef0a535f1de60bf40668ee9e 22) 5 c9Data
def c9States := dagTrace c9Mask c9Stock 5 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNodeFast c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 0 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 5 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 0 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
theorem c9Blk_0 : treeBlock 0 0 c9Check = true := rfl
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 0 c9States c9Moves c9Links 0) c9Stock 5 = true := c9RootAll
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

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xfffffcccfc00fc00f8f00000a8000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [13850, 275993, 539161, 800275, 1062411, 1337364, 1610762]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact]
def f7Chart : Option RowChart := some ⟨[27, 29, 59, 52, 53, 54, 55, 31, 60, 62, 74, 75, 28, 30, 51, 57, 58, 88, 89, 100, 101, 104, 105, 43], rfl⟩
def f7Sample : DagSample := (0x5e1b160d0145a2c1e0a61b0e0f0c86c29168b05c2c168d0780e1704c66221304c36181c0a070301c0345a320d0846211188844a24130c866069342e37120d0663b190d8924b1d0ec184c0b0d81e1f0b87c6235241283c1f0592c2a35068742a1d180d0723b0e074144a0a0d0161b0986c321d0c86c341b, 53)
def f7Links : DagLinks := dagLookupLinks 0xa602980a602980a602980a602980a602980a602980a602980a602980a602980a602961a582960a506921a4068c2a3028c0a3028c0a3028c0a3028c0a3028c0a3028c0a3028c0a3028c0a286881a186860a182841a086801a002800a002800a0028009f0a7c09f027c09f027a19e827a09e827a09e827a09e827a09e827a09e827a09e827a09e827a09e827a09e827a09d8a6879a025c697025c097025c097025c097025c0958e560958256095825609582560958256095825609582560958250393864e093824839186441884a1c2851212184060e183820c1820a0618182060818206081820037f09fc07f01f637d81f607c0df007c01f007c01f007b85ee07b05ec07895e207805da37605d427485ca47189c417085c016f09bc06f01b826c8d9ac6681943640990064018a362818a0610d82160817c358b546e4ca91cb42a4f2c37a8caa2c3492f221470c189c5470eb422c00c0001 0x610cd182f546025517e954603d517ec545f3d217cf485f3d517a9305e24c1789305ebd51789545da501752545c3151752505cbd116c92c56193d42620498c7d003145c49416e92c54993d40620490c7cfe3145abd113ec383f24b16af444f30e0fa92c5b3d516b2504eb0e0f892c5a4981672545a494567250593d1562f4455b13d50c4b58310d5ec3f53b0e54cc3852a52d5c93f5224cd4492c4e0d3d5a3434c0cdcf6314553d694693d563d8156f54553151529605449814f260533d514b26052498146f60513d513ef444f30e0f492c50bd51409544fc9413ac383ca4b13d2504eb0e0f092c4e3d81372544dc94134f444ca4b12c64f4a988132f484c49812ef604b3d212af484630f12803045b0f127260493181229604524c12094844a4c110c3c43b0f11e93c4724f11a930483d591a93247b1591cc3e46a4f91925145c94114c4f44b12d10c3943b0e10c94f42a52d0893741a4cd0492d40a4b0fcf443eb0e0f492c403d50fe9543f4940f8c383ca4b0fb2503e30e0f092c3dbd50f52503cb0e0f092c383d64d8f5532bd10c0c552b30e0a095b27a5648092c1b99645262b0e1880ee03e3b00c8d0f45323d10b8c3f2ab0e0889431fa4b0606431418ac366203a810ce803f3980cce402b38807ce125037bd50d6c4a372554da9542a24b09864f1f18804e31f0d0c50d955c35bd68cef443530e0b093129a4b09665b3498dc7a620130c7c32314345570cef562db0f4a4c3825256c7892c1298ac30620330168cb251324940bec4b28b0e09294f1da4b06a64f1218ac2e62031813cc402b30807cc155c2fbd10b4c3e2c24f8bc92c23996cba62b1d18804631f0b0c50b955c2dbd10b4c562ca568b09562ba4b08c65b1c98804431f0a8c50ad2512ac940a8c4f29b12ca4c3928b0e08a94f20a4dc7092c19993c586371098ac286202849449f250273d509ac5526313c96c4b2530e492c382425548e94b2324cc8a92c190d3c56337098c508955c21bd588493d20a4b0243142049447f2501f313c7ac4b1e30e476c381d252c729331c24b06264f1518dc226201bc9406cc551ab0e06895519a4b06464f1898806155c17bd585cf4816a4f45892c15996c5462014d5745155c13bd6c4cf5712bd1448f4411b15c44c3f10b0e0409560fa4f83c9320ea4c0392510dc94034c4f0cb12c30c390bb0e02c94b0aa4cc2892c09993c246370898802125107c9401cc4f06b12c18c3905b0e01494b04a4cc1092c03993c0c6370298800834f018cdc0431f008c500007f 14 5 13 8 1 7
def f7Data : Forest := fun i => decodeNode 8 21 0xcd2c1ea95af54aa62a553d525dea9169548b4a0434941c1e88e12506e496373d51564a0a52514f92827bd153de889ec434f61fa7a4fd3c6869ef604d7aa26b151352c09b2604c93025bd512a4c091260477b023bd5119ea87e9543f9281e4940e587072f603392817bd10bde905b2602c7b0163d20b1e90560302a930143180a12c050f562062b0fb0f87d27c3f2511e9280f313c798963cc391e61c0f253c792963c9371e4998f24b4792583cf541b4aa0dc940624a02ac38157aa0a4940498702492c1201f0880c8440862003f100198800ac4003e212500f7aa07a5543d2a81f55c0e7ad0730e038c6e1d55c0d7ab068168364a2192500c0278600ac3003e1955c0b7a205a4b02cc561755c0a7a2053158292b4149560a496054944264a012c4f0962584b0e4258701325108928043d50218aa10c4f086258430e42187010955084a58424cc212581155c077ab03a4f41d2580f2510692803313c198960cc390661c03252c192660c92c0692802b154158700a9550549602993c14c400b55c047ab023d201127a0892c0432d82188012aba0755c037ad81bd5c0de8a06f440362b81b0fc0d870069560349f01a4c80d260072510292801313c0989604c390261c01252c092660492c023278118dc08c40052510192800b13c0589602c390161c00a52c052660292c013278098dc04c400234f0119b808c7c046280207f00 i
def f7Tags := dagTraceTagged f7Mask 53 (dagTagBases f7Stock 0x19fef7e142810158af72f522641fbe7e07af5fbfbff4234bb76efa34f08fa7d7a92a528babddc2b7100000d677d9f 0xdf26dc102000308ad5274206003ba3405ab57aff4f02143a74ebe30f0878797282a428b8b5cc0b3100000d473d1e 53) 10 f7Data
def f7States := dagTrace f7Mask f7Stock 10 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNodeFast f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 195 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 10 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 195 f7States f7Moves f7Links 0 token s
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
theorem f7Blk_192 : treeBlock 192 3 f7Check = true := by decide +kernel
theorem f7Mrg_0_0 : treeBlock 0 64 f7Check = true := @treeBlock_merge 0 32 32 f7Check f7Blk_0 f7Blk_32
theorem f7Mrg_0_64 : treeBlock 64 64 f7Check = true := @treeBlock_merge 64 32 32 f7Check f7Blk_64 f7Blk_96
theorem f7Mrg_0_128 : treeBlock 128 64 f7Check = true := @treeBlock_merge 128 32 32 f7Check f7Blk_128 f7Blk_160
theorem f7Mrg_1_0 : treeBlock 0 128 f7Check = true := @treeBlock_merge 0 64 64 f7Check f7Mrg_0_0 f7Mrg_0_64
theorem f7Mrg_1_128 : treeBlock 128 67 f7Check = true := @treeBlock_merge 128 64 3 f7Check f7Mrg_0_128 f7Blk_192
theorem f7Mrg_2_0 : treeBlock 0 195 f7Check = true := @treeBlock_merge 0 128 67 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 195 f7States f7Moves f7Links 0) f7Stock 10 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 11 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Mrg_2_0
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.and, [0, 4]⟩,
  ⟨.or, [7, 6]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.and, [2, 4]⟩,
  ⟨.or, [11, 6]⟩,
  ⟨.and, [9, 3]⟩,
  ⟨.and, [13, 8]⟩,
  ⟨.and, [10, 5]⟩,
  ⟨.and, [15, 12]⟩,
  ⟨.or, [14, 16]⟩
], 17⟩

abbrev target7 : (Fin 7 → Bool) → Bool := fun x =>
  (340282302031836614295888258513602871296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def raw7 : List (BitVec 128) := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000
]

def goal7 : BitVec 128 := 0xfffffcccfc00fc00f8f00000a8000000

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

theorem hRaw7 :
    hcsCheckPow (fun r => (raw7.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem hGoal7 :
    hcsCheckPow (fun r => goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  dsimp only [target7]
  simp only [tableIndex_testBit7]
  decide +kernel

theorem hFan7 : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem hEval7 : (witness.gates.foldl hcsStep raw7).getD witness.output 0 = goal7 := by
  decide +kernel

theorem hRootLower7 : Lower (fullMask 128) (raw7.map BitVec.toNat) goal7.toNat 11 :=
  hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target7 11 := by
  refine ⟨witness, hFan7, ?_, ?_⟩
  · decide
  · exact hcsWitnessEval (n := 7) raw7 goal7 witness target7 hFan7 hRaw7 hGoal7 hEval7

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target7 t → 11 ≤ t := by
  intro t ht
  exact hcsLower (n := 7) raw7 goal7 11 target7 hRaw7 hGoal7 hRootLower7 t ht

end PEqualNP.Outside.V_meta_113763__k11_aux

theorem PEqualNP.Outside.V_meta_113763__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302031836614295888258513602871296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302031836614295888258513602871296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113763__k11_aux.upper, PEqualNP.Outside.V_meta_113763__k11_aux.lower⟩
