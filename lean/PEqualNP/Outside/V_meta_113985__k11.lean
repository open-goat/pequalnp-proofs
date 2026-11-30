import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113985__k11_aux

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

end PEqualNP.Outside.V_meta_113985__k11_aux
namespace PEqualNP.Outside.V_meta_113985__k11_aux.PackedRect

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

end PEqualNP.Outside.V_meta_113985__k11_aux.PackedRect
namespace PEqualNP.Outside.V_meta_113985__k11_aux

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
def d0Goal : Word := 0x11111100110010001100000000000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [38984, 290864, 553000, 815128, 1087500]
def d0Cuts : List Bound := []
def d0Chart : Option RowChart := some ⟨[56, 60, 76, 88, 104, 112, 116, 92, 108, 120, 124, 56, 72, 28, 40, 44, 48, 52, 24, 80, 84, 96, 100, 68], rfl⟩
def d0Sample : DagSample := (0x16130384c32130a84c0e160a874321d0a8700e0e06874321c058381a0e0c068181c05068281c0c07028160385c241a090582213030580e0f0583c1a0f0184c0c0e05038180e0904c, 32)
def d0Links : DagLinks := dagLookupLinks 0xb602d80b602d80b602d80b602d80b506d01b20ac80b202c80b202c80b202c80b202c41b102c01b002c00b002c00b002c00af06bc0ae06b80ae02b41ac06ac1ab02a42a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a902a40a806a00a802a00a802a00a802a00a50e940a406900a402900a402900a402900a402882a202880a202880a202880a202880a202880a202880a00a5c9940e482900a1c9840e0828009e087609b496911944620d8025d0d6c25909409500140048212003e28f803e00d0a3400d003400b082c008c90188001 0x1046308131841312204061000387f0283c0141f80a0fa0507c3303d9981f24c0f6c60786283d4981e0c60f2048786283b8141d80709a678750103761c18e4b0a2c40463361e9950ccc685662874011118041cd8f0e46787103c343189c00a0866686f00c3761c18a4b0a0c404c3321e1950c8c68546286d00d118041b24f0d66786a03c33c991a4070ccc483a0343461f19e4f8cd268593312a1929080d0700506501c1b994190030c78706292c27b1012ccc8826543131a1498a184034460106093c2fb1e174cc0bc0785d6402001b0d80a85e0185cc3c2db181680c0b3262580102bc9e15a4c0aa04854932298080c0c60a402051c382849613d880946643e32a1a18f0a0c509c0222300826e1c1324b096c404a314248151200785e01c470082361c1164c889258436201d194908c6482628400331f8128f80207b8703c92c1db190e98a872c40383261b98a0d80cc6a0323400819e1c0ca4b062c4030314178190b80a85a03c2c00815e1c0aa4b052c4028314138190980a84a03c2400e1180408b0e443870209370fc9987a4b43b2581c6370db198698ac32c4e186210bb10058cdc2a6661432b09993848c7c22636103150798a0380dc1a0660c032058158280a81204e0801f0380f01806c0a0260400f01807008024020100001f 14 6 12 8 1 8
def d0Data : Forest := fun i => decodeNode 7 19 0xc49e4063c80e70028dc051940a314985e630bd260ec091db143902860038c00411808a263c42678840f108142000c3f87078034f49e1d33c3a07874070e61f1a93e3526868070d00619c383125860034c49e1763c2e0785d900b61e156302a060564c4a0081493c272604c0909c991201024020470e084961062020022430e06c960d6201a628340a8680f0d0081b8702e4c85c960b620166322cc5058198b025160102f0e044960863210c54218804193083141006620064400408c380925811880218a040320805410078200404c380525809880118a02032040540807810070200805872070e00c9b819330325a064b00b1b8163302c560589c0b10816200266e04ccc0995813270263e04c6c098a813140206e040cc08190102b020540409c080f8101e020360404c08078100e0201204020080f80 i
def d0Tags := dagTraceTagged d0Mask 32 (dagTagBases d0Stock 0xff67ff1107ffc8ee0ffaf5eef89d3ffff64012f1 0x3724ee01a27f40665dcab1aac8911dddfff812f0 32) 7 d0Data
def d0States := dagTrace d0Mask d0Stock 7 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNodeFast d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 131 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 7 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 131 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_0 : treeBlock 0 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_32 : treeBlock 32 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_64 : treeBlock 64 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_96 : treeBlock 96 32 d0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Blk_128 : treeBlock 128 3 d0Check = true := by decide +kernel
theorem d0Mrg_0_0 : treeBlock 0 64 d0Check = true := @treeBlock_merge 0 32 32 d0Check d0Blk_0 d0Blk_32
theorem d0Mrg_0_64 : treeBlock 64 64 d0Check = true := @treeBlock_merge 64 32 32 d0Check d0Blk_64 d0Blk_96
theorem d0Mrg_1_0 : treeBlock 0 128 d0Check = true := @treeBlock_merge 0 64 64 d0Check d0Mrg_0_0 d0Mrg_0_64
theorem d0Mrg_2_0 : treeBlock 0 131 d0Check = true := @treeBlock_merge 0 128 3 d0Check d0Mrg_1_0 d0Blk_128
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 131 d0States d0Moves d0Links 0) d0Stock 7 = true := d0RootAll
theorem d0Known : Known d0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d0Autos _ _ _ d0Known _ d0Roots d0Mrg_2_0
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
def d0Fact : Bound := (d0Mask, d0Stock, 8, d0Goal)

def d1Mask : Word := 0x44444444444444444444444444444444
def d1Goal : Word := 0x44444440444440404400000000000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [35906, 291890, 554026, 816154, 1084422]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[58, 62, 106, 78, 82, 90, 102, 70, 114, 94, 110, 86, 74, 98, 42, 46, 50, 54, 66, 26, 30, 6, 14, 38], rfl⟩
def d1Sample : DagSample := (0x151a82c56251682452251a88452311a8c466071383c3e170f86c3e251380c460d0e8543a190e88446, 18)
def d1Links : DagLinks := dagLookupLinks 0x119 0xe4801f 3 1 10 2 1 3
def d1Data : Forest := fun i => decodeNode 1 11 0x32483e i
def d1Tags := dagTraceTagged d1Mask 18 (dagTagBases d1Stock 0x3fe318b739d1ceaafb907f1 0xbc2183319414aa8eb103d0 18) 5 d1Data
def d1States := dagTrace d1Mask d1Stock 5 d1Data
def d1MoveCert : List (DagMoveRecord 128) := []
def d1Moves := dagMoves d1MoveCert
theorem d1Autos : DagMovesOK d1Mask d1Goal 128 d1Moves := dagMovesOfCheck (by decide +kernel)
def d1Check := dagCheckNodeFast d1Mask d1Goal d1Chart (dagKnownCloses d1Goal d1Cuts) 2 d1States d1Moves d1Links d1Sample d1Tags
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

def d2Mask : Word := 0x5050505050505050505050505050505
def d2Goal : Word := 0x5050500050400000500000000000000
def d2Stock : List Word := [0x4040404040404040404040404040404, 0x5000500050005000500050005000500, 0x5050000050500000505000005050000, 0x5050505000000000505050500000000, 0x5050505050505050000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [42064, 290864, 553000, 815128, 1090578]
def d2Cuts : List Bound := []
def d2Chart : Option RowChart := some ⟨[56, 58, 82, 88, 104, 106, 112, 90, 114, 120, 122, 56, 80, 26, 40, 42, 48, 50, 72, 74, 24, 96, 98, 66], rfl⟩
def d2Sample : DagSample := (0x6452311483452251483458311a83438151a85438181c0c070311a06438281c05068251a89058301a0345a241a084522816030580d0e8543a190e824520c0e05038180e0a052, 31)
def d2Links : DagLinks := dagLookupLinks 0xb602d80b602d80b602d80b602d80b602d80b506d01b20ac80b202c80b202c80b202c41b102c01af06b81ae02b02ac02b00ac02b00ac02b00ac02b00ac02b00ac02b00ac02b00ac02ac1ab02ac0ab02ac0ab02ac0aa06a80aa02a80a906a40a902a40a902a40a902a40a902a40a902a40a902a40a902a01a802a00a802a00a802982a602980a602980a602980a602980a30e8c0a302881a202880a202880a202880a202880a202880a00a5c9940e482900a1c98311fc47c0de827809bc96c0da8268098085d0d6c25909409500140048212003e28f803e00f803620d802c28b002c008c90188001 0x1040308101841312204c61000207f01c3f3181f58c0fd2607d3303b0141f00a0f6050763283d0141e4040f1260773243b00c1d8ca09a678750103761c18e4b0a2c40463361e9930d4c785662874011118041cd8f0e46787103c2e1989c00a0866686f00c3761c18a4b0a0c404c3321e1930d0c78546286d00d118041b24f0d2c606b33c3501e1a65008406c39018198091a30f0ce660660302d998994070766486401031e1c18a4b09ec404b332201950c8c785262861011118041824f0bec785e03c2d319174040b2648300342e61f16e4c4b4c7c596342a3130fc0d05a038580102bc9e15a4c0aa04854632298080b0c70a401851c382849613d880946643e32a1d18d0a0c509c01a2300826e1c1324b096c404a314248150e406890024470082361c1164c8892584362021199904c9480628300291f80c8f80207b8703c92c1db100e8c50720643802a1b8090d80206b8703492c19b198c9880626643032a1798d0b8c505a04c2c00815e1c0aa4b052c4028314138190980a84a034240121180408b0e443870209370fc9987a4b43b2581c6370db198698ac32c4e186210bb10058cdc2a6661432b09993848c7c22636103150798a0380dc1a0660c032058158280a81204e0801f0380d8180680a0260401201807808024020100001f 14 6 12 8 1 8
def d2Data : Forest := fun i => decodeNode 7 19 0xc49dcc63b8087001cdd261a8cc35014530289e050e8041d4983132462650b80411808a263c42678840f108142000c3f87078034f49e1d33c3a07876500e61e1b330360606c070d00819c383125860044c49e1763c2e0785c040b61f1493128c7c518d0a0081493c272604c0909b191201024018470e08496106202001a430e06c960d6201a628340a868090d0081b8702e4c85c960b620166662cc94598a0b019160102f0e03c96076200e6281c0c83815070120e0101f0e02c96056330ac4014cc829950531a0a62814098280405c380525809880118a02032040540806810090200805872070e00c9b819330325a064b00b1b8163302c560589c0b10816200266e04ccc0995813270263e04c6c098a813140206e040cc08190102b020540409c080f8101b020340404c08090100f0201204020080f80 i
def d2Tags := dagTraceTagged d2Mask 31 (dagTagBases d2Stock 0x7ebbff1107ff51ddf5d95ffc3e6fdf77a8094f1 0x2a1aee01c5fa40cd54984eecee0ece67fcc94f0 31) 7 d2Data
def d2States := dagTrace d2Mask d2Stock 7 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNodeFast d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 131 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 7 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 131 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_0 : treeBlock 0 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_32 : treeBlock 32 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_64 : treeBlock 64 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_96 : treeBlock 96 32 d2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Blk_128 : treeBlock 128 3 d2Check = true := by decide +kernel
theorem d2Mrg_0_0 : treeBlock 0 64 d2Check = true := @treeBlock_merge 0 32 32 d2Check d2Blk_0 d2Blk_32
theorem d2Mrg_0_64 : treeBlock 64 64 d2Check = true := @treeBlock_merge 64 32 32 d2Check d2Blk_64 d2Blk_96
theorem d2Mrg_1_0 : treeBlock 0 128 d2Check = true := @treeBlock_merge 0 64 64 d2Check d2Mrg_0_0 d2Mrg_0_64
theorem d2Mrg_2_0 : treeBlock 0 131 d2Check = true := @treeBlock_merge 0 128 3 d2Check d2Mrg_1_0 d2Blk_128
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 131 d2States d2Moves d2Links 0) d2Stock 7 = true := d2RootAll
theorem d2Known : Known d2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d2Autos _ _ _ d2Known _ d2Roots d2Mrg_2_0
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
def d2Fact : Bound := (d2Mask, d2Stock, 8, d2Goal)

def d3Mask : Word := 0x50505050505050505050505050505050
def d3Goal : Word := 0x50505040504050405000000000000000
def d3Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [35908, 292916, 555052, 817180, 1084422]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[60, 62, 116, 76, 86, 92, 102, 108, 70, 94, 110, 78, 84, 100, 44, 46, 52, 54, 68, 28, 30, 6, 12, 38], rfl⟩
def d3Sample : DagSample := (0x1a1d02c562a1701c4e2a1d0c87422130c866061303c3e170f86c3e2a1580c460e0f0583c1a0f08846, 18)
def d3Links : DagLinks := dagLookupLinks 0x119 0x389001f 3 1 11 2 1 3
def d3Data : Forest := fun i => decodeNode 1 12 0xc4903e i
def d3Tags := dagTraceTagged d3Mask 18 (dagTagBases d3Stock 0x3fe318d73bb1ee32f3945f1 0xbc218531ba16a10e3141d0 18) 5 d3Data
def d3States := dagTrace d3Mask d3Stock 5 d3Data
def d3MoveCert : List (DagMoveRecord 128) := []
def d3Moves := dagMoves d3MoveCert
theorem d3Autos : DagMovesOK d3Mask d3Goal 128 d3Moves := dagMovesOfCheck (by decide +kernel)
def d3Check := dagCheckNodeFast d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) 2 d3States d3Moves d3Links d3Sample d3Tags
def d3RootAt (token : Nat) : Bool :=
  let s := rootState d3Stock 5 token
  !dagAllowedRoot d3Witnesses s.2.1 || dagLocal d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) s ||
  dagRef 2 d3States d3Moves d3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3RootAll : treeBlock 0 32 d3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3Blk_0 : treeBlock 0 2 d3Check = true := by decide +kernel
theorem d3Roots : dagCheckRoots d3Mask d3Goal d3Chart (dagKnownCloses d3Goal d3Cuts) d3Witnesses (dagRef 2 d3States d3Moves d3Links 0) d3Stock 5 = true := d3RootAll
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

def d4Mask : Word := 0x550055005500550055005500550055
def d4Goal : Word := 0x550040004400400000000000000000
def d4Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [35908, 298050, 566338, 843856, 1084422]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[70, 82, 102, 112, 116, 114, 86, 118, 70, 82, 102, 112, 66, 80, 84, 98, 100, 50, 52, 54, 6, 68, 18, 22], rfl⟩
def d4Sample : DagSample := (0x13198c874321982c56311c8a85609148a874301c0c466281480c46281c08452211188846, 16)
def d4Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d4Data : Forest := fun i => decodeNode 1 2 0x0 i
def d4Tags := dagTraceTagged d4Mask 16 (dagTagBases d4Stock 0xffffe9c85facf553be77 0x6defe8c01728f5119a56 16) 4 d4Data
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
def d5Goal : Word := 0x55005500550050005500000000000000
def d5Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [301128, 553000, 815128, 1087500]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[56, 58, 60, 62, 76, 78, 88, 90, 104, 106, 92, 94, 72, 74, 28, 30, 40, 42, 44, 46, 24, 26, 12, 14], rfl⟩
def d5Sample : DagSample := (0x584c241a090580d1683c3e170f830580e0f0583c07138343a150e8944e061303038140e0904c, 17)
def d5Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d5Data : Forest := fun i => decodeNode 1 6 0x3c i
def d5Tags := dagTraceTagged d5Mask 17 (dagTagBases d5Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d5Data
def d5States := dagTrace d5Mask d5Stock 4 d5Data
def d5MoveCert : List (DagMoveRecord 128) := []
def d5Moves := dagMoves d5MoveCert
theorem d5Autos : DagMovesOK d5Mask d5Goal 128 d5Moves := dagMovesOfCheck (by decide +kernel)
def d5Check := dagCheckNodeFast d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) 1 d5States d5Moves d5Links d5Sample d5Tags
def d5RootAt (token : Nat) : Bool :=
  let s := rootState d5Stock 4 token
  !dagAllowedRoot d5Witnesses s.2.1 || dagLocal d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) s ||
  dagRef 1 d5States d5Moves d5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5RootAll : treeBlock 0 32 d5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Blk_0 : treeBlock 0 1 d5Check = true := by decide +kernel
theorem d5Roots : dagCheckRoots d5Mask d5Goal d5Chart (dagKnownCloses d5Goal d5Cuts) d5Witnesses (dagRef 1 d5States d5Moves d5Links 0) d5Stock 4 = true := d5RootAll
theorem d5Known : Known d5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5Lower : Lower d5Mask d5Stock d5Goal 5 := by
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
def d5Fact : Bound := (d5Mask, d5Stock, 5, d5Goal)

def d6Mask : Word := 0x5555000055550000555500005555
def d6Goal : Word := 0x5540000050400000000000000000
def d6Stock : List Word := [0x4444000044440000444400004444, 0x5050000050500000505000005050, 0x5500000055000000550000005500, 0x5555000000000000555500000000, 0x5555000055550000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [35908, 298050, 563268, 839752, 1084422]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[70, 76, 102, 104, 106, 78, 108, 110, 70, 76, 102, 104, 68, 72, 74, 98, 100, 42, 44, 46, 66, 6, 12, 14], rfl⟩
def d6Sample : DagSample := (0x13198c86c311981c4e311a8944e06130946a301a0904c321980c46241a0884c211188846, 16)
def d6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d6Data : Forest := fun i => decodeNode 1 2 0x0 i
def d6Tags := dagTraceTagged d6Mask 16 (dagTagBases d6Stock 0xffffe9a85fccf677bd33 0x6defe8a01748d235bd12 16) 4 d6Data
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
def d7Goal : Word := 0x55550000554400005500000000000000
def d7Stock : List Word := [0x44440000444400004444000044440000, 0x50500000505000005050000050500000, 0x55000000550000005500000055000000, 0x55550000000000005555000000000000, 0x55550000555500000000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [42064, 553008, 815128, 1090578]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[56, 58, 60, 62, 82, 86, 88, 92, 112, 116, 90, 114, 80, 84, 28, 30, 48, 50, 52, 54, 24, 26, 18, 22], rfl⟩
def d7Sample : DagSample := (0x6452281c0a0580d1683c3e1b0f830580e0f0683c0b158343a190e8a856091483038180e0a052, 17)
def d7Links : DagLinks := dagLookupLinks 0x9 0x1d 2 1 5 1 1 3
def d7Data : Forest := fun i => decodeNode 1 6 0x3a i
def d7Tags := dagTraceTagged d7Mask 17 (dagTagBases d7Stock 0x1e4994db31fd98372138f9 0xc01184910d910372138e8 17) 4 d7Data
def d7States := dagTrace d7Mask d7Stock 4 d7Data
def d7MoveCert : List (DagMoveRecord 128) := []
def d7Moves := dagMoves d7MoveCert
theorem d7Autos : DagMovesOK d7Mask d7Goal 128 d7Moves := dagMovesOfCheck (by decide +kernel)
def d7Check := dagCheckNodeFast d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) 1 d7States d7Moves d7Links d7Sample d7Tags
def d7RootAt (token : Nat) : Bool :=
  let s := rootState d7Stock 4 token
  !dagAllowedRoot d7Witnesses s.2.1 || dagLocal d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) s ||
  dagRef 1 d7States d7Moves d7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7RootAll : treeBlock 0 32 d7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Blk_0 : treeBlock 0 1 d7Check = true := by decide +kernel
theorem d7Roots : dagCheckRoots d7Mask d7Goal d7Chart (dagKnownCloses d7Goal d7Cuts) d7Witnesses (dagRef 1 d7States d7Moves d7Links 0) d7Stock 4 = true := d7RootAll
theorem d7Known : Known d7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7Lower : Lower d7Mask d7Stock d7Goal 5 := by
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
def d7Fact : Bound := (d7Mask, d7Stock, 5, d7Goal)

def d8Mask : Word := 0x55555555000000005555555500000000
def d8Goal : Word := 0x55555540000000005500000000000000
def d8Stock : List Word := [0x44444444000000004444444400000000, 0x50505050000000005050505000000000, 0x55005500000000005500550000000000, 0x55550000000000005555000000000000, 0x55555555000000000000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [52324, 314466, 553008, 815144, 1100838]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[102, 58, 60, 62, 56, 104, 106, 108, 112, 114, 116, 110, 98, 100, 44, 46, 48, 50, 52, 54, 96, 40, 42, 38], rfl⟩
def d8Sample : DagSample := (0xc4701b198c068161b05c3e1b0f8546a160f0683c141a0543a190e84c66140e0603831198c866, 17)
def d8Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d8Data : Forest := fun i => decodeNode 1 6 0x67e i
def d8Tags := dagTraceTagged d8Mask 17 (dagTagBases d8Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d8Data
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

def d9Mask : Word := 0x55555555555555550000000000000000
def d9Goal : Word := 0x55555540554450400000000000000000
def d9Stock : List Word := [0x44444444444444440000000000000000, 0x50505050505050500000000000000000, 0x55005500550055000000000000000000, 0x55550000555500000000000000000000, 0x55555555000000000000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [35908, 298050, 563268, 828482, 1101896]
def d9Cuts : List Bound := []
def d9Chart : Option RowChart := some ⟨[70, 76, 82, 88, 102, 104, 106, 112, 116, 78, 90, 108, 72, 74, 80, 84, 98, 100, 96, 66, 68, 64, 72, 74], rfl⟩
def d9Sample : DagSample := (0x321c0c4682a1d0c070301a0c46632198a07025168a85c25138a856251a8905828160904c28148906821148884c211188846, 22)
def d9Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d9Data : Forest := fun i => decodeNode 1 6 0x3e i
def d9Tags := dagTraceTagged d9Mask 22 (dagTagBases d9Stock 0x3fc210b1d6a123bd426711c1ae2b 0x37800021528002b50a2501512a0a 22) 5 d9Data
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

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555540554450405500000000000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [35908, 298050, 553008, 815144, 1077272, 1346566]
def c0Cuts : List Bound := [d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact, d6Fact, d7Fact, d8Fact, d9Fact]
def c0Chart : Option RowChart := some ⟨[56, 58, 60, 62, 70, 76, 82, 88, 102, 104, 106, 112, 72, 74, 80, 84, 98, 100, 44, 46, 48, 50, 52, 54], rfl⟩
def c0Sample : DagSample := (0x91483c3e170f86c3e31198c86607138383c160f0683c25138a85606130343a150e8643a24130a052031183038140e06038211188846, 24)
def c0Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c0Data : Forest := fun i => decodeNode 1 2 0x0 i
def c0Tags := dagTraceTagged c0Mask 24 (dagTagBases c0Stock 0x8e38e37dc71cf1d75c73ef9c7ff8a3fe3763 0xc30c33cc30cd1555463ae9877d821fa2722 24) 8 c0Data
def c0States := dagTrace c0Mask c0Stock 8 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNodeFast c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 0 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 8 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 0 c0States c0Moves c0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootAll : treeBlock 0 64 c0RootAt = true := by decide +kernel
theorem c0Blk_0 : treeBlock 0 0 c0Check = true := rfl
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 0 c0States c0Moves c0Links 0) c0Stock 8 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d9Lower) d8Lower) d7Lower) d6Lower) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 9 := by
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
  · simp only [c0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 9, c0Goal)

def d10Mask : Word := 0x22222222222222222222222222222222
def d10Goal : Word := 0x22222222220020002200000000000000
def d10Stock : List Word := [0x20202020202020202020202020202020, 0x22002200220022002200220022002200, 0x22220000222200002222000022220000, 0x22222222000000002222222200000000, 0x22222222222222220000000000000000]
def d10Witnesses := unpackWitnesses d10Stock [39497, 291377, 553513, 815641, 1088013]
def d10Cuts : List Bound := []
def d10Chart : Option RowChart := some ⟨[57, 61, 77, 89, 93, 97, 101, 105, 113, 117, 109, 121, 73, 29, 41, 45, 49, 53, 69, 25, 81, 85, 33, 37], rfl⟩
def d10Sample : DagSample := (0x109848a65289643a5d2098492592293432590e8f45a3d1a8f41a4d0c8e45239188e4924d, 16)
def d10Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x70062c061a038c018598c2b0e132588620398c98c50a064402a180f080382010001f 9 4 12 4 1 6
def d10Data : Forest := fun i => decodeNode 4 16 0xce01c601843183c38192c1620131913141032102a101e100e1008101f0 i
def d10Tags := dagTraceTagged d10Mask 16 (dagTagBases d10Stock 0xff11c8ee35ee37ff52f1 0x6e01806631aa15dd52f0 16) 6 d10Data
def d10States := dagTrace d10Mask d10Stock 6 d10Data
def d10MoveCert : List (DagMoveRecord 128) := []
def d10Moves := dagMoves d10MoveCert
theorem d10Autos : DagMovesOK d10Mask d10Goal 128 d10Moves := dagMovesOfCheck (by decide +kernel)
def d10Check := dagCheckNodeFast d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) 15 d10States d10Moves d10Links d10Sample d10Tags
def d10RootAt (token : Nat) : Bool :=
  let s := rootState d10Stock 6 token
  !dagAllowedRoot d10Witnesses s.2.1 || dagLocal d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) s ||
  dagRef 15 d10States d10Moves d10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10RootAll : treeBlock 0 32 d10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10Blk_0 : treeBlock 0 15 d10Check = true := by decide +kernel
theorem d10Roots : dagCheckRoots d10Mask d10Goal d10Chart (dagKnownCloses d10Goal d10Cuts) d10Witnesses (dagRef 15 d10States d10Moves d10Links 0) d10Stock 6 = true := d10RootAll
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

def d11Mask : Word := 0x88888888888888888888888888888888
def d11Goal : Word := 0x88888888888880808800000000000000
def d11Stock : List Word := [0x80808080808080808080808080808080, 0x88008800880088008800880088008800, 0x88880000888800008888000088880000, 0x88888888000000008888888800000000, 0x88888888888888880000000000000000]
def d11Witnesses := unpackWitnesses d11Stock [36419, 292403, 554539, 816667, 1084935]
def d11Cuts : List Bound := []
def d11Chart : Option RowChart := some ⟨[59, 63, 71, 79, 83, 91, 99, 107, 87, 103, 95, 111, 67, 75, 43, 47, 51, 55, 27, 31, 19, 23, 7, 15], rfl⟩
def d11Sample : DagSample := (0xb95c966b2596c26532198c86530793c3e3f178fc6e3f2593c0e470d8ec563b198ec8647, 16)
def d11Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d11Data : Forest := fun i => decodeNode 1 6 0x3e i
def d11Tags := dagTraceTagged d11Mask 16 (dagTagBases d11Stock 0xfe3149ceb5ce63ee83f1 0x6c2100c6914a63ac83d0 16) 5 d11Data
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

def d12Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def d12Goal : Word := 0xa0a0a0a0a0800000a00000000000000
def d12Stock : List Word := [0x8080808080808080808080808080808, 0xa000a000a000a000a000a000a000a00, 0xa0a00000a0a00000a0a00000a0a0000, 0xa0a0a0a000000000a0a0a0a00000000, 0xa0a0a0a0a0a0a0a0000000000000000]
def d12Witnesses := unpackWitnesses d12Stock [42577, 291377, 553513, 815641, 1091091]
def d12Cuts : List Bound := []
def d12Chart : Option RowChart := some ⟨[57, 59, 83, 89, 91, 97, 99, 105, 107, 113, 115, 121, 81, 27, 41, 43, 49, 51, 67, 73, 75, 25, 33, 35], rfl⟩
def d12Sample : DagSample := (0x10984866324964365b2098486532896432590d8ec563b198ec26530c8e45239188e4a253, 16)
def d12Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e170345a0c158ac03401 0x700630061a020c318598c2b0e132588620398d18c50a064402a180d080482010001f 9 4 12 4 1 6
def d12Data : Forest := fun i => decodeNode 4 16 0xce010631843183c38192c1620131a13141032102a101a10121008101f0 i
def d12Tags := dagTraceTagged d12Mask 16 (dagTagBases d12Stock 0xff11c8ee37ff33ee54f1 0x6e01806613bb31cc54f0 16) 6 d12Data
def d12States := dagTrace d12Mask d12Stock 6 d12Data
def d12MoveCert : List (DagMoveRecord 128) := []
def d12Moves := dagMoves d12MoveCert
theorem d12Autos : DagMovesOK d12Mask d12Goal 128 d12Moves := dagMovesOfCheck (by decide +kernel)
def d12Check := dagCheckNodeFast d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) 15 d12States d12Moves d12Links d12Sample d12Tags
def d12RootAt (token : Nat) : Bool :=
  let s := rootState d12Stock 6 token
  !dagAllowedRoot d12Witnesses s.2.1 || dagLocal d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) s ||
  dagRef 15 d12States d12Moves d12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12RootAll : treeBlock 0 32 d12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12Blk_0 : treeBlock 0 15 d12Check = true := by decide +kernel
theorem d12Roots : dagCheckRoots d12Mask d12Goal d12Chart (dagKnownCloses d12Goal d12Cuts) d12Witnesses (dagRef 15 d12States d12Moves d12Links 0) d12Stock 6 = true := d12RootAll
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

def d13Mask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def d13Goal : Word := 0xa0a0a0a0a080a080a000000000000000
def d13Stock : List Word := [0x80808080808080808080808080808080, 0xa000a000a000a000a000a000a000a000, 0xa0a00000a0a00000a0a00000a0a00000, 0xa0a0a0a000000000a0a0a0a000000000, 0xa0a0a0a0a0a0a0a00000000000000000]
def d13Witnesses := unpackWitnesses d13Stock [36421, 293429, 555565, 817693, 1084935]
def d13Cuts : List Bound := []
def d13Chart : Option RowChart := some ⟨[61, 63, 71, 77, 87, 93, 101, 117, 79, 103, 109, 111, 69, 85, 45, 47, 53, 55, 29, 31, 15, 23, 7, 13], rfl⟩
def d13Sample : DagSample := (0xb95caa752a9741e4f229948a4d069343e3f178fc6e3f2a95c0e470e8f45a3d1a8f48a47, 16)
def d13Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d13Data : Forest := fun i => decodeNode 1 6 0x3e i
def d13Tags := dagTraceTagged d13Mask 16 (dagTagBases d13Stock 0xfe3149cee1ee37ce91f1 0x6c2100c6e16a138c91d0 16) 5 d13Data
def d13States := dagTrace d13Mask d13Stock 5 d13Data
def d13MoveCert : List (DagMoveRecord 128) := []
def d13Moves := dagMoves d13MoveCert
theorem d13Autos : DagMovesOK d13Mask d13Goal 128 d13Moves := dagMovesOfCheck (by decide +kernel)
def d13Check := dagCheckNodeFast d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) 1 d13States d13Moves d13Links d13Sample d13Tags
def d13RootAt (token : Nat) : Bool :=
  let s := rootState d13Stock 5 token
  !dagAllowedRoot d13Witnesses s.2.1 || dagLocal d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) s ||
  dagRef 1 d13States d13Moves d13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13RootAll : treeBlock 0 32 d13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Blk_0 : treeBlock 0 1 d13Check = true := by decide +kernel
theorem d13Roots : dagCheckRoots d13Mask d13Goal d13Chart (dagKnownCloses d13Goal d13Cuts) d13Witnesses (dagRef 1 d13States d13Moves d13Links 0) d13Stock 5 = true := d13RootAll
theorem d13Known : Known d13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13Lower : Lower d13Mask d13Stock d13Goal 6 := by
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
def d13Fact : Bound := (d13Mask, d13Stock, 6, d13Goal)

def d14Mask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def d14Goal : Word := 0xaa00aa00aa00a000aa00000000000000
def d14Stock : List Word := [0x88008800880088008800880088008800, 0xa000a000a000a000a000a000a000a000, 0xaa000000aa000000aa000000aa000000, 0xaa00aa0000000000aa00aa0000000000, 0xaa00aa00aa00aa000000000000000000]
def d14Witnesses := unpackWitnesses d14Stock [301641, 553513, 815641, 1088013]
def d14Cuts : List Bound := []
def d14Chart : Option RowChart := some ⟨[57, 59, 61, 63, 77, 79, 89, 91, 105, 107, 93, 95, 73, 75, 29, 31, 41, 43, 45, 47, 25, 27, 13, 15], rfl⟩
def d14Sample : DagSample := (0x5a4d249a492590d96c3e3f178fc32590e8f45a3d0793c363b158ec964f069343239148e4924d, 17)
def d14Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d14Data : Forest := fun i => decodeNode 1 6 0x3c i
def d14Tags := dagTraceTagged d14Mask 17 (dagTagBases d14Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d14Data
def d14States := dagTrace d14Mask d14Stock 4 d14Data
def d14MoveCert : List (DagMoveRecord 128) := []
def d14Moves := dagMoves d14MoveCert
theorem d14Autos : DagMovesOK d14Mask d14Goal 128 d14Moves := dagMovesOfCheck (by decide +kernel)
def d14Check := dagCheckNodeFast d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) 1 d14States d14Moves d14Links d14Sample d14Tags
def d14RootAt (token : Nat) : Bool :=
  let s := rootState d14Stock 4 token
  !dagAllowedRoot d14Witnesses s.2.1 || dagLocal d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) s ||
  dagRef 1 d14States d14Moves d14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14RootAll : treeBlock 0 32 d14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14Blk_0 : treeBlock 0 1 d14Check = true := by decide +kernel
theorem d14Roots : dagCheckRoots d14Mask d14Goal d14Chart (dagKnownCloses d14Goal d14Cuts) d14Witnesses (dagRef 1 d14States d14Moves d14Links 0) d14Stock 4 = true := d14RootAll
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

def d15Mask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def d15Goal : Word := 0xaaaa0000aa880000aa00000000000000
def d15Stock : List Word := [0x88880000888800008888000088880000, 0xa0a00000a0a00000a0a00000a0a00000, 0xaa000000aa000000aa000000aa000000, 0xaaaa000000000000aaaa000000000000, 0xaaaa0000aaaa00000000000000000000]
def d15Witnesses := unpackWitnesses d15Stock [42577, 553521, 815641, 1091091]
def d15Cuts : List Bound := []
def d15Chart : Option RowChart := some ⟨[57, 59, 61, 63, 83, 87, 89, 93, 113, 117, 91, 115, 81, 85, 29, 31, 49, 51, 53, 55, 25, 27, 19, 23], rfl⟩
def d15Sample : DagSample := (0x6653289c4a2590d96c3e3f1b8fc32590e8f46a3d0b95c363b198ecaa570994c3239188e4a253, 17)
def d15Links : DagLinks := dagLookupLinks 0x9 0x1d 2 1 5 1 1 3
def d15Data : Forest := fun i => decodeNode 1 6 0x3a i
def d15Tags := dagTraceTagged d15Mask 17 (dagTagBases d15Stock 0x1e4994db31fd98372138f9 0xc01184910d910372138e8 17) 4 d15Data
def d15States := dagTrace d15Mask d15Stock 4 d15Data
def d15MoveCert : List (DagMoveRecord 128) := []
def d15Moves := dagMoves d15MoveCert
theorem d15Autos : DagMovesOK d15Mask d15Goal 128 d15Moves := dagMovesOfCheck (by decide +kernel)
def d15Check := dagCheckNodeFast d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) 1 d15States d15Moves d15Links d15Sample d15Tags
def d15RootAt (token : Nat) : Bool :=
  let s := rootState d15Stock 4 token
  !dagAllowedRoot d15Witnesses s.2.1 || dagLocal d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) s ||
  dagRef 1 d15States d15Moves d15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15RootAll : treeBlock 0 32 d15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Blk_0 : treeBlock 0 1 d15Check = true := by decide +kernel
theorem d15Roots : dagCheckRoots d15Mask d15Goal d15Chart (dagKnownCloses d15Goal d15Cuts) d15Witnesses (dagRef 1 d15States d15Moves d15Links 0) d15Stock 4 = true := d15RootAll
theorem d15Known : Known d15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15Lower : Lower d15Mask d15Stock d15Goal 5 := by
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
def d15Fact : Bound := (d15Mask, d15Stock, 5, d15Goal)

def c1Mask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c1Goal : Word := 0xaaaaaaaaaa88a080aa00000000000000
def c1Stock : List Word := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def c1Witnesses := unpackWitnesses c1Stock [36421, 298563, 553521, 815657, 1077785, 1347079]
def c1Cuts : List Bound := [d10Fact, d11Fact, d12Fact, d13Fact, d14Fact, d15Fact]
def c1Chart : Option RowChart := some ⟨[57, 59, 61, 63, 71, 77, 83, 89, 87, 79, 91, 93, 67, 69, 73, 75, 81, 85, 45, 47, 49, 51, 53, 55], rfl⟩
def c1Sample : DagSample := (0x994c3e3f178fc6e3f0793c3a3d168f46a3d2593caa5706934363b158ec663b24934a2530391c3239148e462392191c8a47, 22)
def c1Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c1Data : Forest := fun i => decodeNode 1 2 0x0 i
def c1Tags := dagTraceTagged c1Mask 22 (dagTagBases c1Stock 0x88e38ddc71cf75d71fef9c7fe28fe3763 0xc30ccc30cd55551bae987f6087e2722 22) 7 c1Data
def c1States := dagTrace c1Mask c1Stock 7 c1Data
def c1MoveCert : List (DagMoveRecord 128) := []
def c1Moves := dagMoves c1MoveCert
theorem c1Autos : DagMovesOK c1Mask c1Goal 128 c1Moves := dagMovesOfCheck (by decide +kernel)
def c1Check := dagCheckNodeFast c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) 0 c1States c1Moves c1Links c1Sample c1Tags
def c1RootAt (token : Nat) : Bool :=
  let s := rootState c1Stock 7 token
  !dagAllowedRoot c1Witnesses s.2.1 || dagLocal c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) s ||
  dagRef 0 c1States c1Moves c1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootAll : treeBlock 0 64 c1RootAt = true := by decide +kernel
theorem c1Blk_0 : treeBlock 0 0 c1Check = true := rfl
theorem c1Roots : dagCheckRoots c1Mask c1Goal c1Chart (dagKnownCloses c1Goal c1Cuts) c1Witnesses (dagRef 0 c1States c1Moves c1Links 0) c1Stock 7 = true := c1RootAll
theorem c1Known : Known c1Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d15Lower) d14Lower) d13Lower) d12Lower) d11Lower) d10Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower c1Mask c1Stock c1Goal 8 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c1Fact : Bound := (c1Mask, c1Stock, 8, c1Goal)

def d16Mask : Word := 0x3030303030303030303030303030303
def d16Goal : Word := 0x3030302030000000300000000000000
def d16Stock : List Word := [0x2020202020202020202020202020202, 0x3000300030003000300030003000300, 0x3030000030300000303000003030000, 0x3030303000000000303030300000000, 0x3030303030303030000000000000000]
def d16Witnesses := unpackWitnesses d16Stock [49760, 290864, 553000, 815128, 1093656]
def d16Cuts : List Bound := []
def d16Chart : Option RowChart := some ⟨[56, 57, 88, 89, 97, 104, 112, 105, 113, 120, 121, 56, 96, 25, 40, 41, 48, 49, 72, 73, 80, 81, 24, 65], rfl⟩
def d16Sample : DagSample := (0x62612898452612498432580c8e05238181c0a070188e0c070301a05068241a092592896442612098490582816032590c8e45239188e430580c0e05038180e0c061, 29)
def d16Links : DagLinks := dagLookupLinks 0xb602d80b602d80b602d80b602d80b602d80b506d01b20ac80b202c41b006c00ae0ab80ae02b80ae02b80ae02b80ae02b80ae02b80ad06b40ad02b01ac02b00ac02b00ac02b00ac02b00ac02b00ac02b00ab06ac0aa06a80aa02a80a906a40a902a40a902a40a902a40a902a40a902a40a70a9c0a7029c0a7029c0a7029c0a7029c0a702981a602980a602980a602980a6028c3a302881a202880a202880a202880a202880a202880a00a5c993123c48d0a109810dfc27c0de827809bc96c0da82670d94263096c859094095001400482120048010084000d8a3600d802c28b002c008c90188001 0x1040188100c41192204c61012607f930403181fccc0fc0207d01c3b00e1f0070f60387a01c3c8081d8c70f0c60776243b0061d8c709a678750103761c18e4b0a2c40463321f1950d4c785662874011118041c24c0e6c787233c3881e1c3100840483d01e1a009114cc0de0206ec3831496141880986643c32a1998f0a8c50da022230083649e1accf0d4078583253480e1a30f0ce660660302b992994070706506400c31e1c18a4b09ec404b332221930c8c78526286100d118041824f0bec785e03c2b313174040b98785b6302d018155898b202054318178141624f8af2645663e2ab191518a06e0502d01c298080b0c70a401851c382849613d88094664433261b18f0a0c509c01a2300826e1c1324b096c404a3142101312407890024470082361c1164b088c404331421019104078800243f0081f61c0f64cc792583b6321d3130e5880706282f01d1b8068d80206b8703493319c960c988062664303261798f0b8c505a0342c00815e1c0aa4b052c4028314138190980984a03c240121180408b0e443870209370fc9987a4b43b2581c6370db198698ac32c4e186210bb10058cdc2a6661432b09993848c7c22636103150798a0380dc1a0660c0320581582809c1204c0801f0380f01806c0a0260401201807808024020100001f 14 6 12 8 1 8
def d16Data : Forest := fun i => decodeNode 7 19 0x649dcc63bb1871330e202194073100e5301c9e0390c0421b183062460638b80411808a263c42678840f10e20200103f87078044f49e1d33c3a07874070e61e1b330360606c070d00619c383125860034c49e1763c2e0785c040b61e156302a06054040a49f1293224c7c498c893141201024018470e08496106202001a430e06c960d6201a6283407868090d0081b8702a4b053100a314140642807850090a00815870224cc44960863210c4c21880418a0800d10010230e02c998592c0ac4014cc829930531e0a62814068280405c380525809880118a020320404c0807810090200805872070e00c9b819330325a064b00b1b8163302c560589c0b10816200266e04ccc0995813270263e04c6c098a813140206e040cc08190102b0204e04098080f8101e020360404c08090100f0201204020080f80 i
def d16Tags := dagTraceTagged d16Mask 29 (dagTagBases d16Stock 0x1f37ff11f7fcc7787f19ff8397cffde0079e1 0xa16ee01a378833e6e08ee8f838bb9fc879e0 29) 7 d16Data
def d16States := dagTrace d16Mask d16Stock 7 d16Data
def d16MoveCert : List (DagMoveRecord 128) := []
def d16Moves := dagMoves d16MoveCert
theorem d16Autos : DagMovesOK d16Mask d16Goal 128 d16Moves := dagMovesOfCheck (by decide +kernel)
def d16Check := dagCheckNodeFast d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) 131 d16States d16Moves d16Links d16Sample d16Tags
def d16RootAt (token : Nat) : Bool :=
  let s := rootState d16Stock 7 token
  !dagAllowedRoot d16Witnesses s.2.1 || dagLocal d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) s ||
  dagRef 131 d16States d16Moves d16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16RootAll : treeBlock 0 32 d16RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_0 : treeBlock 0 32 d16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_32 : treeBlock 32 32 d16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_64 : treeBlock 64 32 d16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_96 : treeBlock 96 32 d16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Blk_128 : treeBlock 128 3 d16Check = true := by decide +kernel
theorem d16Mrg_0_0 : treeBlock 0 64 d16Check = true := @treeBlock_merge 0 32 32 d16Check d16Blk_0 d16Blk_32
theorem d16Mrg_0_64 : treeBlock 64 64 d16Check = true := @treeBlock_merge 64 32 32 d16Check d16Blk_64 d16Blk_96
theorem d16Mrg_1_0 : treeBlock 0 128 d16Check = true := @treeBlock_merge 0 64 64 d16Check d16Mrg_0_0 d16Mrg_0_64
theorem d16Mrg_2_0 : treeBlock 0 131 d16Check = true := @treeBlock_merge 0 128 3 d16Check d16Mrg_1_0 d16Blk_128
theorem d16Roots : dagCheckRoots d16Mask d16Goal d16Chart (dagKnownCloses d16Goal d16Cuts) d16Witnesses (dagRef 131 d16States d16Moves d16Links 0) d16Stock 7 = true := d16RootAll
theorem d16Known : Known d16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16Lower : Lower d16Mask d16Stock d16Goal 8 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ d16Autos _ _ _ d16Known _ d16Roots d16Mrg_2_0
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
def d16Fact : Bound := (d16Mask, d16Stock, 8, d16Goal)

def d17Mask : Word := 0x30303030303030303030303030303030
def d17Goal : Word := 0x30303020300030003000000000000000
def d17Stock : List Word := [0x20202020202020202020202020202020, 0x30003000300030003000300030003000, 0x30300000303000003030000030300000, 0x30303030000000003030303000000000, 0x30303030303030300000000000000000]
def d17Witnesses := unpackWitnesses d17Stock [51812, 292916, 555052, 817180, 1087500]
def d17Cuts : List Bound := []
def d17Chart : Option RowChart := some ⟨[60, 61, 101, 116, 92, 93, 76, 108, 77, 117, 109, 124, 100, 29, 44, 45, 52, 53, 69, 84, 85, 28, 13, 37], rfl⟩
def d17Sample : DagSample := (0x1a1d04a650e974a87422934385c22994c874221301a4d0e8f45a3d1a8f4184c0e0f0583c1a0f0c865, 18)
def d17Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1c2e07034582b1582c03401 0x718c30091a038c6245b122b0e1325886263b1018c50a0644026180f080482010001f 9 4 12 4 1 6
def d17Data : Forest := fun i => decodeNode 4 16 0x318e01c662456244c38192c16261620131410321026101e10121008101f0 i
def d17Tags := dagTraceTagged d17Mask 18 (dagTagBases d17Stock 0x3ff11d33bed4ee2cff9a9e1 0x6e01c119ed0aa24771a9e0 18) 6 d17Data
def d17States := dagTrace d17Mask d17Stock 6 d17Data
def d17MoveCert : List (DagMoveRecord 128) := []
def d17Moves := dagMoves d17MoveCert
theorem d17Autos : DagMovesOK d17Mask d17Goal 128 d17Moves := dagMovesOfCheck (by decide +kernel)
def d17Check := dagCheckNodeFast d17Mask d17Goal d17Chart (dagKnownCloses d17Goal d17Cuts) 15 d17States d17Moves d17Links d17Sample d17Tags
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
def d17Fact : Bound := (d17Mask, d17Stock, 7, d17Goal)

def d18Mask : Word := 0x33003300330033003300330033003300
def d18Goal : Word := 0x33003300330030003300000000000000
def d18Stock : List Word := [0x22002200220022002200220022002200, 0x30003000300030003000300030003000, 0x33000000330000003300000033000000, 0x33003300000000003300330000000000, 0x33003300330033000000000000000000]
def d18Witnesses := unpackWitnesses d18Stock [301128, 553000, 815128, 1087500]
def d18Cuts : List Bound := []
def d18Chart : Option RowChart := some ⟨[56, 57, 60, 61, 76, 77, 88, 89, 104, 105, 92, 93, 72, 73, 28, 29, 40, 41, 44, 45, 24, 25, 12, 13], rfl⟩
def d18Sample : DagSample := (0x584c241a090580c9643a3d168f430580e0f0583c069343239148e4924d061303038140e0904c, 17)
def d18Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d18Data : Forest := fun i => decodeNode 1 6 0x3c i
def d18Tags := dagTraceTagged d18Mask 17 (dagTagBases d18Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d18Data
def d18States := dagTrace d18Mask d18Stock 4 d18Data
def d18MoveCert : List (DagMoveRecord 128) := []
def d18Moves := dagMoves d18MoveCert
theorem d18Autos : DagMovesOK d18Mask d18Goal 128 d18Moves := dagMovesOfCheck (by decide +kernel)
def d18Check := dagCheckNodeFast d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) 1 d18States d18Moves d18Links d18Sample d18Tags
def d18RootAt (token : Nat) : Bool :=
  let s := rootState d18Stock 4 token
  !dagAllowedRoot d18Witnesses s.2.1 || dagLocal d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) s ||
  dagRef 1 d18States d18Moves d18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18RootAll : treeBlock 0 32 d18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Blk_0 : treeBlock 0 1 d18Check = true := by decide +kernel
theorem d18Roots : dagCheckRoots d18Mask d18Goal d18Chart (dagKnownCloses d18Goal d18Cuts) d18Witnesses (dagRef 1 d18States d18Moves d18Links 0) d18Stock 4 = true := d18RootAll
theorem d18Known : Known d18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18Lower : Lower d18Mask d18Stock d18Goal 5 := by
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
def d18Fact : Bound := (d18Mask, d18Stock, 5, d18Goal)

def d19Mask : Word := 0x3333000033330000333300003333
def d19Goal : Word := 0x3322000030000000000000000000
def d19Stock : List Word := [0x2222000022220000222200002222, 0x3030000030300000303000003030, 0x3300000033000000330000003300, 0x3333000000000000333300000000, 0x3333000033330000000000000000]
def d19Witnesses := unpackWitnesses d19Stock [49760, 301128, 563268, 836161, 1087500]
def d19Cuts : List Bound := []
def d19Chart : Option RowChart := some ⟨[76, 77, 97, 101, 104, 105, 108, 109, 76, 77, 97, 101, 69, 72, 73, 96, 100, 41, 44, 45, 65, 68, 12, 13], rfl⟩
def d19Sample : DagSample := (0x129949269321b04261241a0c068069348a6522934924d32194184c20984884c24130c061, 16)
def d19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d19Data : Forest := fun i => decodeNode 1 2 0x0 i
def d19Tags := dagTraceTagged d19Mask 16 (dagTagBases d19Stock 0xfffffd296ed6a3f6d3e9 0x6defb4214a52a3b4d3c8 16) 4 d19Data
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

def d20Mask : Word := 0x33333333000000003333333300000000
def d20Goal : Word := 0x33333322000000003300000000000000
def d20Stock : List Word := [0x22222222000000002222222200000000, 0x30303030000000003030303000000000, 0x33003300000000003300330000000000, 0x33330000000000003333000000000000, 0x33333333000000000000000000000000]
def d20Witnesses := unpackWitnesses d20Stock [49760, 553008, 815144, 1098273]
def d20Cuts : List Bound := []
def d20Chart : Option RowChart := some ⟨[56, 57, 60, 61, 97, 101, 104, 108, 112, 116, 105, 113, 96, 100, 44, 45, 48, 49, 52, 53, 40, 41, 33, 37], rfl⟩
def d20Sample : DagSample := (0x6261301c0c068149a45a3d1a8f45068160f0683c129945239188e4c865109845038180e0c061, 17)
def d20Links : DagLinks := dagLookupLinks 0x9 0x1d 2 1 5 1 1 3
def d20Data : Forest := fun i => decodeNode 1 6 0x3a i
def d20Tags := dagTraceTagged d20Mask 17 (dagTagBases d20Stock 0x1e4994db31fd98372138f9 0xc01184910d910372138e8 17) 4 d20Data
def d20States := dagTrace d20Mask d20Stock 4 d20Data
def d20MoveCert : List (DagMoveRecord 128) := []
def d20Moves := dagMoves d20MoveCert
theorem d20Autos : DagMovesOK d20Mask d20Goal 128 d20Moves := dagMovesOfCheck (by decide +kernel)
def d20Check := dagCheckNodeFast d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) 1 d20States d20Moves d20Links d20Sample d20Tags
def d20RootAt (token : Nat) : Bool :=
  let s := rootState d20Stock 4 token
  !dagAllowedRoot d20Witnesses s.2.1 || dagLocal d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) s ||
  dagRef 1 d20States d20Moves d20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20RootAll : treeBlock 0 32 d20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20Blk_0 : treeBlock 0 1 d20Check = true := by decide +kernel
theorem d20Roots : dagCheckRoots d20Mask d20Goal d20Chart (dagKnownCloses d20Goal d20Cuts) d20Witnesses (dagRef 1 d20States d20Moves d20Links 0) d20Stock 4 = true := d20RootAll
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

def d21Mask : Word := 0x33333333333333330000000000000000
def d21Goal : Word := 0x33333322330030000000000000000000
def d21Stock : List Word := [0x22222222222222220000000000000000, 0x30303030303030300000000000000000, 0x33003300330033000000000000000000, 0x33330000333300000000000000000000, 0x33333333000000000000000000000000]
def d21Witnesses := unpackWitnesses d21Stock [49760, 301128, 563268, 831560, 1098305]
def d21Cuts : List Bound := []
def d21Chart : Option RowChart := some ⟨[76, 77, 88, 89, 97, 101, 104, 112, 116, 105, 108, 93, 72, 73, 96, 100, 81, 84, 85, 69, 80, 68, 65, 64], rfl⟩
def d21Sample : DagSample := (0x249a4c874289649068301c0a05822994925922934924d32194826124160884c24130c061, 16)
def d21Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d21Data : Forest := fun i => decodeNode 1 6 0x3e i
def d21Tags := dagTraceTagged d21Mask 16 (dagTagBases d21Stock 0xda316d08b5ce42e6a3f1 0x48212400914a42a4a3d0 16) 5 d21Data
def d21States := dagTrace d21Mask d21Stock 5 d21Data
def d21MoveCert : List (DagMoveRecord 128) := []
def d21Moves := dagMoves d21MoveCert
theorem d21Autos : DagMovesOK d21Mask d21Goal 128 d21Moves := dagMovesOfCheck (by decide +kernel)
def d21Check := dagCheckNodeFast d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) 1 d21States d21Moves d21Links d21Sample d21Tags
def d21RootAt (token : Nat) : Bool :=
  let s := rootState d21Stock 5 token
  !dagAllowedRoot d21Witnesses s.2.1 || dagLocal d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) s ||
  dagRef 1 d21States d21Moves d21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21RootAll : treeBlock 0 32 d21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Blk_0 : treeBlock 0 1 d21Check = true := by decide +kernel
theorem d21Roots : dagCheckRoots d21Mask d21Goal d21Chart (dagKnownCloses d21Goal d21Cuts) d21Witnesses (dagRef 1 d21States d21Moves d21Links 0) d21Stock 5 = true := d21RootAll
theorem d21Known : Known d21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d21Lower : Lower d21Mask d21Stock d21Goal 6 := by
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
def d21Fact : Bound := (d21Mask, d21Stock, 6, d21Goal)

def c2Mask : Word := 0x33333333333333333333333333333333
def c2Goal : Word := 0x33333322330030003300000000000000
def c2Stock : List Word := [0x22222222222222222222222222222222, 0x30303030303030303030303030303030, 0x33003300330033003300330033003300, 0x33330000333300003333000033330000, 0x33333333000000003333333300000000, 0x33333333333333330000000000000000]
def c2Witnesses := unpackWitnesses c2Stock [49760, 301128, 553008, 815144, 1077272, 1349644]
def c2Cuts : List Bound := [d0Fact, d10Fact, d16Fact, d17Fact, d18Fact, d19Fact, d20Fact, d21Fact]
def c2Chart : Option RowChart := some ⟨[56, 57, 60, 61, 76, 77, 88, 89, 97, 101, 104, 112, 72, 73, 96, 100, 40, 41, 44, 45, 48, 49, 52, 53], rfl⟩
def c2Sample : DagSample := (0xc9643a3d168f46a3d0c160383c160f0683c069343239148e4623924934c865061303038140e0603824130c061, 20)
def c2Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c2Data : Forest := fun i => decodeNode 1 2 0x0 i
def c2Tags := dagTraceTagged c2Mask 20 (dagTagBases c2Stock 0x888e37775dff71cfffbe778e2f0fc1 0xc33334ddd514eeeba77860f0f80 20) 8 c2Data
def c2States := dagTrace c2Mask c2Stock 8 c2Data
def c2MoveCert : List (DagMoveRecord 128) := []
def c2Moves := dagMoves c2MoveCert
theorem c2Autos : DagMovesOK c2Mask c2Goal 128 c2Moves := dagMovesOfCheck (by decide +kernel)
def c2Check := dagCheckNodeFast c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) 0 c2States c2Moves c2Links c2Sample c2Tags
def c2RootAt (token : Nat) : Bool :=
  let s := rootState c2Stock 8 token
  !dagAllowedRoot c2Witnesses s.2.1 || dagLocal c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) s ||
  dagRef 0 c2States c2Moves c2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootAll : treeBlock 0 64 c2RootAt = true := by decide +kernel
theorem c2Blk_0 : treeBlock 0 0 c2Check = true := rfl
theorem c2Roots : dagCheckRoots c2Mask c2Goal c2Chart (dagKnownCloses c2Goal c2Cuts) c2Witnesses (dagRef 0 c2States c2Moves c2Links 0) c2Stock 8 = true := c2RootAll
theorem c2Known : Known c2Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d21Lower) d20Lower) d19Lower) d18Lower) d17Lower) d16Lower) d10Lower) d0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower c2Mask c2Stock c2Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c2Fact : Bound := (c2Mask, c2Stock, 9, c2Goal)

def d22Mask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def d22Goal : Word := 0xc0c0c080c0c00000c00000000000000
def d22Stock : List Word := [0x8080808080808080808080808080808, 0xc000c000c000c000c000c000c000c00, 0xc0c00000c0c00000c0c00000c0c0000, 0xc0c0c0c000000000c0c0c0c00000000, 0xc0c0c0c0c0c0c0c0000000000000000]
def d22Witnesses := unpackWitnesses d22Stock [50786, 291890, 554026, 816154, 1090578]
def d22Cuts : List Bound := []
def d22Chart : Option RowChart := some ⟨[58, 59, 99, 106, 90, 91, 82, 83, 107, 114, 115, 122, 98, 27, 42, 43, 50, 51, 67, 74, 75, 26, 19, 35], rfl⟩
def d22Sample : DagSample := (0x151a846630d96c946a2194c345a2198c8452311a826530d8ec563b198ec24520d0e8543a190e8c463, 18)
def d22Links : DagLinks := dagLookupLinks 0x803c5e0f0783c1e0e17034582c058ac03401 0x700c30091a020c32459922b0e132588620399318c50a0644026180f080482010001f 9 4 12 4 1 6
def d22Data : Forest := fun i => decodeNode 4 16 0x18e010632453243c38192c16201326131410321026101e10121008101f0 i
def d22Tags := dagTraceTagged d22Mask 18 (dagTagBases d22Stock 0x3ff11d2bbcb5feb4bb9a9e1 0x6e01c099c91bab4331a9e0 18) 6 d22Data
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

def d23Mask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def d23Goal : Word := 0xcc00cc00cc00c000cc00000000000000
def d23Stock : List Word := [0x88008800880088008800880088008800, 0xc000c000c000c000c000c000c000c000, 0xcc000000cc000000cc000000cc000000, 0xcc00cc0000000000cc00cc0000000000, 0xcc00cc00cc00cc000000000000000000]
def d23Witnesses := unpackWitnesses d23Stock [302154, 554026, 816154, 1088526]
def d23Cuts : List Bound := []
def d23Chart : Option RowChart := some ⟨[58, 59, 62, 63, 78, 79, 90, 91, 106, 107, 94, 95, 74, 75, 30, 31, 42, 43, 46, 47, 26, 27, 14, 15], rfl⟩
def d23Sample : DagSample := (0x5c4e251a8945a0d96c3e3f178fc345a0f0f85c3e0793c363b158ec964f07138343a150e8944e, 17)
def d23Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d23Data : Forest := fun i => decodeNode 1 6 0x3c i
def d23Tags := dagTraceTagged d23Mask 17 (dagTagBases d23Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d23Data
def d23States := dagTrace d23Mask d23Stock 4 d23Data
def d23MoveCert : List (DagMoveRecord 128) := []
def d23Moves := dagMoves d23MoveCert
theorem d23Autos : DagMovesOK d23Mask d23Goal 128 d23Moves := dagMovesOfCheck (by decide +kernel)
def d23Check := dagCheckNodeFast d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) 1 d23States d23Moves d23Links d23Sample d23Tags
def d23RootAt (token : Nat) : Bool :=
  let s := rootState d23Stock 4 token
  !dagAllowedRoot d23Witnesses s.2.1 || dagLocal d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) s ||
  dagRef 1 d23States d23Moves d23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23RootAll : treeBlock 0 32 d23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Blk_0 : treeBlock 0 1 d23Check = true := by decide +kernel
theorem d23Roots : dagCheckRoots d23Mask d23Goal d23Chart (dagKnownCloses d23Goal d23Cuts) d23Witnesses (dagRef 1 d23States d23Moves d23Links 0) d23Stock 4 = true := d23RootAll
theorem d23Known : Known d23Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d23Lower : Lower d23Mask d23Stock d23Goal 5 := by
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
def d23Fact : Bound := (d23Mask, d23Stock, 5, d23Goal)

def d24Mask : Word := 0xcccccccc00000000cccccccc00000000
def d24Goal : Word := 0xccccccc800000000cc00000000000000
def d24Stock : List Word := [0x88888888000000008888888800000000, 0xc0c0c0c000000000c0c0c0c000000000, 0xcc00cc0000000000cc00cc0000000000, 0xcccc000000000000cccc000000000000, 0xcccccccc000000000000000000000000]
def d24Witnesses := unpackWitnesses d24Stock [50786, 314466, 554034, 816170, 1099299]
def d24Cuts : List Bound := []
def d24Chart : Option RowChart := some ⟨[58, 59, 62, 63, 99, 102, 106, 114, 107, 110, 111, 103, 98, 43, 46, 47, 50, 51, 54, 55, 42, 35, 38, 39], rfl⟩
def d24Sample : DagSample := (0x6663311c8c46a151a85e3f1b8fc4e67170f86c3e13198563b198ec4663150e8643a31198c463, 17)
def d24Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def d24Data : Forest := fun i => decodeNode 1 6 0x87e i
def d24Tags := dagTraceTagged d24Mask 17 (dagTagBases d24Stock 0x1e4934db61edb03f051c71 0xc00384920c9203f011c70 17) 5 d24Data
def d24States := dagTrace d24Mask d24Stock 5 d24Data
def d24MoveCert : List (DagMoveRecord 128) := []
def d24Moves := dagMoves d24MoveCert
theorem d24Autos : DagMovesOK d24Mask d24Goal 128 d24Moves := dagMovesOfCheck (by decide +kernel)
def d24Check := dagCheckNodeFast d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) 2 d24States d24Moves d24Links d24Sample d24Tags
def d24RootAt (token : Nat) : Bool :=
  let s := rootState d24Stock 5 token
  !dagAllowedRoot d24Witnesses s.2.1 || dagLocal d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) s ||
  dagRef 2 d24States d24Moves d24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24RootAll : treeBlock 0 32 d24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Blk_0 : treeBlock 0 2 d24Check = true := by decide +kernel
theorem d24Roots : dagCheckRoots d24Mask d24Goal d24Chart (dagKnownCloses d24Goal d24Cuts) d24Witnesses (dagRef 2 d24States d24Moves d24Links 0) d24Stock 5 = true := d24RootAll
theorem d24Known : Known d24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24Lower : Lower d24Mask d24Stock d24Goal 6 := by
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
def d24Fact : Bound := (d24Mask, d24Stock, 6, d24Goal)

def c3Mask : Word := 0xcccccccccccccccccccccccccccccccc
def c3Goal : Word := 0xccccccc8ccccc0c0cc00000000000000
def c3Stock : List Word := [0x88888888888888888888888888888888, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccc0000cccc0000cccc0000cccc0000, 0xcccccccc00000000cccccccc00000000, 0xcccccccccccccccc0000000000000000]
def c3Witnesses := unpackWitnesses c3Stock [50786, 298050, 554034, 816170, 1078298, 1346566]
def c3Cuts : List Bound := [d1Fact, d11Fact, d22Fact, d23Fact, d24Fact]
def c3Chart : Option RowChart := some ⟨[58, 59, 62, 63, 99, 106, 78, 79, 82, 83, 90, 91, 98, 74, 75, 67, 42, 43, 46, 47, 50, 51, 54, 55], rfl⟩
def c3Sample : DagSample := (0x1e4f0f8fc5e3f1b8fc964f071383c3e170f86c3e251380e470d8ec563b198ec864703118343a150e8643a21118c463, 21)
def c3Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c3Data : Forest := fun i => decodeNode 1 2 0x0 i
def c3Tags := dagTraceTagged c3Mask 21 (dagTagBases c3Stock 0x2318c6e739d739ce7fee73ff8c5f07c1 0x210866318d5294a77ac63de841f07c0 21) 7 c3Data
def c3States := dagTrace c3Mask c3Stock 7 c3Data
def c3MoveCert : List (DagMoveRecord 128) := []
def c3Moves := dagMoves c3MoveCert
theorem c3Autos : DagMovesOK c3Mask c3Goal 128 c3Moves := dagMovesOfCheck (by decide +kernel)
def c3Check := dagCheckNodeFast c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) 0 c3States c3Moves c3Links c3Sample c3Tags
def c3RootAt (token : Nat) : Bool :=
  let s := rootState c3Stock 7 token
  !dagAllowedRoot c3Witnesses s.2.1 || dagLocal c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) s ||
  dagRef 0 c3States c3Moves c3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootAll : treeBlock 0 64 c3RootAt = true := by decide +kernel
theorem c3Blk_0 : treeBlock 0 0 c3Check = true := rfl
theorem c3Roots : dagCheckRoots c3Mask c3Goal c3Chart (dagKnownCloses c3Goal c3Cuts) c3Witnesses (dagRef 0 c3States c3Moves c3Links 0) c3Stock 7 = true := c3RootAll
theorem c3Known : Known c3Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d24Lower) d23Lower) d22Lower) d11Lower) d1Lower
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
  · simp only [c3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c3Fact : Bound := (c3Mask, c3Stock, 8, c3Goal)

def d25Mask : Word := 0xf000f000f000f000f000f000f000f
def d25Goal : Word := 0xf000a000c00000000000000000000
def d25Stock : List Word := [0xa000a000a000a000a000a000a000a, 0xc000c000c000c000c000c000c000c, 0xf0000000f0000000f0000000f0000, 0xf000f00000000000f000f00000000, 0xf000f000f000f0000000000000000]
def d25Witnesses := unpackWitnesses d25Stock [49760, 304208, 566338, 836161, 1090578]
def d25Cuts : List Bound := []
def d25Chart : Option RowChart := some ⟨[82, 83, 97, 99, 112, 113, 114, 115, 82, 83, 97, 99, 67, 80, 81, 96, 98, 49, 50, 51, 65, 66, 18, 19], rfl⟩
def d25Sample : DagSample := (0x1198ca271311c84261281c0c0700994c86632194ca2533118c245220984845228148c061, 16)
def d25Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d25Data : Forest := fun i => decodeNode 1 2 0x0 i
def d25Tags := dagTraceTagged d25Mask 16 (dagTagBases d25Stock 0xfffffd296ed6a3f6d3e9 0x6defb4214a52a3b4d3c8 16) 4 d25Data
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

def d26Mask : Word := 0xf0f00000f0f00000f0f00000f0f0000
def d26Goal : Word := 0xf0f00000f0c00000f00000000000000
def d26Stock : List Word := [0xa0a00000a0a00000a0a00000a0a0000, 0xc0c00000c0c00000c0c00000c0c0000, 0xf0000000f0000000f0000000f000000, 0xf0f0000000000000f0f000000000000, 0xf0f00000f0f00000000000000000000]
def d26Witnesses := unpackWitnesses d26Stock [304208, 553008, 815128, 1090578]
def d26Cuts : List Bound := []
def d26Chart : Option RowChart := some ⟨[56, 57, 58, 59, 82, 83, 88, 89, 112, 113, 90, 91, 80, 81, 26, 27, 48, 49, 50, 51, 24, 25, 18, 19], rfl⟩
def d26Sample : DagSample := (0x6452281c0a0580c964363b198ec30580d0e8643a0994c3239188e4a253091483038180e0a052, 17)
def d26Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d26Data : Forest := fun i => decodeNode 1 6 0x3c i
def d26Tags := dagTraceTagged d26Mask 17 (dagTagBases d26Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d26Data
def d26States := dagTrace d26Mask d26Stock 4 d26Data
def d26MoveCert : List (DagMoveRecord 128) := []
def d26Moves := dagMoves d26MoveCert
theorem d26Autos : DagMovesOK d26Mask d26Goal 128 d26Moves := dagMovesOfCheck (by decide +kernel)
def d26Check := dagCheckNodeFast d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) 1 d26States d26Moves d26Links d26Sample d26Tags
def d26RootAt (token : Nat) : Bool :=
  let s := rootState d26Stock 4 token
  !dagAllowedRoot d26Witnesses s.2.1 || dagLocal d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) s ||
  dagRef 1 d26States d26Moves d26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26RootAll : treeBlock 0 32 d26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26Blk_0 : treeBlock 0 1 d26Check = true := by decide +kernel
theorem d26Roots : dagCheckRoots d26Mask d26Goal d26Chart (dagKnownCloses d26Goal d26Cuts) d26Witnesses (dagRef 1 d26States d26Moves d26Links 0) d26Stock 4 = true := d26RootAll
theorem d26Known : Known d26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26Lower : Lower d26Mask d26Stock d26Goal 5 := by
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
def d26Fact : Bound := (d26Mask, d26Stock, 5, d26Goal)

def d27Mask : Word := 0xf0f0f0f000000000f0f0f0f00000000
def d27Goal : Word := 0xf0f0f0a000000000f00000000000000
def d27Stock : List Word := [0xa0a0a0a000000000a0a0a0a00000000, 0xc0c0c0c000000000c0c0c0c00000000, 0xf000f00000000000f000f0000000000, 0xf0f0000000000000f0f000000000000, 0xf0f0f0f000000000000000000000000]
def d27Witnesses := unpackWitnesses d27Stock [49760, 553008, 815144, 1098273]
def d27Cuts : List Bound := []
def d27Chart : Option RowChart := some ⟨[56, 57, 58, 59, 97, 99, 104, 106, 112, 114, 105, 113, 96, 98, 42, 43, 48, 49, 50, 51, 40, 41, 33, 35], rfl⟩
def d27Sample : DagSample := (0x6261301c0c068149a4563b198ec5068150e8643a1198c5239188e4c463109845038180e0c061, 17)
def d27Links : DagLinks := dagLookupLinks 0x9 0x1d 2 1 5 1 1 3
def d27Data : Forest := fun i => decodeNode 1 6 0x3a i
def d27Tags := dagTraceTagged d27Mask 17 (dagTagBases d27Stock 0x1e4994db31fd98372138f9 0xc01184910d910372138e8 17) 4 d27Data
def d27States := dagTrace d27Mask d27Stock 4 d27Data
def d27MoveCert : List (DagMoveRecord 128) := []
def d27Moves := dagMoves d27MoveCert
theorem d27Autos : DagMovesOK d27Mask d27Goal 128 d27Moves := dagMovesOfCheck (by decide +kernel)
def d27Check := dagCheckNodeFast d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) 1 d27States d27Moves d27Links d27Sample d27Tags
def d27RootAt (token : Nat) : Bool :=
  let s := rootState d27Stock 4 token
  !dagAllowedRoot d27Witnesses s.2.1 || dagLocal d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) s ||
  dagRef 1 d27States d27Moves d27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27RootAll : treeBlock 0 32 d27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27Blk_0 : treeBlock 0 1 d27Check = true := by decide +kernel
theorem d27Roots : dagCheckRoots d27Mask d27Goal d27Chart (dagKnownCloses d27Goal d27Cuts) d27Witnesses (dagRef 1 d27States d27Moves d27Links 0) d27Stock 4 = true := d27RootAll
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

def d28Mask : Word := 0xf0f0f0f0f0f0f0f0000000000000000
def d28Goal : Word := 0xf0f0f0a0f0c00000000000000000000
def d28Stock : List Word := [0xa0a0a0a0a0a0a0a0000000000000000, 0xc0c0c0c0c0c0c0c0000000000000000, 0xf000f000f000f000000000000000000, 0xf0f00000f0f00000000000000000000, 0xf0f0f0f000000000000000000000000]
def d28Witnesses := unpackWitnesses d28Stock [49760, 304208, 569424, 828482, 1098305]
def d28Cuts : List Bound := []
def d28Chart : Option RowChart := some ⟨[82, 83, 88, 89, 97, 99, 104, 106, 112, 105, 91, 107, 80, 81, 96, 98, 75, 67, 72, 73, 74, 66, 65, 64], rfl⟩
def d28Sample : DagSample := (0xc452249a49259311a8906824160c0682198c865328964a2533118c826121148a05828148c061, 17)
def d28Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d28Data : Forest := fun i => decodeNode 1 6 0x3e i
def d28Tags := dagTraceTagged d28Mask 17 (dagTagBases d28Stock 0xb631a4e73f21246d4c3f1 0x124210063360024650c3d0 17) 5 d28Data
def d28States := dagTrace d28Mask d28Stock 5 d28Data
def d28MoveCert : List (DagMoveRecord 128) := []
def d28Moves := dagMoves d28MoveCert
theorem d28Autos : DagMovesOK d28Mask d28Goal 128 d28Moves := dagMovesOfCheck (by decide +kernel)
def d28Check := dagCheckNodeFast d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) 1 d28States d28Moves d28Links d28Sample d28Tags
def d28RootAt (token : Nat) : Bool :=
  let s := rootState d28Stock 5 token
  !dagAllowedRoot d28Witnesses s.2.1 || dagLocal d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) s ||
  dagRef 1 d28States d28Moves d28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28RootAll : treeBlock 0 32 d28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28Blk_0 : treeBlock 0 1 d28Check = true := by decide +kernel
theorem d28Roots : dagCheckRoots d28Mask d28Goal d28Chart (dagKnownCloses d28Goal d28Cuts) d28Witnesses (dagRef 1 d28States d28Moves d28Links 0) d28Stock 5 = true := d28RootAll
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
def c4Goal : Word := 0xf0f0f0a0f0c00000f00000000000000
def c4Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def c4Witnesses := unpackWitnesses c4Stock [49760, 304208, 553008, 815144, 1077272, 1352722]
def c4Cuts : List Bound := [d2Fact, d12Fact, d16Fact, d22Fact, d25Fact, d26Fact, d27Fact, d28Fact]
def c4Chart : Option RowChart := some ⟨[56, 57, 58, 59, 82, 83, 88, 89, 97, 99, 104, 106, 80, 81, 96, 98, 40, 41, 42, 43, 48, 49, 50, 51], rfl⟩
def c4Sample : DagSample := (0xc964363b158ec663b0c160343a150e8643a0994c3239148e462392894cc463091483038140e0603828148c061, 20)
def c4Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c4Data : Forest := fun i => decodeNode 1 2 0x0 i
def c4Tags := dagTraceTagged c4Mask 20 (dagTagBases c4Stock 0x888e37775dfffbeff71c778e2f0fc1 0xc33334ddddb6ee61877860f0f80 20) 8 c4Data
def c4States := dagTrace c4Mask c4Stock 8 c4Data
def c4MoveCert : List (DagMoveRecord 128) := []
def c4Moves := dagMoves c4MoveCert
theorem c4Autos : DagMovesOK c4Mask c4Goal 128 c4Moves := dagMovesOfCheck (by decide +kernel)
def c4Check := dagCheckNodeFast c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) 0 c4States c4Moves c4Links c4Sample c4Tags
def c4RootAt (token : Nat) : Bool :=
  let s := rootState c4Stock 8 token
  !dagAllowedRoot c4Witnesses s.2.1 || dagLocal c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) s ||
  dagRef 0 c4States c4Moves c4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootAll : treeBlock 0 64 c4RootAt = true := by decide +kernel
theorem c4Blk_0 : treeBlock 0 0 c4Check = true := rfl
theorem c4Roots : dagCheckRoots c4Mask c4Goal c4Chart (dagKnownCloses c4Goal c4Cuts) c4Witnesses (dagRef 0 c4States c4Moves c4Links 0) c4Stock 8 = true := c4RootAll
theorem c4Known : Known c4Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d28Lower) d27Lower) d26Lower) d25Lower) d22Lower) d16Lower) d12Lower) d2Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower c4Mask c4Stock c4Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c4Fact : Bound := (c4Mask, c4Stock, 9, c4Goal)

def d29Mask : Word := 0xf0f00000f0f00000f0f00000f0f00000
def d29Goal : Word := 0xf0f00000f0c00000f000000000000000
def d29Stock : List Word := [0xa0a00000a0a00000a0a00000a0a00000, 0xc0c00000c0c00000c0c00000c0c00000, 0xf0000000f0000000f0000000f0000000, 0xf0f0000000000000f0f0000000000000, 0xf0f00000f0f000000000000000000000]
def d29Witnesses := unpackWitnesses d29Stock [306260, 555060, 817180, 1092630]
def d29Cuts : List Bound := []
def d29Chart : Option RowChart := some ⟨[60, 61, 62, 63, 86, 87, 92, 93, 116, 117, 94, 95, 84, 85, 30, 31, 52, 53, 54, 55, 28, 29, 22, 23], rfl⟩
def d29Sample : DagSample := (0x6c562a1d0a85c0e9743e3f1b8fc385c0f0f86c3e0b95c3a3d1a8f4aa570b158383c1a0f0a856, 17)
def d29Links : DagLinks := dagLookupLinks 0x9 0x1e 2 1 5 1 1 3
def d29Data : Forest := fun i => decodeNode 1 6 0x3c i
def d29Tags := dagTraceTagged d29Mask 17 (dagTagBases d29Stock 0x1e4994db31fd9a373238f0 0xc01184910d912371038f0 17) 4 d29Data
def d29States := dagTrace d29Mask d29Stock 4 d29Data
def d29MoveCert : List (DagMoveRecord 128) := []
def d29Moves := dagMoves d29MoveCert
theorem d29Autos : DagMovesOK d29Mask d29Goal 128 d29Moves := dagMovesOfCheck (by decide +kernel)
def d29Check := dagCheckNodeFast d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) 1 d29States d29Moves d29Links d29Sample d29Tags
def d29RootAt (token : Nat) : Bool :=
  let s := rootState d29Stock 4 token
  !dagAllowedRoot d29Witnesses s.2.1 || dagLocal d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) s ||
  dagRef 1 d29States d29Moves d29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29RootAll : treeBlock 0 32 d29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29Blk_0 : treeBlock 0 1 d29Check = true := by decide +kernel
theorem d29Roots : dagCheckRoots d29Mask d29Goal d29Chart (dagKnownCloses d29Goal d29Cuts) d29Witnesses (dagRef 1 d29States d29Moves d29Links 0) d29Stock 4 = true := d29RootAll
theorem d29Known : Known d29Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d29Lower : Lower d29Mask d29Stock d29Goal 5 := by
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
def d29Fact : Bound := (d29Mask, d29Stock, 5, d29Goal)

def d30Mask : Word := 0xf0f0f0f000000000f0f0f0f000000000
def d30Goal : Word := 0xf0f0f0e000000000f000000000000000
def d30Stock : List Word := [0xa0a0a0a000000000a0a0a0a000000000, 0xc0c0c0c000000000c0c0c0c000000000, 0xf000f00000000000f000f00000000000, 0xf0f0000000000000f0f0000000000000, 0xf0f0f0f0000000000000000000000000]
def d30Witnesses := unpackWitnesses d30Stock [51812, 314468, 555060, 817196, 1100325]
def d30Cuts : List Bound := []
def d30Chart : Option RowChart := some ⟨[60, 61, 62, 63, 101, 102, 108, 116, 109, 110, 111, 103, 100, 45, 46, 47, 52, 53, 54, 55, 44, 37, 38, 39], rfl⟩
def d30Sample : DagSample := (0x6a65321d0c86c161b05e3f1b8fc4e67170f86c3e131985a3d1a8f44a65160f0683c32198c865, 17)
def d30Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def d30Data : Forest := fun i => decodeNode 1 6 0x87e i
def d30Tags := dagTraceTagged d30Mask 17 (dagTagBases d30Stock 0x1e4934db61edb03f051c71 0xc00384920c9203f011c70 17) 5 d30Data
def d30States := dagTrace d30Mask d30Stock 5 d30Data
def d30MoveCert : List (DagMoveRecord 128) := []
def d30Moves := dagMoves d30MoveCert
theorem d30Autos : DagMovesOK d30Mask d30Goal 128 d30Moves := dagMovesOfCheck (by decide +kernel)
def d30Check := dagCheckNodeFast d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) 2 d30States d30Moves d30Links d30Sample d30Tags
def d30RootAt (token : Nat) : Bool :=
  let s := rootState d30Stock 5 token
  !dagAllowedRoot d30Witnesses s.2.1 || dagLocal d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) s ||
  dagRef 2 d30States d30Moves d30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30RootAll : treeBlock 0 32 d30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30Blk_0 : treeBlock 0 2 d30Check = true := by decide +kernel
theorem d30Roots : dagCheckRoots d30Mask d30Goal d30Chart (dagKnownCloses d30Goal d30Cuts) d30Witnesses (dagRef 2 d30States d30Moves d30Links 0) d30Stock 5 = true := d30RootAll
theorem d30Known : Known d30Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d30Lower : Lower d30Mask d30Stock d30Goal 6 := by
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
def d30Fact : Bound := (d30Mask, d30Stock, 6, d30Goal)

def c5Mask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def c5Goal : Word := 0xf0f0f0e0f0c0f0c0f000000000000000
def c5Stock : List Word := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 0xf000f000f000f000f000f000f000f000, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f0f0f000000000f0f0f0f000000000, 0xf0f0f0f0f0f0f0f00000000000000000]
def c5Witnesses := unpackWitnesses c5Stock [51812, 298052, 555060, 817196, 1079324, 1346566]
def c5Cuts : List Bound := [d3Fact, d13Fact, d17Fact, d29Fact, d30Fact]
def c5Chart : Option RowChart := some ⟨[60, 61, 62, 63, 101, 116, 76, 77, 86, 87, 92, 93, 100, 84, 85, 69, 44, 45, 46, 47, 52, 53, 54, 55], rfl⟩
def c5Sample : DagSample := (0x1a4d0f8fc5e3f1b8fcaa57061303c3e170f86c3e2a1580e470e8f45a3d1a8f48a4703118383c160f0683c22118c865, 21)
def c5Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c5Data : Forest := fun i => decodeNode 1 2 0x0 i
def c5Tags := dagTraceTagged c5Mask 21 (dagTagBases c5Stock 0x2318c6e739d7bdce7bce71ef8c5f07c1 0x210866318d5ad4a738c61ce841f07c0 21) 7 c5Data
def c5States := dagTrace c5Mask c5Stock 7 c5Data
def c5MoveCert : List (DagMoveRecord 128) := []
def c5Moves := dagMoves c5MoveCert
theorem c5Autos : DagMovesOK c5Mask c5Goal 128 c5Moves := dagMovesOfCheck (by decide +kernel)
def c5Check := dagCheckNodeFast c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) 0 c5States c5Moves c5Links c5Sample c5Tags
def c5RootAt (token : Nat) : Bool :=
  let s := rootState c5Stock 7 token
  !dagAllowedRoot c5Witnesses s.2.1 || dagLocal c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) s ||
  dagRef 0 c5States c5Moves c5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootAll : treeBlock 0 64 c5RootAt = true := by decide +kernel
theorem c5Blk_0 : treeBlock 0 0 c5Check = true := rfl
theorem c5Roots : dagCheckRoots c5Mask c5Goal c5Chart (dagKnownCloses c5Goal c5Cuts) c5Witnesses (dagRef 0 c5States c5Moves c5Links 0) c5Stock 7 = true := c5RootAll
theorem c5Known : Known c5Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d30Lower) d29Lower) d17Lower) d13Lower) d3Lower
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
  · simp only [c5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c5Fact : Bound := (c5Mask, c5Stock, 8, c5Goal)

def c6Mask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
def c6Goal : Word := 0xff00ea00cc00c00000000000000000
def c6Stock : List Word := [0xaa00aa00aa00aa00aa00aa00aa00aa, 0xcc00cc00cc00cc00cc00cc00cc00cc, 0xf000f000f000f000f000f000f000f0, 0xff000000ff000000ff000000ff0000, 0xff00ff0000000000ff00ff00000000, 0xff00ff00ff00ff0000000000000000]
def c6Witnesses := unpackWitnesses c6Stock [49760, 298052, 560194, 828482, 1098305, 1346566]
def c6Cuts : List Bound := []
def c6Chart : Option RowChart := some ⟨[70, 71, 82, 83, 97, 99, 101, 102, 112, 116, 86, 113, 67, 98, 100, 80, 81, 84, 85, 96, 66, 69, 39, 48], rfl⟩
def c6Sample : DagSample := (0x994ca070311c8a253091488a65301c0c46628148c8650391c86632194c86472291cc46303118826121148844622118c061, 22)
def c6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c6Data : Forest := fun i => decodeNode 1 2 0x0 i
def c6Tags := dagTraceTagged c6Mask 22 (dagTagBases c6Stock 0xfffffd9d451fa8820159a6b9bfba51fd1 0x77df7c8d041d88000118a2a93db250f90 22) 5 c6Data
def c6States := dagTrace c6Mask c6Stock 5 c6Data
def c6MoveCert : List (DagMoveRecord 128) := []
def c6Moves := dagMoves c6MoveCert
theorem c6Autos : DagMovesOK c6Mask c6Goal 128 c6Moves := dagMovesOfCheck (by decide +kernel)
def c6Check := dagCheckNodeFast c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) 0 c6States c6Moves c6Links c6Sample c6Tags
def c6RootAt (token : Nat) : Bool :=
  let s := rootState c6Stock 5 token
  !dagAllowedRoot c6Witnesses s.2.1 || dagLocal c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) s ||
  dagRef 0 c6States c6Moves c6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootAll : treeBlock 0 64 c6RootAt = true := by decide +kernel
theorem c6Blk_0 : treeBlock 0 0 c6Check = true := rfl
theorem c6Roots : dagCheckRoots c6Mask c6Goal c6Chart (dagKnownCloses c6Goal c6Cuts) c6Witnesses (dagRef 0 c6States c6Moves c6Links 0) c6Stock 5 = true := c6RootAll
theorem c6Known : Known c6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower c6Mask c6Stock c6Goal 6 := by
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
  · intro b h; cases h
def c6Fact : Bound := (c6Mask, c6Stock, 6, c6Goal)

def c7Mask : Word := 0xffff0000ffff0000ffff0000ffff
def c7Goal : Word := 0xffea0000f0c00000000000000000
def c7Stock : List Word := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def c7Witnesses := unpackWitnesses c7Stock [49760, 298052, 560194, 825412, 1098305, 1346566]
def c7Cuts : List Bound := []
def c7Chart : Option RowChart := some ⟨[70, 71, 76, 77, 97, 99, 101, 102, 104, 106, 78, 105, 69, 98, 100, 72, 73, 74, 75, 96, 68, 67, 39, 40], rfl⟩
def c7Sample : DagSample := (0x69349068311a8924d061308a65301a0904c32198c8650391c86632293486472291cc46303118826122130844622118c061, 22)
def c7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def c7Data : Forest := fun i => decodeNode 1 2 0x0 i
def c7Tags := dagTraceTagged c7Mask 22 (dagTagBases c7Stock 0xfffffd9b451fb082277bae20b79a51fd1 0x77df7c8b041d9000233aaa20359250f90 22) 5 c7Data
def c7States := dagTrace c7Mask c7Stock 5 c7Data
def c7MoveCert : List (DagMoveRecord 128) := []
def c7Moves := dagMoves c7MoveCert
theorem c7Autos : DagMovesOK c7Mask c7Goal 128 c7Moves := dagMovesOfCheck (by decide +kernel)
def c7Check := dagCheckNodeFast c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) 0 c7States c7Moves c7Links c7Sample c7Tags
def c7RootAt (token : Nat) : Bool :=
  let s := rootState c7Stock 5 token
  !dagAllowedRoot c7Witnesses s.2.1 || dagLocal c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) s ||
  dagRef 0 c7States c7Moves c7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootAll : treeBlock 0 64 c7RootAt = true := by decide +kernel
theorem c7Blk_0 : treeBlock 0 0 c7Check = true := rfl
theorem c7Roots : dagCheckRoots c7Mask c7Goal c7Chart (dagKnownCloses c7Goal c7Cuts) c7Witnesses (dagRef 0 c7States c7Moves c7Links 0) c7Stock 5 = true := c7RootAll
theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower c7Mask c7Stock c7Goal 6 := by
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
def c7Fact : Bound := (c7Mask, c7Stock, 6, c7Goal)

def c8Mask : Word := 0xffffffff00000000ffffffff00000000
def c8Goal : Word := 0xffffffea00000000ff00000000000000
def c8Stock : List Word := [0xaaaaaaaa00000000aaaaaaaa00000000, 0xcccccccc00000000cccccccc00000000, 0xf0f0f0f000000000f0f0f0f000000000, 0xff00ff0000000000ff00ff0000000000, 0xffff000000000000ffff000000000000, 0xffffffff000000000000000000000000]
def c8Witnesses := unpackWitnesses c8Stock [49760, 314468, 576610, 815152, 1077288, 1360417]
def c8Cuts : List Bound := []
def c8Chart : Option RowChart := some ⟨[102, 57, 58, 59, 60, 61, 62, 63, 97, 99, 101, 56, 98, 100, 96, 43, 44, 45, 46, 47, 48, 49, 50, 51], rfl⟩
def c8Sample : DagSample := (0x181c05e391b8e456681b198c470301a05a391a8e44c66158ec663b12994543a190e8c8651198c5239188e4c463109845038180e0c46632198c061, 26)
def c8Links : DagLinks := dagLookupLinks 0xf03c0f03c0f03c0f03a2e83a0e83a0e8391e0771d8760d8351d0731cc330c0ee2b46c1ac6a1a46819c661946418c621846015e55250531448f207801 0x5c07168105804158105404148105004120284607138264807918124a07130104a031202846071101044041100c36c610b3040c90db183ecc0f3243a040e01036cc8d32a32c78a832260a8901e30048b8112c040ab18280a0980c240308b181e04083181e070763e1b8d8662a16cf8533612ca8431a0ec6433180a0f82036060a8101d02044003f 10 4 11 6 1 6
def c8Data : Forest := fun i => decodeNode 6 17 0x1ca008500422021081080083e041c04cb81058062a0a14038980c41981cc90d6605b2428081204086643b2a1d8f0e048702238101d8c0c0a06018280c118c06c602038163e071b038a8167c0b36059502c6816320b18041f020d81054081d0408820fc0 i
def c8Tags := dagTraceTagged c8Mask 26 (dagTagBases c8Stock 0x9e4999f96d99873b6660212406087691986e7e1 0x60111ea248885124441a724027c76911c6e3a0 26) 6 c8Data
def c8States := dagTrace c8Mask c8Stock 6 c8Data
def c8MoveCert : List (DagMoveRecord 128) := []
def c8Moves := dagMoves c8MoveCert
theorem c8Autos : DagMovesOK c8Mask c8Goal 128 c8Moves := dagMovesOfCheck (by decide +kernel)
def c8Check := dagCheckNodeFast c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) 47 c8States c8Moves c8Links c8Sample c8Tags
def c8RootAt (token : Nat) : Bool :=
  let s := rootState c8Stock 6 token
  !dagAllowedRoot c8Witnesses s.2.1 || dagLocal c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) s ||
  dagRef 47 c8States c8Moves c8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootAll : treeBlock 0 64 c8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_0 : treeBlock 0 32 c8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Blk_32 : treeBlock 32 15 c8Check = true := by decide +kernel
theorem c8Mrg_0_0 : treeBlock 0 47 c8Check = true := @treeBlock_merge 0 32 15 c8Check c8Blk_0 c8Blk_32
theorem c8Roots : dagCheckRoots c8Mask c8Goal c8Chart (dagKnownCloses c8Goal c8Cuts) c8Witnesses (dagRef 47 c8States c8Moves c8Links 0) c8Stock 6 = true := c8RootAll
theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower c8Mask c8Stock c8Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c8Autos _ _ _ c8Known _ c8Roots c8Mrg_0_0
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
def c8Fact : Bound := (c8Mask, c8Stock, 7, c8Goal)

def c9Mask : Word := 0xffffffffffffffff0000000000000000
def c9Goal : Word := 0xffffffeaffccf0c00000000000000000
def c9Stock : List Word := [0xaaaaaaaaaaaaaaaa0000000000000000, 0xcccccccccccccccc0000000000000000, 0xf0f0f0f0f0f0f0f00000000000000000, 0xff00ff00ff00ff000000000000000000, 0xffff0000ffff00000000000000000000, 0xffffffff000000000000000000000000]
def c9Witnesses := unpackWitnesses c9Stock [49760, 298052, 560194, 825412, 1090626, 1360449]
def c9Cuts : List Bound := []
def c9Chart : Option RowChart := some ⟨[70, 71, 76, 77, 82, 83, 88, 89, 97, 99, 101, 102, 98, 100, 72, 73, 74, 75, 80, 81, 84, 85, 96, 67], rfl⟩
def c9Sample : DagSample := (0xa07031148c870311a0906824964a25924934a25322994905828160904c28148c8652198c86532293486472291cc46320984845222130844622118c061, 27)
def c9Links : DagLinks := dagLookupLinks 0x50a1260c072c4681 0x3828301c3b28301c2e36232a183e1036082a003f 7 3 11 4 1 5
def c9Data : Forest := fun i => decodeNode 2 13 0x65181cb1b2ca907c83641520fc i
def c9Tags := dagTraceTagged c9Mask 27 (dagTagBases c9Stock 0x2e10c30f35a4101f384100294e390216eb03e1fe1 0x1c00820c14a0000d280004084a294006aa03e0fa0 27) 6 c9Data
def c9States := dagTrace c9Mask c9Stock 6 c9Data
def c9MoveCert : List (DagMoveRecord 128) := []
def c9Moves := dagMoves c9MoveCert
theorem c9Autos : DagMovesOK c9Mask c9Goal 128 c9Moves := dagMovesOfCheck (by decide +kernel)
def c9Check := dagCheckNodeFast c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) 8 c9States c9Moves c9Links c9Sample c9Tags
def c9RootAt (token : Nat) : Bool :=
  let s := rootState c9Stock 6 token
  !dagAllowedRoot c9Witnesses s.2.1 || dagLocal c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) s ||
  dagRef 8 c9States c9Moves c9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootAll : treeBlock 0 64 c9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Blk_0 : treeBlock 0 8 c9Check = true := by decide +kernel
theorem c9Roots : dagCheckRoots c9Mask c9Goal c9Chart (dagKnownCloses c9Goal c9Cuts) c9Witnesses (dagRef 8 c9States c9Moves c9Links 0) c9Stock 6 = true := c9RootAll
theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower c9Mask c9Stock c9Goal 7 := by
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
def c9Fact : Bound := (c9Mask, c9Stock, 7, c9Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffeaffccf0c0ff00000000000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [49760, 298052, 560194, 815152, 1077288, 1339416, 1608710]
def f7Cuts : List Bound := [c0Fact, c1Fact, c2Fact, c3Fact, c4Fact, c5Fact, c6Fact, c7Fact, c8Fact, c9Fact]
def f7Chart : Option RowChart := some ⟨[56, 57, 58, 59, 60, 61, 62, 63, 70, 71, 76, 77, 98, 100, 72, 73, 74, 75, 80, 81, 84, 85, 96, 67], rfl⟩
def f7Sample : DagSample := (0xc868311c0c44625184a8610f0e03a380d148384c0f1189446178e06e38249a05a61289c06261141846074141a824531b1180452040e05c46021302038100e0a2652498c90520b91c92582498496522a134a258289841c4724184aa4c131182c4631148607007118c84c141a0905828160c070301a03058321c0c468241a08652168e0a0702293042610914882612213084522a130c4660e0e05838321981a4d0d8ec563b198ec924d2894c184c0d0e8543a190e8904c28148c8650391c3239148e462392191c8a473118c0c460c0e05038180e0844622118c061, 97)
def f7Links : DagLinks := dagLookupLinks 0x85c810b902172042e4085c810b902172042e4085c810b902172042e4085c810b806170042e0085c010b60a16a0c2d4085a810b4061660c2c81858830b102162042c40858810b102162042c40858810b006160042bc1857030ae0215c042b41856030ab06156042ac0855810ab02156042ac0855810ab021540c2a41854030a70614e0429c0853810a70214c0c2980853010a60214a0c2940852810a50214a042901852010a402148042900852010a402148042900851830a206144042880851010a1061400c2800850010a00213e0c27c084f8109f0213e0427c084f8109f0213e04278184e8309c061360c26c084d8109b021360426c084d8109a061320c264084c810980613004260084b830950a1261424818488308e0e1181422c184485089021100c214384203083061040c208084101081061000c1fc183f0307e020f8141e8283c83079020f2041e0183c01077060ec0c1d0283a01074020e8041d0083983073020e6041c8183901072020e4041c8083901072020e20c1c4083881071020e2041c0183801070020e0041c0083801070020e0041bc18378106f020de041bc08378106f020dc0c1b808370106d060d41c1a4183403068020ce0c198183301065060c80c188283101061060c00c17c182f8105d0a0b80c16c182d0305a020b20c15c282a85055020aa04150182983053020a60414c082903052020a404144182881051020a00c13c18268504d0209a0413408268104d0209a0413408268104c060980413008260104c020960c128182483048060900411c1823030460208a0c10838208304006080040fc181f8103e06078140ec181d8103b020740c0e8081d0103a02074040e8081c8303902072040e4081c8103902072040e4081c8103806070040e0081b830350a0680c0c82818830300605e0c0b428168102d0205a040b408168102c06054140a0281401028020500409c1813030250604a04094081203023060460408c0811030210604204084081081021020420408018100101e0a03814070080e0101c020360c06c080d03019060300c05c180b810170202e0405c080b030150602a04054080a810150202a04054080a810150202a04050180a010140202804050080a010140202804050080a010140202804050080a010140202804050080983013020260404c080903011060220404408078500f0201e0403818068300d0201a040340804890070a00a1400c280084fff09ffe03ff037fd04ff809ff003fd437fa80ff501fea03fd407fa80ff501fea03fd017f904ff009fde0bfbc07f702fee01fdc03fb417f602fec01fd803fb007f600fec01fd803fb007f582fea05fd403fa807f500fea01fd013f9827f282fe501fc80bf9007f200fe401fc803f9007f200fe401fc60bf8817f082fe005fc003f8007ef04fde01fbc03f7807ee82fdc05fb803f7007ee00fdc01fb803f7007ec08fd609fa813f4827e804fd001f9c13f2c37e484fc709f8e03f1037e200fc401f8803f1007e182fc301f840bf0417e002fbf05f7c0bef417dd06fba01f7403ee027db04fb409f660bec817d786fad09f580bea437d480fa60df4c03e9807d282fa501f441be7c37ce84f9d01f341be6417cc02f9705f203be4007c800f8f05f1a13e1877c108f8201f0403e0807be0cf7a09ef013dd827b986f7205ee20bdc017b782f6e05ed61bda037b382f6509ebc3bd7417ae02f590deb00bd6007ac00f5801eb003d6007ac00f5801eb003d5c17aa84f5309e983bd2827a500f4905e9203d1c27a284f4309e801bcf8279e04f3b05e740bce8079d00f3809e6e0bcd8179b00f3505e680bcd0079a00f310de600bcbc179780f2e05e5a0bcb0179600f2c01e5803cb0079600f2c01e5803cb0079582f2a05e5403ca8079482f2805e4e0bc90379182f2205e4403c88079082f2005e4003c78278f00f1c09e360bc60378b82f1701e2c0bc54178a80f1501e2613c48178882f1101e200bc3c178780f0f01e1e03c3c078780f0f01e1e03c38178700f0c09e1803c28278404f0705e0c0bc14178280f0501e0a03c0c278084eff09dfc0bbf0277e00efb05df213be0177c00ef801df003be0077c00ef705dec0bbd4177a02ef401de803bd0077a00ef401de803bd0077a00ef401de413bc417758ceea05dce1bb9c077302ee505dc80bb8c177180ee205dc20bb78376e82ed911dac1bb58076b00ed601dac03b58076a04ed10dda203b30576486ec805d9003b1c176206ec209d7c23af4175d84eb41dd6413ac4175880eb101d6203ac4075802eb001d6003abc175780eae05d5c03ab8075700ead05d5613aac075580eaa05d5013a98274f8ee9e05d3a0ba70174d04e9a01d320ba60174b82e9605d2c03a58074a82e9501d280ba48274900e9201d2013a38274604e8a09d0e1ba14274184e8205d020b9f8373f00e7e01cfa0b9f4073e80e7c05cf60b9e8173d00e7a01cee1b9d4273a02e7305ce6039c0373782e6e05cdc039b4173602e6b05cd6039ac073580e6a05cd4039a8073500e6a01cd4039a4173480e6805cce0b99c073380e6701cce0399c073380e6701cce0399c073206e6401cc803990073200e6209cbe1b978172f00e5d05cb223958372a82e5309c9a33930172486e4901c9203910572086e4101c800b8fc171f02e3d05c7a038f0171d82e3b01c76038ec071d02e3a01c74038e8071d00e3a01c74038e8071d00e3809c70038d8271a04e3305c640b8c4171802e3001c60038c0071704e2c09c560b8a4271384e2701c4c0b890271182e2301c440b884171002e1e09c381386c170a0ee110dc1e1382c470502e0905c1203820170382e0701c0c0b814170280e0501c0a03814070184e0205c0403808070100e0009bfe0b7fc06ff80dff01bfe037fc06ff80dff01bfe037fc06ff02dfe01bfa0b7f406fe80dfd01bfa037f406fe80dfd01bfa037f406fe02dfc01bf4137e806fd00dfa01bf4037e806fc04df609bec037d806fb00df505bea037c836f900df105bde137b816f682deb09bd6037ac06f502de905bd00b7a006f400de705bce0378c46ef88ddd09bb61376c06ed80ddb01bb40b76026eb82dd509ba61374c06e884dce0db961b72c06e406dc609b861b70036e000dbd0db76136ec06dd80dbb01b76036ec06dd80dbb01b76036ec06dd80dba05b74036e806dd00dba01b74036e806dd00dba01b74036e806dd00dba01b74036e806dc04db705b6e036dc06db80db701b6e036d816da04db209b64036c806d900db009b5e0b6bc06d780daf01b5e036bc06d780daf01b5e036b816d700dae01b5a0b6b406d680dad01b56136a036d400da801b4e0b69426d202da305b421368406d080da101b420368406d080da101b400b67c16cf02d9e01b3c0367026cd82d9b01b340b66806cb08d9211b201363826c700d8e01b1c0363416c680d8c05b141362806c404d850db041b60806c082d7f09afa135f406bd06d7809aea1b5c836b900d7009ada1b5b406b680d6d01ada035b406b680d6d01ada035b016b600d6c01ad8035b006b600d6a09ad01359826b300d6601aca0b59016b182d6301ac40b58416b002d6001ac00357c16ac0ed5609aaa0b55016aa00d5305aa60354c06a980d5301aa60354c06a980d5301aa01b54006a800d5001a9c1353416a680d4b09a940b52806a404d4609a861b50816a082d3e0da761b4ec069d80d3b01a76034ec069d80d3b01a76034ec069d80d3b01a76034ec069d80d3a05a74034e8069d00d3a01a74034e8069d00d3a01a74034e8069d00d3a01a74034e8069d00d3a01a74034e8069b86d3509a66134c0369800d2f05a5c0b4b4169488d2805a50034a0069400d2801a4e0b47c868f02d1e01a3813470068e00d1c01a360b468168c04d111da200b42c56828cd0405a060b408168082cff099f81b3e8267d00cfa019f4033e416790ecf2019d443394567280ce5019c02b36c566d02cd9059b203364066c80cd9019b203364066c02cd4119a023338266604ccb059940b324166384cc119982032f8365e04cbb05972132d8365a04cb10d9600b2c0065782caf0195c0b2b4165584caa05954032a8065500ca70d94e03298165204ca3059440b288065100ca20194403284165080ca10194203284065080ca10194203284065080c9f099381b264364b84c970192c0b254164a02c930591e2323c064780c8f0191c0b228464308c840990803208264082c7b198f01b1d8263a82c720d8e0131c0063782c6e058dc031b4163584c6b018d6031a8163500c6a018d4031a4163090c60058c00317c162e84c5a0d8b403168062c04c58018ae0b158162b00c56018a81313476240ac42198820b100161f82c3e0587a0b0ec261c06c360986c030d8061b00c350585c3b0b8061604c2b058540b0a8061500c222183a2b074060e80c18158262b048160900c12018240303c360780c0e0581a0b02c260502c09058100b020060400c080181003020060400c080180e0b01816008abfc157f21afe015f792bea157d012f9825f204bdd1d7b80af6c15e912bb28175a2aeac25d484ba7097403ae7825cd08b99057300ae6005cc00b980173002e5435ca02b930572212e4405c802b900171c12e3025c582b8a057120ae2405c480b89017100ae2005c400b870570e02e1c05c284b7b296f602de815bd00b7a016e832dd005b982b700d6d042da005b400b64116b842d6c15a912b49256882acfc559f80b3c0d67412cd4559a02b33056601acc005950cb270d64a12c90159104b22016420ac80158f82b1e0563c02c78058f00b1e0163c02c70258c86b160d62422c40258782b0c0d6160ac28158500b090560e12c0c458084afe0d5f812bc0c57782aed095d80abac157406ae6095cc02b94157280ae5015c80ab88256f86adf015bc0ab74156e02adb055b212b64056a88ad4055a802b50056a00ad4015a802b50056a00ad4015a21ab30556582acb0158a32afc655a94ab30955a32ab0155408aa80154a1aa8c255102aa00954002a6c554c84a990153202a64054a88a901551e0aa3c054390a7d294f2229e0153b04a75054ea029d405378ca6c0d4d8029ac153502a631d4c602988153082a61014b04a960052c00a58014b00295c152a84a520d4a20a944052802a4f0549e02934252506a49054900a920052304a430d4801a8f8251e82a3c05478028ec151b88a35094680a8c8251882a300545c128ac351502a280945002890451182a23014460288c051180a22054420a884051002a1e094361a868150d00a1a014320a85c250694a0d0141a02834050602a0c0141802818650300a02113fe1a7f424f8989f0053e0027bc14f6069e4213c02276084eb829d7013ae0273894e2929c0153762a6e424da0a9b4013621a6c014d7829ac0d354126a804d20c9a10d3400a67824cf0099e0133a0a67404ce8099c053360a66424cb069960132a0a65014c982992053240264804c900992013240264804c9009920131c2262454c40298801304325fc34bf8097e052fa0a5d874ba82975012da4258ca4af8895e052b81256c14ad8095a052b40256804ad0095a012ae1a54854a8829510129c1a53024a5829490928e1251c04a08c93b19262524bc24948c9280524822490048f8a91f0122c4a42cb480169000120002400047d0c8f4191dc323a06470108da191a4423480469008cb1d1940a3049460028bf0516a522d01459828b301166022a4a44f9489f0112a52254044a028930511a32204c438a086f090dc0a19c742d1a85a010b20a15c242b80857010aa12144442706841350782a0dc541b80837010603a0b04416008281104a1a0901411828182d02e0a050340886811010163201c44010a7fe10fe461fa883f1107da20fb401f6023eb047d504faa01f4c23e8067ce08f9c01f3413e6807cd00f9a01f1c63e3807c01cf7629eec03dc067b800f6239ebc23d7807af00f5429ea803d5007aa00f5401ea803d50079e30f1c81e3023c5827841ceee69dd033b88676f08eda11db403b58476908ed201d9443b20276208ec209d8403b08075f08eb819d3cd3a58874614e8229d0403a08073a1ce6e19cd813990873104e6201cb443968072a0ce5209ca0138e9671c04e3219c5c23890a71104e2009c3433850670a00e0831c00437e086f030dd629b8c836d906d320da409b480367866ca14d9209b240363846c604d7a49af0135d826af30d5c09aa06352086a400d4609a881351006a200d3c21a78034e8269c04d2451a3c33478068f00d1a11a3013460068b04d1019a1c13438068604d0619a0813400468000d00019f0433e006790ccf0099d823388a66c14ccc3199803320466208cc209984032f8465d08cba01970132d8265a04cb01195433298465300ca40994803290065200ca40194803290064c18c980191473208864100c7c198f8031b8e63508c6a018d403180a62e08c5c018b803168262b08c52118a403148062900c52018a40314806221cc324984873029a5fd20be849765b2e7165cb0cb8a316f482d5a45a41cb3a3965482c39c58118ae8695a4b2b18c55928aa63153072a19253c1ca5e6949c828f1251620a1071408627a9a4eb289ca31329b25f964bc0c96c312b8824e244912c91631210723e8e4626c8b83115082270c43f3c872310cc620cb43fb787e250fb831f3103e1147b438f5061e68e3c32877c28ec4d1d50e3a41873450e4c71be2e363646ba30d5481a78c3403c67430cd061968e3232863c28c44d183943001c5ccd0b21e15f142bb0c56640ab851538e2a11853438a50613db22645c49ea88e561159c20f703f4a879940e8aa1b66c34698619d0b24415050276a8481b086a60f07419d102c5d047c407b500c4c81259018b001960002c00001 0x102401c409189102202440924c102201c408a4c102063040824c101e018407989101c0244070ca101a630406a4c1018318406189101631c405989101201c4050ca0ff00284050c9101493040498910129303f08040fe002840418c10106304039890fda0283f600a101063c401007101093c3ff8cf1010c3c40398a100c01c4030cd100a9303fe8cc100201c402b0f100001c4000cd10086284018071004334400b0f10006243fe0090fb80103ed8040fb40103ff98c0ffc3243ff98c0ffe63c3ffb0f0ffc31c3feb0f0ff801c3fe0cd0fee0103fb0070ff40343fda4f0ff46303fc8070ff23283f98070fe20103fc0c90fe833c3fb18c0fea3323fb80a8fe201e3fb24c0fe69303faa4c0fe8c3c3f90cf0fe69303f918f0fe63343f930f0fe4c3c3f930f0fe29303f78060fda3243f80c90fd83243f780a0fdc3283f580c0fda93c3f600f0fd63303f5a4c0fcc01c3f20ca0fc43283f48cd0fd493c3f498c0fd00103f40040fc663c3f198f0fc49303f3a4f0fcec3c3f20cc0fca6323f300a8fc00123f2a4c0fc89303f198f0fc693c3f1b0f0fc46283f124c0fc00283f08c90fbc3303ef8ca0fc09303ef8c60fbc6303ef24c0fba31c3ed8c90fb83243ed0c90fb693c3ed18f0fb29343ec24c0f8201c3ec30f0f8001c3ebb0f0fac0343eb24f0f9a3283e58ca0f923283e38ca0faa6343ea18c0f8c3283ea30f0f8a3283e9b0f0fa43343e924f0f7431c3dc8c70f6c01c3da8070e78c3c3e898c0fa06483e83d20f9e6303b380a0ecc0343b280a0f9c32a3d90c78f9402a3938078f9a3283e480a0f983283e400a0f963283e380a0f9cc483e69900f9cf483e618d0f9ac483e62520f963483e53120f926403e53d20f906343e4b120f909483e38d20f8a0343e330f0f8a3243e20cd0f860103e21890f866303c88ca0f2031c3b180a0f846303e0b0f0f806243df8ca0f7c0283df8c90f7c3303d88d00f603283deb120f7af483de18c0e1c01038580a0e1401c3c78cd8f7631e3a880d8f6e01e3dd0c70f6c01c3dc8c70f6a01c3dc0c70f6801c3dd9920f743403ddbd20f7031c3dd3120f729483dc0d20f6e9483db0d00f6ef483da0ca0f6cc483daa520f686483840070f5a6303d718c0f5a6303d618c0f566303d518c0f649483d098c0f223483d498c0e980283d998c0e960283d418c0e940283d38c90f4c6303d93120f626483d298c0f64f483d018c0f483303d8a520f426303c78d20f62f483d018c0f606283d780a0f5c9483d69920f583483d2a4f0f426483c70cf0f560343d50070f52c483d40d20e8c0283d38ca0f4c33c3a280d0f4ac3e3d018f8f386353c68cc8f4802a3cd8078e0a0123d1b120f446403cc00a0f42c3d3d024c8f3e6353c60cc8e8802a3cf0078e080123cebd20f389303c58cc0f2e01c3cda4c8f3463e3cc98c8f3033e3cb8cd8f140323ca98c0dfc0103cb18c0dfa0103ca18c0df80103cab120f2894837d8040f263343c99890f246303c924f0df401c3c8b120f1e6483c718c0f22f483c618c0f203343c698c0f1ef483c618c0f1cc3e3c6a4c8f1863e3c598d4e8402a3c50078f120123c498c0f103243c418d0e8203437c8070f106243b00070eea6343af0070f0a93c3ae8070eec63e3c218d8f0e3363b78ca8f0c0363af8078eb801c3c2b0f0eb601c3b70ca0efa3283be00a0f043283c080a0ee8c3c3ad0070f089313b60c78f0602a3c10ca0f000283c08ca0f000283ba98d0efec483bf18d0ef60283be8ca0ee633c3bd00a0ef83283bda4f8ef463e3b900c4ed63283b50ca0ed23283b40ca0ece0283ac80a0ec83283bc98d0ef06343ba98d0ef0c483baa520eee6483bb98d0eecc3c3baa4f0eea6343ba30f0ea801c3ba1900ea60283b98cd0ee66343b900d0ea401c3b900d0ee26343b8a4f0e9c01c3b80040ee00103b830f0ec43283b08ca0edc6303b6a520ecc6483b7b0f0e9a0103b6b120edc6403b6bd20ed83283b08c60ed263c3b598c0ed46323a60048ed2c483b40d20e9401c3b418c8ece0123b33120eccf483b298d0ec86283a18070ec63343b10ca0ec26283b030f0eae3483afb0f0ebc9323aea4c4eb89303ad9898eb033e3a68078eac6483aa9920ea633c3ad0cd0ea403c3a600a0e960283a500a0eb233c3acb0f0eacc483aab0f0ea23483ac0cd0eaac3e3a80cf8eae3363a480a8eacf483aab120e9e33c3a9b0f0ea26483a9b0f0ea06483aa0cd0ea6c3e3a798f8ea40363a180a8e9c0123a8bd20ea0c483a7b0f0e9cc3c3a20cc0e923483a40cc0e9a0283a38cc0e8603c3a63120e963483a30c90e940483a28cc0e929483a20cc0e9093e3a3a4c8e8c6423a298c8e8833e3a100c8e820193a1a4f0e843303a098c0e8093439d18f0e7233c398a4d0e70c3c3928ca0e46334398a4d0e4232839d98f0e4032839ea4f8e6e93639f8cd8e4832a38f8ca0e7c03638a0078e7ac3c398a4f0e78c3c39db0f0e3a3283898070e64934398a4d0e6093439d18d0e7202838d00d0e720283970ca0e5802839c24d0e3034039c30f0e2e32839a8ca0e6802839ba4c4e6c32a3888078e6a6343998070e686343998070e56028398a4d0e64c48398a520e60648397b120e5401c3948070e5c6343959900e2c0403950070e5a3283940070e58634395a4f0e5493139498f8e5033e3880070e1e01c3870040e1a01c3860070e2a3403848070e0e01c38300a0e4e94838e1920e3263c393b120e3063c393bd20e4c64838d98f0e3433c38f18a0e4c93e38c98f8e446293818048e4cc4838c18f0e4a62839230f0e46c3c3912520e4293239024c4e3e93038f18f8e3a3263808048e38c4838e3d20e3693c38c9920e36c3e38c18f8e3402a38b0078e0001238cb120e3093c38b98a0e2c93c37f0040dfa01037e0040e2a63c38aa4f0e263303891920e1634838a30f0e020283892520e263403800100e24f4838898d0e0c3243868cf0e203303878cc8dfc02a37e00d0e1833238700a8e1ac483862520e16948385bd20e143283848c70e103283838c70e0c63438218c0e0634838298c0e0033c38218c0e0a93238218f8e0433e37f8cc8df604237d00c8df2026381b120e046303808ca0e0093c37f98c0dfcc4837ea520df864837d8c90df463037c98c0df003437c0cd0dee02837b80a0cfa31e2b30078cf801e3590cd8c100363588cd8d6032833d8070bcc03437b2500cf43343550cd8bc603637aa4f8d5233633c8ca0de8f48379a4c0cf001c33b0c70de494c3788ca0de4c3c33a8070de293e33a0048bba0342ee00d0bb60343529900d4264037618d0dd433437300d0d3e64037598d0dd233437280d0ce63282af80a0de033637780d8dda0343773d20dda0343762530dd032837200a0dd8f543759950dd494c34f0cd0d383343738ca0dc40283753d50dd265434d8ca0dd0c4a373a528aba0123732530d3433434c0cd0dc632837080a0dccf543729950d2e3283723128dc694a3388048dc4c4a370a528ab802837024d0d2a64029200a0cce3283330c78a4601e36fb0f8cca01e36f24d0d2864036f3d50d2463434898d0d1e63436e0100dbaf4836e18c0d1c3283460cd0db664c36d0070db693c3458cd0db463e34500d8a3402828c80a0a3002836ba500cbe33432e8ca0cc033436a18a0cb23343690ca0d9c02836998a0cb03343688ca0d9a02834298d0b8603436c98d8db003636bbd50daa03436b3d20daa33436a1930cac32832a8ca0da031c3660070da8f54369b150ca631c3691930d9e31c3650070da4f54368b150da094a3679928b7c0363671930ca40283658c70ca00283648070d9cf54366b150c9e01c3662528d9664a3652528d9264a34180d8d860403640cd0d8e0343640cd0d8c0343638cd0d8c03434118d0d0263434018d0c9c3283268ca0c983283603130d84c4e360b128d7ec383628d08cfe32a3620108c9601e361bd50d84c3c360bd20d80c3c35fbd20d7c62835e8ca0d7402835e0c70d7001c35f3d50d7631c35a8070d7af5435e2528d7664a35b8c70d6801c35c9930d6c31c3598070d74f5435ca4f0d7094a35b9928d6c63e35aa528d6864a35998f8b720343240c78b6c02a2880078c8e31e2878078c8a32828680a0d6431e2da00a8d6201e2d980a0a1801c2d900a0d5ec4a3220c78d6002a2858078c8631c3522520d5cc4d351a528d4e9493512520d0e6493210c78b6202a2850078d5e0343573d50d5a6483200c70d5864c350a520b4e028355b120d4293e34118a4c7e31e2d480a8b4c0282848078d56f4834024d0d0263431e8ca0b4803428380a0d4a93e34798a4d5431e2d400a8b460283548078c7831c3543150d5125431d8ca0d4ef542d080d0d4f2543532500b40034350bd50d4a654351b150d48c4a3513120d4294134f0ca8c7431e34d00a8a0a01e3523d28d46f493513d20d4093534e8ca8c7231e34c80a8a0801e350bd50d40c5434f9950d3632834b80a0d3cf4a34eb128d3894a34d9938a0601234d3d28d32c4a34c2528d2e64e31c0048d2c05434b3d50d2894834aa4f8c3a31e2cf00a89e601e349a4f8c3831e2ce80a89e401e30d8c789e201e34a3d50d26c5434818d0d246342cd80a0d1831c3458070d22c3e3482528d1e63230c0c78d1c0362780078d1a93c3460cd0d140103458cd0d14010344b150d132543442520d10c4a30b8c789de01e343bd50c28328343c950d0c6403098ca0c2432834298d0d0803c3418040c1e01c3418040d029403413d50d02c543401950cfef4833f1900b300342ca80d0c183282c980a0c8e3402c88100cfa33633e00d89da01e3230cd8b200362760078c8a3362c780d8b1c0342750070c883342748070ce094a3218cd8b1a03633d8078cbe64833d18f8c7e3362c280d89d001e32f18f8c7c3362c200d89ce01e31e8cd8b0603633b0ca0cea0282728070cf2c3e333a4c8cde64a31e0ca8cf00362c100a8cee63c33b0ca0ce802833a8ca0ce80283372550cda94a31d8cd8b000363362550c7434033998d0ce403033880a0c7003433880a09c401c32e1920cd8c493352534cb664a3311924cb464831b8cd8afe0362708078ce002833798d0cdd2543369920cd9254335a4d0c6a3403353d50cd2c483198cd0cd094c32c99209ac01c3322520cb263e32718d8c3a3362bd80d89b001e26a8070c9864032698d0c363402bc81009a801c33018f8cce6363330cd8cca03626b80789a601c3323d20c30334331a550c2e340331c950cc4c5426800a0cc525433098d099e02832cbd50cc0c5432da550cb894a32d2520cb264130a0cd8cac31e2bb00d8ca401e32fbd50cbc95432e98d0c2434032e3d28cb6f4932d3d20cae6293088cd8ca831e2b900d8ca201e32cbd50cb0c5432ba550ca631c3278070cacf4a32aa528ca864a3298d38ae20363293d28ca294a3281928c9e34e30780d8c9a6403273d50c9ac543262550c96f4826680a0c9463426600a0c183343248150c92c5431924f0c6293c3243150c8e9543231950c606303228d50c84c5431d2520c6e65431798c0c2834831724f0c880343218070c5a93c3213d24c7293e31b1928c8263231198c0c2633e3200cd8ade02a2648048c7ef5431f1950c5863031e8d50ad802831598f0c7832831518c0c7634831498f0ad603431d3d28c72c4a31a9928c506303090cf8c7002a2640048c4e93c31324c0c6ef4931b3128c6a93e31a18c4c4663031998a4c2233e2b500a898e0123193d14c62f44318310cc5ec3f31730e4c5ac38316250cc5693f31524dcc5293331424c8c4e92d31324b0c4a64331218fcc4663e31118dcc426333101884c3e62030d0d0cc3233f30b0cdcc2a3333080cc8c1c32b3068c9cc163153050c50ad202a30f007898c01230ebd50c38c5430da550c346302618040c3293c30c0cd0c2e94830b18c0c2a93c2610070c28f4a309b128c2493e3089928c206302b400a8c1e01230718c0c18324306a4f0c186342b380d098201c305a4f0c1463030498d4b6a32a2c90078b2201e2c780a0b6832a3040078c0e6342feb0f0b663282f330f8b1c01e3033120b643282c68070c0a04030218d0c06f482c60070c04c3e300b0f4c00c3c2a7a4d4bfe9322e89928b9c6422d78ca8b1601e2c50070bfc0402fea504b8863d2f90cd8b5c32a2f700d8b1201e2fe1950bf66342f80d00bd80402e498f4bf46362fc98d4bf06342fb8cd8b5832a2fb00d8b1001e2e41920be66302f78cd0bd60342fab128a6a9352e99938b9463e2dd9898b5632a2fa00d8b0e01e2f9a500be4f4a2f8b128be094a2ef9904b8e33d2f78ca4bd402a2f480a0b0c0122f73d28bdac4a2f62528bbc6412e30cf4bd63292f500a8bd20282d50078bcac482f430f0bb894c2eea500b4e3282f3b0f8bcc9422d48ca8b4c3282c28078bcaf542f21950b4a3282d20cd0b060282f230f8bb69422d40ca8b463282f18078bc49402c10070bc2c482f030f0bba94c2f03d28bb463d2ef8cd8b4432a2ef00d8b0201e2eebd50bb8c542ed9950bb4f482c000a0b423342eca500b3e3342ec0150bae0482ec3d50baef482eab120ba8c3c2eb30f8b3c32a2bd8078ba8c3e2ce0ca8af401e2eabd50ba8c542e92550ba66342e930f8af201e2e8a500b8a9482e21920ba06402cd8ca0b9e03c2e6b120b9ac482e718d0b9ac4a2cd0ca8b980362bc0078b92f482bb00a0b92f482e59900aea0282e52500ae80282e4bd28b8a94a2e42508b8864a2e118d8b8e3422cc8cd8b8031e2e30108aee02a2b980a0b7e01e2e2bd20b88f482e198d0b84c482e080f0b80f482b88070b7c0102dfbd20b7c0102deb120b7af482de1900b2e3342dda500b746402cb0cd0b2a3342dc00f0b6e03c2dc00f0b6e03c2dc80d0b286362b80ca8b7004a2db80f8b263282db3150b6a9542da0d50b62c542d72520b5893c2d09920b666402d900a0b62f492d82528b5a93e2d018f8b303192b78048b60c4a2d624f8b3e63e2d78ca4b2e3192b70048b5cf4a2d6b128b5894a2d29938b446412cc8cf4b563292cb0c64b5402a2b68048b52f542d40d50b4ec492d33120b4a6322d20d24b463482b60048b4493c2d0bd28b40c4a2cfa528ad60122cf3d50b3ac542ce2550b2a6242cd8ca0b349482ccb120ad001c2cc3128b2e94a2cb24f8b2a64a2b38078b280302c980a0b24c542c8a550b206542c78d50b12c482c430f0b1c9402bf9950aec3482c68070b10c3e2bf1928afa6482ba8cf8b183362c58cd4b143342b700a8b12f4a2c43128b029412be1928ae833e2bb8cf4ae633c2c38cd4b0c0362b680a8b0af542c21950b063542b600a0b043282c0b0f0b003482b580d0afef492bf3128afac482be30f8ae433e2b500a8af6f542bd3150af29542bc3120aeef482bb3d28aeac4a2ba30f8ae6c3c2b91928ad002a2b88048ace0342b800f0adec4a2b72528ada93e2b61938ad663e2b50d28ad23302b400f8ace0192878d00acc3362768078aca9362870cd89d601e2868cd8ac89482b1a4d0a9893c2750070a48c3e2ad9928a1832a2858cd09d201c2a5a520a9493c2b124f8a123362740078a9493e2840cd89cc01e2a4a4f8a0e3362b080c09ca01c2aca520ab294a2830cd8ac032a2720078a7e9482828d00a8e9482a32520abe6342af00c0a8a9482a21920aba0282a19920a060342ae80a0aae0302a100c0ab802828118d89c632a2ab8128a8403e2710070ab66402ad00d0aa29402aca520aa093429fa520ab093427f8d00aae0302ab2500aaaf4827e8cd0aa8c3e2a9b0f4aa4c3c2a8a528aa09422a798d4a9c63227f0ca89f832826f8078a9a0342a330f4a9864127d8cd8a6432a29680a89bc01e2a5bd50a9495429ba4d0a926542a3bd20a8cc482a424d0a6c94027c8d00a8ef4a2a33128a7e94a29ca504a8a63527c0d089ee3402a20cd8a6232a2a180d8a5802a26e8078a840302a0b150a809402978cd0a5403429fb0f4a7c93629ea4d4a7893427b0cd8a7632a29d00a89b601e29cb120a669302970ca0a5202829c3128a6e94e29b24f8a6a63528a1894a6833627a8ca89b401e299b100a64f4a298b0f4a6094a2979928a5c63628e0d04a5001e29380709b2012296bd28a58c3d295a528a5464a29498d8a3634127a00d8a5001e2938070a4494829324f0a3264c28d19009ac01c292a4f8a486422798cd89b001e26a80709e234026a0070a4293e28c1908a4633626b80789a601c2913d50a42c542690070a406342780cd0a3e94828f24f0a3464c28ea5209de34028f3d28a3ac3d2770cd8a3832a28d80a89a201e28d3d50a32c5428c25509a002828b98d099c02828b2520a2cf4826680a0a2a63426580a0a28c4028998d09940282890150a220482893150a22c482883150a1e9542871950a1a3542853150a0a94827d99209ec63c2860d00a160342853d24a0893e2809928a0064827d18f8992012284bd50a106542838d50a0c64827c1920a0af4a28231289fe64a27c98f89ee63c28180a89900122810090a02c4a28031209fe93e27b18f89fc62a27e98a49f862826280489f6f4a27d31289f293e27c24f49ee93c27b19289ea62a2770d049e801e26200489e6f5427931509e295426180409e0334277a5209dc63c261007098201c276b1509d895427599509c295426f19209b663c2680d209d434027480709d0f54273a5509cc6542668cf09ca33427219209ba64826401009c602427100709c2f4927019289b863e2678cf899833226380d89c094a26d98f89be6362670cf899633226280d89bcf4a26eb0f49b894a26d99289b46362690d389a23412650cc898803626c80789b0f5426bb1509acc4926ab1209a8949269a5209a433226180a89a263c2683d2899e94a2671928984036266b12899894a265992899463e26080d8992c4a26424f898e64a26318c098a34a2620cf898604e26100f89820262603d288bef4423fb1287ee9411ea24c497e6421cf18d866a32a25f010856603610980a897ac4a1fbb108766c3820ca5287a693e1ce990897833619a0ca856404225d80d842402a251c9408acf441d4b0e06666361588d0842233625149408aaf441d430e07389421580d08420336250c9408a8f441d3b0e073694219918d897434a1faa5049729351cc990066232a157010041e02a25c30e096e9371dda4b474c92c25b18d866032a25a80d841c02a1fa31089689421cc190865c3341568108418034231b0e48a6c38259a4dc96492c1cb98d896232a15600d896002a1cb250865a6361558d08416336257810895c03625680445520342564940934f4a1f9a5347e49351ca98d865832a15400d854e03410500a895693410400a0955250224bd287e6c4d21ba5587e29361ca18d865632a15300d840e02a10300a0952940254004094ef5622e3d10920c561f825047266361c918d065432a253010854a03610280a894ac561f83108760c3821b25587226421948ca8650328152010894803610200a88a32501d23d10720c4e193a50854664e101990894031d25180d4944029250807471e94019318d09412502283d10746c381c7250864a63624f8d2892f25024f3d10902c4d23db124904c41210253482e94924ea5047046361920ca851003610100a8938f4524dbd10934c4323db0fc8c2c3922f30e093294324c24fc7c89371e7a4cc77292d1d124b07026361918ca850e03610080a892f26024b318092ac5420fb1387c4c421f1a5086fe6421908cd05080420ff80d092cf4524abd10900c4323eb0fc8c0c3922eb0e092894321624dc92692c1bf18d892432a14180d892202a23e3d5092004c247810091463424380d06406360ff0cd88be056247012891263418f8ca090c034218bd5891af4a2463d10754c41221b0f886895620f25386fa63618f0ca863a32824581085020360fe80a891494e24498a463831e24280a03f801e2443d2890e94e24318a490a32818d8078909250241313490694d1be18d863432a14000d83f602a2414980902f6024025804fa0341f0a5086f464218c8cd04f80421baa5308fe04c23f01006e894c1b999008f8f5623db1347969311bc99086e464023918d88dc33618c0ca84f604223480d83f202a1b8a5308f726023ea5806ee64023e495862e32a0fc00a88f726023d25806de64023818d08d833423380d08f293523c24d062c32a0fb80a86dc94018a98d83ec33623b81588b804a1b699008de6342358cd08cc03423b3d5881af4a23abd10754c4121e256882a94a1bb18d88e834218a0ca88e604213c80d83ea02a23949588e2f5623825688de6292350ca062631e23280a03e801e23749588daf5623625688d66291b60cd08d432823200a03e601e234c9588d0f56233a5688cc6291b58cd08ca32823200a062401e1b331304e664c231b1808c406022d01206cac4c13919308c326023031808be06022f3d508bac5422e01506d294218898d84ec3420f90cd88b404a22d80d86d09421b1a50062063613a8d083e233622d01588b203622c31588aec4a219255861e32a0f700a86ce94213a0d08754042228c940740f4418725083da64222b00d48aa02922a00748a6c5422901508a32501cfbd1061a9420f619088a001d224494089ef4421fb13487ac49227310483694d20925248389411b118d85f832a13780d838a02a226bd14898f44225b10c894c3f21db0e4872c38224a50c82493f1f024dc79c9331daa4b476492c1b098d85f632a13700d838802a224498088ef602233d5087cf4e1ef25047be9351af99005f432a135810038602a223bd1488cf44222b10c888c3820d250c82893f221a4dc76892d1d8a4b088463617c8ca88820360e100a888126021fbd8087cc6021ec9808789341af190087726021d0180872f5421c0150826c5421bb13086c04021a80d079ac4821a310085c94c218a50085a940219a5006b864c219010085232821300a06b46402140ca084a028218bd58860f4a217bd1085cc56216b13875494121624f86b66361ac98d05ee32a21581084d00360df00a86b09421338d08766056215012885264e21419086ae342133010884801c213b12884c64e21299086ac3422120070847250211313483894d1aa98d85ec32a13280d837a02a210c980840f6020fa58083c9341eea4d46a664017a8ca837802a20e815083926020dbd80834c600dc80a05de64020c810083003417719005da334209b15882494d1e5a4f86a464220318a85e63361760cd080432a13101083700361fe80a85d664020bc9808169401750cd082c9401748cd082ac40205253081a9401a819305d033417399005cc6402094980828f601788cd08272561a799084bc0422094980822f6020218a05c83342000ca07f6028208250881e9401a719084ba04220198a05c63341ff8ca07f40282073d5881af4a2063d10816c5a2053128754941204990869a6361780ca881004212e00d836c02a1a625085c463412d8d0880e0561d8012880d256202b15880865a20199085c23281ff0c704b40421fc8070805256200b15880065a1ff99086963421ff0c704b20421fc00707fb2561fe31587f665a1fd19086943421fc8c705c00281fc00707ee04c1fb3d807eac601fa25807d8f541f9bd307d6f481f931307e294c1f801307df2601ec81007b004c1f5bd287dcf441f1b1047be9411a498d85be32a1f681084b00360da80a87ae0401eb01307d92561f5bd587d4f441f0b1047ba9411f499086906361f40d085bc32a1f381084ae0360da00a87aa34c1a3a5085ba63612b0d083663361f301587ca04a1f249807c6f601f1258068a6341f0bd506886401f049807bef601ef31805b63281eebd505b43341ee3d587b6f4a1ed3d207b2c5a1ec31587aec4e1eb31287aac381a18ca85b201e1ea01307a60401e900d07969541e8a5307a00341e7c98079ac5616c0cd8360036128810079d2601e6bd58682642128010835a0341a019005ac3341e6498078e6281e20ca077e0281e318a07863281df00a07972561e5015879204a1e4315878e65a1e3193878431c1de807078ac561e2196878664e1e10c7077801c1e0b158780c4a1df996877c64e1de8c7077801c168a50034e6401ddbd807740601d701205a09400d319007732601dc018076e05419f253076c00c167a50034a6401dac980768f601d98180764f541d8b15076005419ea5085a86361268d083543361d7012875e04219e25085a663616698d04983420d48cd875c0561d68108758f561d5bd2867663612480d85a46360d40cd87540361d24940740f4419d31084906421d480d47500291d3807474cc541d281507492501cfbd10672c42123990874601d1d13d5074205419ba50066cc4012219007412501cfbd1071af541bab12859862a1210cd834432a1cf00d873a02a1c849406e8c4a1b330e067492c16598a84823360d08ca873801d1cd8044734c541cca5507306551cb995059431e12000a834001e1cb3d10718c561c5b1506e694a1bca5246e49481caa5046a46491ca190469c63d1648c7847e02a0cf8078714f561b8b12059062a11f0cd833c32a1c980d87240341c880a87212501c4bd286cac3819ca4b058e62a11e8cd833a32a1c780d471c0111c6c940718f4b1c5bd24714f451c4bd10710c431c3b0fc70cc391c2b0e070094d1bda50c6f093f1b824f86d492d1b224b06ba64b1aa190c6a263f1c218dc7066331a318ac68462719f98846706201630c7847802a0ce0078704f551c0bd50700c481bba4f86fe6551bf195068a6291628c7847202a11c00a033601e1be98a458831e0cd00786f92561bdb1586f46491618c7846e02a0cc80786f32561bc3d586eec5a1a218d46ec6291610c7846c0340cc00786eb2511ba49406e6f4b1b93d286e2f441b831286de94f1b724b06bc64f1ae192c6a063f1b698ac67c62119b98806d832a1608c786d602a0cb80786d4f5616018a846a3340cb0ca86d20561b401286ce0261b349406caf441b2312866c92c15f98a832a32a1b180f86c4f551b0bd506c0c541afa5506bc93e15e0c7846802a0c900786baf561ae312869e94a1a0a4c869c64a1ad98d86b46351ac98d06b062015d8ca86ae31e11980d832202a1ab00786ab2561aa31586a694815d0c7846402a0c800786a52561a8bd586a0c4a1a7a55869c6561a698d869862015c8ca85703281a58c784620360c780a869401e1a4bd58690f4a1a3bd1068cc561a2a56868894a1a0189456e31e1a1810846002a0c70078684f561a0a55868093515b0ca845e0340c680a867ef5619f312856a62a15a18a045c3360c60ca831632819e815867804a19d80d867525019cbd10670c4a19ba4f866c92c1168ca8618c54177a5285986421160d0831432a19a810866802a193c94061cf4417725285a292c16599084563420c48ca866601d1990044662c55198315065e954197195059433611500d831001e196bd10630c49196310462cc3d185a55861495417699285e664917619206566411648cd84520360c38078612c56175a5205906421140d0830c32a195010865202a19400a064f250186bd10610c4a16824b058e6421138d0830a32a19300a464a0111923d54646f54191255064265417518f858a33611200d830801e18bbd2862cc4a19030e060e95617499285b063d18f98d863c63518e98d058834218e0cd844604218d80d830601e18d495860c95618c992058633611100d830401e18c495862ef5618b315862ac38182a5585d064a18a18d45843421608d0062633611081086240360c08078608c56173a52858064215f990044034210f8d0030032a188815862004a18780a861d250186bd10606c4a17324f859e92c0bf8ca8619250185bd2c614f49184bd14610f44183b12c60cc43182b0fc608c39181b0e0604943180a4fc60093717fa4cc5fc92d17ea4b05f064d17a190c5e463f17298f85b863716b98cc5aa621167188057c33610f00d82fc01e17e3d545f6f5417d31545f2c5417c25205e263e16d98d857833610e80d82f601e0bd00705ee64215d8d0843804217b49585eac4917a255857433610d80d82f201e179c9585e4c56178a5685b4942178190857234210d01082f0028177c9445dd250176bd2c5d8f4a175bd105d4c4f174b12c5d0c3f173b0e45ccc38172a5285c864f17198dc5c462015c0cd85c231e10c80d85c001e16fbd585bcf4a16ebd105b895616d99685b464a16b18c856e33616c81084300360bb80785b0f5616bb1585ac94215b0d0842e0420bb00a05aac5615a990842c3420ba8ca05a805616981285a403e168c9405a0f44167b0e059c94a15a18d842a33616680f8599251165c940594f4f164bd2c590f45163bd1058cc4a162a53c58894b161a50c58493f160a4f858092d15fa4b057c64a15e98c057834f15d8d2c57434315c8cfc57033e15b8cac56c32715a8c5456831410a00a82e80121513d5052ef4a12118d845832a15980d856402a151c94052cf4a139b0e049092c12098d845632a1588074560011157b15055c95415699545586541200ca845401e155bd10542c5614ab128528c4815530f8520c3c13da524552942154250454e940131192454c64112e98f447e32a1148078540f56149bd2047c6361140ca854a03615200a854725014fbd284e4c38123a4b047a6361138ca8545250150bd2c540f4514fbd1053cc4314eb0fc520c3e14e30e4536c3814325344fe94313d24fc4f092d138a4b04d464b132190c4c263f14d18dc53263514c18cc4aa62b129989c49e621123188047632a113007852f25114b494052af4b14a3d28526f44149313c522c4b148312851ec3914730e050a94f141252c4fc94113ba4b44e092c136193c4d264b13018fc4be63d14698dc51863514598cc4a862b129189c49c621122988051433611d0ca85120361128078510f55143bd5050cc48142b0f84fa942142195450665411c8ca84703281120078504f4a14098a444601e14049584fec5613f30f04fa95a13e19244a262511b8ca844401e13dc9584f4f5613c98a446c33411080784f0f5613bbd2846a6341100ca84ec05613a81284e8026139c9404e4f44138b1284e0c3e12224b043e32a137bd544dcf54136b1504d8c3e135a55046832a10e80784d4f56134bd284bc94a12824c84ba64a13418d84ce6201198cd843802a13300784cb25613231584c6c481190ca843601e13149584c2f561303d284bef4812f25584ba65612e18d84b66201188cd84b431e10d00a843202812c80784b0f5612bbd284acf4412ab1584a8c4a1180ca843001e129bd584a4f4a128b1384a09561178cd042e02a127bd5849cf4a11718d842c32a10a8ca049a056126012849603d12500f0492036124494048ef44123312848ac3e12224b045a62a12180c4485251120c940480f4f11fbd2c47cf4511ebd10478c4a11da52847493e11c993c47064e11b990c46c63e11a988046834f1198d2c4643431188cfc46031f1178c6445c3151168c5042801211649444572501153d3c452f4b1143d1444ef44113312844ac3e112253c44694b111250c44293f11024b443e92c10f192843a34f10e0d2c43634310d0cfc43233e10c0cac42e32710b0c5442a31410a00a83d4c540ed31283446420c50ca842604210900a84072500f6bd103b2c4a0d3a4b03426420c48ca842201d108004441ec55107315041a95410619503403360c40078416f440fcb124414c410fbb0f43d29560ec25283ae948104a4f839a93c0dc1924410642103990440c6400cf8cd830e01e0f431583acc480cf190830c32a102810840802a101c9403d8f440f3b12834c92c0ce990830a32a1013d54402f5410025503aa93e0ff99503363360c200783f0f4a0fbb1283fcc380f325583a894a0d818f43fa6350cd0d083f83360c180783f72560f2a5583f49480cc8cd830401e0fcc9583f0f560fbb1583ecc380f225583a694a0e925203ea6350cc0d0832e3400fa0cd83e60360c080783c6c560e8b12832c6420ca990030032a0f901583e204a0f800c43de0300f700a83db2500f63d103c4c4a0e830f834a92c0bf8ca83d60310f549403d2f4b0f43d143cef440f3312c3cac430f230fc3c6c390f130e03c29430f024fc39a93e0efa4dc3bc9360eea4cc3b892d0eda4b038264d0dd990c36e63f0d918dc35e6330d618843486200ca0cd82fa01e0ed49443b32500ec3d2c3aef4a0eb3d103aac4f0ea312c3a6c3f0e930f43a2c390e830e039e94f0e7252c39a94a0e624dc3969360e524cc39292d0e424b038064f0df992c3746410d898dc35c6330d598843466200c98cd838e32a0e300a82f801e0e2bd54388f540e1b154384c540e0a52038093e0dc99083243360bd80782f401c0dfb12837c6420c88d0837b2560de31243769560dd24f037265a0d698c83203360bc80783712560dbb15836c6420c78d082f00280dabd58368f4a0d9bd103649560d8a52831c3360bb8078360f560d7b15835cc4a0d6a53831a3420bb00a0358c560d5b1283186420ba8ca03540560d4812835003e0d3c94034cf440d2b0e034894a0d1a4f83166360d149443432500d03d3c33ef4b0cf3d1433af440ce312833694f0cd252c3329430cc24fc32e93e0cb24b432a92c0ca192832663e0c90d3c32234b0c80d0c31e33f0c70cac31a3270c60c543163140ba00483152510c4c940310f4f0c3bd2c30cf450c2bd10308c4f0c1b12c304c430c0b0fc300c390bfb0e02fc94a0be99282f863e0bd8d3c2f434e0bc8d0c2f033e0bb8cdc2ec3320ba8c502e80360b3c9542bd2510acc94029af550a13d3c278f4b0963d14232f44081b1541e6c4f074b12c1a8c4305db0fc146c39043b0e00ea94202f98d80903420180cd82e60420b900d82bb2510ac4940282f4f09dbd2c256f4508c3d101e4c4f074312c1a6c4305d30fc144c3904330e00e894202f18d808e3420178cd82e204f0b8010c2de0370b700a42da01d0b600442d6c550b53150254c3908bb0e02d29550b425501a493705ca4cc14292d042a4b00e663602e8ca808c03601700a82cf55c0ae49402ccf450b2bd10298c5709d312c272c490b2310c2c6c410b130fc266c3d094b0e422cc38081255c1ce94b07325242c29430b025042be93f06da4f41a293705c24cc14092d04224b00e463602e0ca808a03601680a82bd55d0aed5702b92560a8bd6c296f5709c3d24250f4508abd10216c5b080b15c1cac49068310c16ec3f04fb0e4106c38038a5080b66360220d080583360ad81082b40360acc9442b12500a83d3c294f4b093bd14228f44085313c200c4b067b10c16cc3f04f30e4104c3803825080b46360218d080563360ab813c2ac0430aa80dc2a80110a9bd542a4f540a8bd142a0f440a4b12427ec4309bb0fc24cc39092b0e029e9550a725501e094307224fc18c93705aa4cc13a92d040a4b00dc63602c8ca808003601500a829b55c0a6495c2972510a54940292f5909f3d3c26cf4a0923d10290c4f099b12828ec3807fa55c1de94f071a52c18a94305a24f428c9370a2a4d415493104e24b410092c036990828863602c0ca807e0420a180d805202a0a1557428355c0a0495827ec5b09f315c26ac3d091b0e4244c38083a56c1fc95709ea524188937059a4cc13692d03fa4b00d863602b8ca807c03601400a827955d09dd57027525709cc95827125009bbd6c26cf5609abd34242f4409a316c266c5609930e020c95b07ea55c1c494b061a50c26293709824d415093104d24b40fc92c03599080d464009798d825c33602b0ca807a04209680d804e02a096557425755c095496c253257094494424f2500933d6c24af5a0923d58246f4f0913d38242f4a082b16c1f8c57076b13c1c2c4b061310c182c4105930f4132c3903eb0e00d294203425000aa63601e0d080763400130cd824005708f815823c04b08e812823803608d80cc23403208cc94423125008bbd3c22cf4b08abd14228f44082313c1f6c4b076310c1c0c3f04c30e40f8c3802a18d804a336089813c22404b088810c22003f08780dc21c033086bd54218f54085bd14214f44084b154210c54083b10c20cc3f082b0e4208c3807d25241d694306fa4fc180937058a4cc12e92d04b24b00ce6360290ca807403601100a820755c081495c20325108049401fef5707f3d3c1faf4b07e3d141f6f4407d31641d4c4f06f312817ec4305830f812ac3807ca53c1b694a07c250c1ee94205524f81ec92c03319080a233607a8ca807204201080d81e802a079d5741e555c078c9581e0c5b077b15c1dcc49076b0e41d8c38075a56c1d495706ea4f417c937057a4cc12892d049a4b00ca6360280ca807003601000a81d355d07455701cf25707349581cb2500723d6c1c6f570713d2c1c2f450703d101bec5b06f31581bac4d05eb10c124c3806e256c1b695606d250c1b294205424f81b092c03219081ae62a0278cd809c33406b0ca806e04200f80d81aa02a06a55741a755c069496c1a3257068494419f2500673d6c19af570663d58196f4f0653d2c192f4a0643d1418ef44063316c18ac57062313c186c4b06130e4182c38060256c17e95705f253c17a94b05724cc15a93205624c412292d04824b00c66360268ca817804201b00d803c02a05dd57417555c05cc96c17125705bc94416d25005abd6c168f56059bd3c164f44058b16c160c56057b13c15cc43056b108158c41047b0e015695b055255815294f054252814e92c031190814c62a0260cd814a32a01a810803a03605200a814755d051557014325b050495c13f25104f494013af5b04e3d5c136f4f04d3d2c132f4504c3d1012ec5b04b316812ac5604a313c126c4e0493128122c43048310811ec3e030a50809663602518d006834200e0cd8036334047015c11a056046012c11604a045010811203f04400f810f251043494010af4f0423d2c106f450413d10102c4f040312c0fec4303f30fc0fac3903e30e00c09360198cd80f604f03d012c0f204303c00fc0ee03703b00cc0eb25103a49400e6f4f0393d2c0e2f450383d100dec4a037253c0da94b036250c0d693f03524f80d292d03424b00ce64f033192c0ca64303218fc0c662b031189c0c2621030188009231e01900a803401e02fc9440bd25002ebd3c0b8f4b02dbd140b4f4402cb13c0b0c4b02bb10c0acc3f02ab0e40a8c38029a5280a464f028992c0a064302798fc09c63e02698dc09863302598840946200248cd806203600c8078091251023c94008cf4f022bd2c088f45021bd10084c4a020b0f808094f01fa52c07c94301ea4fc07892d01da4b007464f01c992c07064301b98fc06c62b01a989c068621019988006432a0188078061251017c94005cf4f016bd2c058f45015bd10054c4f014b12c050c43013b0fc04cc39012b0e004894a011a4f804464f010992c04064300f98fc03c63700e98cc03862100d988003433600c807803125100bc94002cf4f00abd2c028f45009bd10024c4f008b12c020c43007b0fc01cc39006b0e001894f005a52c014943004a4fc010937003a4cc00c92d002a4b00086360018ca800403600080a800007f 19 6 13 12 1 8
def f7Data : Forest := fun i => decodeNode 12 25 0x24c2005260ffa9307fb3123f80ca1fb1260fd46247e03123ef24c1f19260f82c3c7a13143d08cd1e7d878f3a62879b00e3cd8cd1e65878f3062479861e3c68c71e35878f1833478b49e3c218c1e10650ef83247680153aea4c1d71260eb2c3c75819a3aa30f1d41260e9c32474c0143a48ca1d21278e8e03c7474983a1a4f1cdcc60e6e01072961e39180a9c81260e3e93071e61e38ca4c1c60648e1e93070218c38124c1c00638e003246fe49e37e18f1bf1268decc3c6f461e37824f1bb8c68dc0c3c6dd61e36ca4f1b58c60d66f486ae318355bd21a79890d3894869c1a434e3d21a69890d309486981a434c30f1a3c648d1e62468d31834598c19f9878cf262467919233b8cc19d5e90cd46306677a432ab121951290ca83486547a43293121941290ca064865031831fbd218e9e90c6c628636014319a5218c4c90c6234863101a31780718bd890c5a34862d1943160cf18ad87cc5202a629624313190189587ac4893262431ab120079891e90c4693062349930f98f987cc64c3e33e61f19b30f98c1875890c3694861b31230ca4f185de90c283346147a430930f9845264c2263e61131ab088079844c60c2062460d19b30080d9805878c009315f90152fc8ca17e0650bee0285f76242fa98d17c8650be23285ed49f2f518f97a8c68baec485d431a2e9b0f1748c68b9c6405ca31a2e400d171d278b88c3c5bf61e2d819016bde90b5c3285ad3182d418c969d890b4c6325a40092d23d21684c68b426285a019a2cc8ca1660c50b2ec3c58d61e2c624c962d262b1693058b3132c58cd1625878b0233457f19b2bf3d215f5890afa33457661f2ba00d95d1e90ae6c4857361e2b9b0f15c8050adec4856d1a42b681215b5290ad693e56a4992b519095a8c64ad433e56a49e2b48cc15a4c60ad093456319b2a980d954d878aa4c3c55061e2a798d151c050a88c3c53f498a9e8ca94f4c68a7863453b00e29db1214e1290a7064853862429a98d14c0650a5863452b49e29524c54a0c7ca5033e5287a4282b121400c50a00c3c4ff61e27f25213f92649fa9314fd49827e98f93f464c9faf484fb61f27c00a93e18909ee93c4f731427ba4f13d52789dec3c4e01a026fbd21374c689b83304d719926b00a93518909a69484d37a42680ca134063899e3284cd18e26618d132d26498e63e4c762426318c131865098c93c4c5318262b1213112909886484c419226218c130cc609843344bf01425e250126527c924f4848c49824630f122127c90c33647901b23cbd211d00688e8f5447132a238bd511b4ca88dac4a46b4a5235bd511a0ca88d0c4a4664a523331291952948ca93444b61f2213d510f5e9085863042c49e21398f9094c6c8200364107aa2063d21024668812f5440562a202bd510058a880294a3ff3251ffbd50ff18a87f894a3fa3251fd2528fe4c947f23343e919a1f400d0fa06847b60423db7aa1ed30f0f69e907b2c3c3d87a41eb3d50f21ea878a94a3c33251e1bd50f0127877e94a3be3251df18f8ef929477a64a3bd31f1de8c78e6003c73002a39301a1c5bd50e24c9071264c3847a41c08c78dfc03c6ff25437c92a1bca500de4ca86f0f4a3717a49b8bd20dc5ea86e0c5437032a1b83d28db58946da94a36d3271b6bd28db18946d894a36c3271b63d50da927c6c4f5435f62a1af98d0d7587c6b494a35a3191ad00d8d692786b033435819a1ab8040d5e4a86aac4a35492a1a91900d48c6869e03c34d0081a5bd50d198a868c6543467a41a21900d0c66c66203633100f19498f8c9187c63c03631e31e18e8ca0c7465063802831c31a18b80c0c5805062602830a31a1844950c1cc9060f25430649a1833d50c0d89060694c30031b17d0cd8be806c5f4f482f992a17ac950bccc685e6c542f27aa175a550bacc685d4f4a2e67a49733d20b99ea85cac542e54aa172bd28b892945c464a2e21a71713d28b852945c264a2e11a7170bd50b718a85b89542dc7a416d18d0b618a85aac542cb4aa1659950b2c6a85960342c900e164bd24b1cc6458e3362c77aa1631950b186a858c3282c51a41623d28b0989458402a2c27a495fb128afd27c57e6312bf31495fbd14af9e8857cc432be61f95f30e4af987057c9432be49f95f24dcaf926657c9322be49695f24b0af8c8657c63f2be31f15f18dcaf8c6657c6212be31015f0078af9ea857ac542bd4aa15e98c0af52785783342bc4a415d98c0aed278574f4a2b962515ca4f8ae4c945726302b900915c98c0ae127856e6342b749e15b18c0ad4c6a56001e2ad31a155b120a9c08054263429e7a414db0f8a6987a534c3c29a49914d0100a6128252a65429331a14918d8a44c6a52263429119b14880d8a4589451a03628d4a01463d28a2d89451694a28b194945bd28a2989451494a28a19494500a8a28050514c3c28961f1442508a21ea850cc3e28400f1422500a0d890502f4a27f19b13f80d89fdea84fcc5427e32a13f3d209f52804f6f542777a413b30f89bdea84dac5426d31a136b0f89b12804d664026a01e13418d09958944c80362643201312500985e944c09422601a11300108981e904bef4825e31a12f31209740784b8f4825b7a412d0040969e904aa6402544a0129990094c06849a04a24b01f125b1509052a848235424132012000a08fde9247ac4a23c19491e3d288ed89447694a23b19491d80a88edea847435423a62491cb1208e4c644723492391a411ca4f08e1e9446ec4a2374a511bbd508d58a846a95423519411a25208cd890464c4a2304a511824f88c0c9446003022f014117b1508ad2a845665422b1aa115a5008a803845233622719a9138cd089de9444cc4a22619a91300d8899ea844a6542251aa1128ca08918784463482237a490fb12887d89043ec3e21f7aa10f31508792a843cc4821c7a410dbd28869894434c3e21a61e10d192886802443403c21762510aa52885527c42a64e21531f10a8d2885466042a03e21500c90a8cd883d26c41c94820b49a10524f88080603fe32a1fb31a0fc00c07dc0503e80281f23200f500d07a52903cc9341e50180f22500785e903c0c3e1df61e8efb0f077d2943be9421df31a8ef98c877c0683b66411d87aa0eb2550758ca83ac9341d57a50e9b12874cc6a3a63361d301b0e980c07498a83a09401cf61e8e724d873926a39c9341ce1950e700a873989039ac4a1cc4a70e624f8730c6a3983361cc6200e5bd2872187a39094a1c83250e418d8721e9438ec3d1c74a50e3992871cc6c38e01e1c700e0e3a4f071927c38a6421c519b0e1bd507058a83826341c04a40df3d286ed87a37632a1bb0150ddbd506e98a83749541ba31a0dc3d206c8c68360c401af31a0d7b1506ad890354c541a14aa0d099506846a83423401a001a0cfbd24675ea833865419c1aa0ce1920669e94330c4a1980150cc009065d89432ac4819549f0ca98a8654c5232a6281957a50ca312865127c32893d19449e0ca1928650c5432801e1947aa0c9b15064d2a83263341924a40c898f06458a831295418932a0c48d0062003830ef541854aa0c299506146683086481830120c08070605e922fe94a17e31b0bf3d285f587a2fa94a17d3250be98d85f403c2faf5417c62a0be31245ed8902f694917b4a40bd8cc85ecc782f4f4a1794a50bc99285e58942ee94a1773250bb98f85dd8942ea93e1753250ba98c05d46942ea33e1750270ba80f85d404c2eaf4a1743210ba01085d18942e633617301b0b98d285b526a2d8c3816b49b8b598d85ac06c2d694216a49b8b4a4b05a46542d202a1690210b300d85980222cd25016449a0b1c9405852802c001015f7ab0ae01085718ac2b603615b01a8ac80a456403a2b32501551a50aabd105512822a8f451537a20a9b10c54d2862a693f1539300a93d1453de8829e94314f4960a78ca853c05429e04c14c0200a60128521e9428cf441460210a32538514c5228af4a1444a70a218a45106502892501414a68a0c980501ec028096014002609e81004f52c027125613793009aa5804d526a26893413402b099bd584c5e88262342131021098c9584c1eac26095a13031489849584bdeac25e95a12f3148978ca04be4ac25cf5612e4ad09718a44b865025c02812e63009581804ae4c024ec60127030093bd504998a824c05412401b090015847806c23cc5611d62508e80d446405223201d11962a08c01504624a022a01d1157a20873104439e8a21af4410d621886b0fc43528621b26010c7a2884bd10425886212c3810949b88498d842406c2132601087b008431804224c020e9341079300830180419ea820a0541056260818100408068204c401004a007f01003f5eac1f0f4a0f87a207c31583e189c1f093e0f802107c01283dcc9c1ec6420f662507a99383d4c841ea01c0f592807931343ca4c01e2f600f14b0078a4d03c00a81dd2600ec7b007631803b00801d40340ea930072a5003918801c6f600e092b06fc980375ec01ba9420dc4a006e3d58369e941b4f440da62d06d3128368c841b40420da02b06cc9583618ac1b065a0d832106c495835d8ac1ae65a0d732106b8c7035e4ac1acc560d632d06b19083586381ac01c0d602606abd8034d8c01a69600d37a606931303492981a404c0d1930067bd1033408419b2560ca7ab0653d10328c841943420ca02106501583200941912600c77b0063a58031dea818b2600c17b0060b180305ea817ef560bd7a505ebd202f58b417ac560bd62705eb1282f587017a04c0bc02005e00d02f12981720340b893005b49802c9eac1632600ac92b05481582a0094150c560a732d053993829d8ac14c65a0a63270530c702998ac14ac4a0a532d052993829463814a01c0a57b0051018028a4c013c06009e02a04e003026a4c0130f6009803004c3d5025d8a812e0540950210470158230084118f5608b7a504580d822406a10e02908700e843b1502180a810d25008300e841bd502080a810525007d7a203e80d81d80540ec01d07500883ab1501d12a80e865507432a03a3d101cd2820e664107301b03900d01c80540e525007101a83880441c64a00e0f4b0707a48383d141c1e880e0c4307061f83830e41c18700e06370703198383d541bdea80dec4806f32a83799501bcc520dd25606d62b03699241b64ac0d8f5606c62d03618a41b24a20d725006b7a5835bd281ade880d6c4a06b4a7835a4b01acc560d632a06b015035bd581a80ac0d404a06a01303549401a5e880d2c4a06901f034bd541a1ea80d0c540684aa03424f81a1eac0cec4a06731b03398d419cc680ce62006718f033807819e4ac0ccc560664a40334958195eac0cac4a0654ab0329958194c6c0ca62006518f0328078195eac0c8f4a0647a203231581912b40c894a0640210323d5818d2ac0c69350637ab03131281880ac0c404a06201b0314940185e880c2c4a06149f030a4b01840840c002a06000e82f804417d8aa0bcc5405e4aa02f1950179e880bac4105d32082e81081700540b802805c92802d80a416c0220b6f5505a7aa02d2550168ca80b4c3805931b02c98d4164c680b233605901b02cc958160c900b12560577ab02bb15815d8700ae63505719b02b80d815c0ac0ac04a05601502b4940155e880ab2500547a582a3d24151e8a0a8f4405462582a310c15187e0a8c3905461c02a250c15127e0a893705449982a24b41512580a8f550537aa029b15414d8a80a694805332102949581458920a295605192b02831581412b40a0642050928827c94013de9609ef4a04f7a2027b13c13d89609ec3f04f61c827b0e013d29409e64f04f31b827988013c63c09e01e04f7ab0273d28139e8809c95604e32d027192813808409cf5604d62b026a5081358ac09805604c02502600f81324a0096f4404b61c025a52812c07c09725104a9280253d3c129e96094f4504a7a2025312812929e09494b04a4a182524fc12927c09492d04a4960251928128c6009434f04a1a58250d0c12867e09433e04a1958250c9c12862a09431404a01b02480a812403a09001104862a023a55011ccaa08e6540477a202330f811928408c9410464a0023190411806c08a02a045928022494010de96086f450437a2021b10c10d87e086c3904361c02198dc10cc6a0866330439288214940109e96084f4a0427a2021313c109896084c4a04261c82130e0108c6e0846350423198210cd810806c084f550417aa020b12010587c08265504132a020bd28100c5208125603f62b01fb0f00fd2b407e64903f92b01f3d580f8c5207cf5603d7a501e81580f409407a02603d92801e3d100f1894078c3e03c7aa81dbd500ed8a8076c3e03b4aa01dbd580e9e9407463603a31001d00780ea4ac072c5603962401cc9580e1eac070f4a0387a401c25580e0cac07063603831001c0c780e003c070f560377a501bbd100dd8ac06ec4a0377ab01b3d280d989c06c9560367ab01abd280d40ac06a04a03501e81a80f00d406c06b2500347a201a31280d187c06892c03401881a49440ce4a0066f4f0337a5819bd140cde88066c4a0334a5019a4f80ccc9e06664e03332181998f80ccc4006634f0331a58198d0c0cc67e06631f03318c8198c540cc6280672510329280193d3c0c9e96064f450327a201931280c987c06494f0324a5819250c0c927e06492d03249601919280c869e06434b0321a18190cfc0c867c06432b0321938190c540c862806402a03202101880a80c403a06001103062a817b1500bd2a805e65402f7a201731040b927c05c64202e32081719000b808405a02a02d9280163d540adea805695402b32a015b0e00a8c6a05433602a92b014a5200a64ac050f5602862b01430e00a0c6a05033602801b014015809c09404e03102701801380a809e4a004cf440260188134940095e9604af450257a2012b12c09588604ac3f02561c812b0e009528604a93f02549b812a4d809526604a92d025496012c9440924a0048f4b0247a50123d1009189e048c4b02461f81230f4091872048c380244a7812252c09129404893702449b01224cc09125a04892c02419501200a8091eaa046f5402362a811b15008d29004693e023625011190808a4ac042c490214ab010a4f0084cb404325602062b0101908081eac03ef4a01f7a200fa55807d29403ef5601e62b00f312807929c03cc5601d62500e815807409403a03e01d92800e3d1007187003894a01c49f00e494406e4a0036f4f01b7a580dbd1406de88036c4a01b4a780da52c06d28603693f01b49f00da4b406d25803664a01b31f00d8d3c06c69603634301b19f80d8cac06c64e03631501b18a00dc94406a4a0034f4f01a7a580d3d14069e88034c4f01a62580d310c06987e034c3901a61c00d2528068c9403463e01a1a780d0d3806868603433e01a19b80d0cc806862803403601a02100c80d806409e03004301801b80c00a406003a03001101862a80bb15005d2aa02e954017aae00b3d14059e8802cc4301662080b30fc05928602c94101649f80b5574056ab802b25601502100a80d80564a202925001402780a010c05006e0280110147aa809bd5004de8a026f440134aa809a55004eab80252570129288094940049eb2024c4f01261c00924dc04926a02463601201b0095574046ab802325601162d808b15c04529202355d010aae008495c0424ac0212500107ad8083d58041e9a020c5b01062b00830e004126e02093501031b0080cd804006c02155d00faae007c96c03e4ae01f25100f928007bd6c03deb401ef5600f7a7807bd3803de9401e05700f02b007812c03c09401e03600f01980780c803e4a201d25000e7a78073d2c039e8a01cf4400e027807012c03808601c03f00e01b80700cc039eaa01af5400d7a2806bd100358aa01ac5400d621806b0fc03587201ac3800daae006495c0324a201925000c7ab8063d3c031e96018f4500c7a2006316403129e01894300c4a100624b003065401802a00caae805d57002e4ac016c5b00b62b805b12402d872016c3800b4ad805a55c02eaba01555c00a92b805495802a4a0014f5b00a7ab8053d2c029e8a014f4400a62d805315802989a01495b00a4ab005250c02928401492c00a3150050ca802805401555d009aae004c96c0264ae013251009928004bd6c025eae012f560097a7804bd2c025e94012f450097a2004b16c0258ae012c4f009625804b0e402587001295b0094ab804a53c025296012042009aae80455700224b60112570089288044940021eb6010f560087a78043d100218b6010c56008627804310c021884010c410084ad804255802129e01094a00849600418a802065401002a008aae803d57001e4b600f257007928803c94001deb600ef570077a7803bd2c01de8a00ef4400762d803b16801d8ac00ec4f007627003b12801d88600ec4200761f003815c01c0ac00e04b007025003810801c07e00e03e0079288034940019e9e00cf4b0067a28033d1001989e00cc4b00662180330fc01987200cc38006027803012c01808600c03f00601b80300cc01a4a200b2500057a7802bd2c015e8a00af44005625002a53c01529600a94300549f802a4f801525a00a92c005327802992c014c8600a63f005315802989c014c4200a6200059288024940011e9e008f4b0047a28023d1001189e008c4b00462180230fc011872008c380044a5002193c010c9600864300431f80218f8010c6e008633004310802188001066c009251003928001bd3c00de96006f450037a2001b12800d87c00694f0034a5801a50c00d27e00692d003496001993c00cc9600664300331f80198ac00cc4e0066210033100018ca800c03c0072510029280013d3c009e96004f450027a2001313c009896004c4300261f80130e400987000494a00249f001193c008c9600464300231f80118dc008c660046210023100010cd800803c005251001928000bd3c005e96002f450017a2000b13c005896002c4300161f800b0e400587000294f0014a5800a50c00527e002937001499800a4b400525800263600119500080d800405400207f000 i
def f7Tags := dagTraceTagged f7Mask 97 (dagTagBases f7Stock 0x7cf3ff67ffffffdff31c78f1f787fc4f11424dda8f71cb9728e3256655031d9c933ae9c38869c11709883db515bef8e1c1070126489730008b31458d1885807a1c89d00212975d478c3005901aae00001407e07f81 0x7c1280077ec97bd9f21870e1f806bd240016cd920b30c99321f93585239509048a2aa942817f65186e30589401bae8c18476d026089730228af0418509d5e03a0489d00a12871c4588043f001bd90001b407e03f00 97) 10 f7Data
def f7States := dagTrace f7Mask f7Stock 10 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNodeFast f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 2067 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 10 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 2067 f7States f7Moves f7Links 0 token s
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
theorem f7Blk_2048 : treeBlock 2048 19 f7Check = true := by decide +kernel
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
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_2_256 : treeBlock 256 256 f7Check = true := @treeBlock_merge 256 128 128 f7Check f7Mrg_1_256 f7Mrg_1_384
theorem f7Mrg_2_512 : treeBlock 512 256 f7Check = true := @treeBlock_merge 512 128 128 f7Check f7Mrg_1_512 f7Mrg_1_640
theorem f7Mrg_2_768 : treeBlock 768 256 f7Check = true := @treeBlock_merge 768 128 128 f7Check f7Mrg_1_768 f7Mrg_1_896
theorem f7Mrg_2_1024 : treeBlock 1024 256 f7Check = true := @treeBlock_merge 1024 128 128 f7Check f7Mrg_1_1024 f7Mrg_1_1152
theorem f7Mrg_2_1280 : treeBlock 1280 256 f7Check = true := @treeBlock_merge 1280 128 128 f7Check f7Mrg_1_1280 f7Mrg_1_1408
theorem f7Mrg_2_1536 : treeBlock 1536 256 f7Check = true := @treeBlock_merge 1536 128 128 f7Check f7Mrg_1_1536 f7Mrg_1_1664
theorem f7Mrg_2_1792 : treeBlock 1792 256 f7Check = true := @treeBlock_merge 1792 128 128 f7Check f7Mrg_1_1792 f7Mrg_1_1920
theorem f7Mrg_3_0 : treeBlock 0 512 f7Check = true := @treeBlock_merge 0 256 256 f7Check f7Mrg_2_0 f7Mrg_2_256
theorem f7Mrg_3_512 : treeBlock 512 512 f7Check = true := @treeBlock_merge 512 256 256 f7Check f7Mrg_2_512 f7Mrg_2_768
theorem f7Mrg_3_1024 : treeBlock 1024 512 f7Check = true := @treeBlock_merge 1024 256 256 f7Check f7Mrg_2_1024 f7Mrg_2_1280
theorem f7Mrg_3_1536 : treeBlock 1536 512 f7Check = true := @treeBlock_merge 1536 256 256 f7Check f7Mrg_2_1536 f7Mrg_2_1792
theorem f7Mrg_4_0 : treeBlock 0 1024 f7Check = true := @treeBlock_merge 0 512 512 f7Check f7Mrg_3_0 f7Mrg_3_512
theorem f7Mrg_4_1024 : treeBlock 1024 1024 f7Check = true := @treeBlock_merge 1024 512 512 f7Check f7Mrg_3_1024 f7Mrg_3_1536
theorem f7Mrg_5_0 : treeBlock 0 2048 f7Check = true := @treeBlock_merge 0 1024 1024 f7Check f7Mrg_4_0 f7Mrg_4_1024
theorem f7Mrg_6_0 : treeBlock 0 2067 f7Check = true := @treeBlock_merge 0 2048 19 f7Check f7Mrg_5_0 f7Blk_2048
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 2067 f7States f7Moves f7Links 0) f7Stock 10 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c9Lower) c8Lower) c7Lower) c6Lower) c5Lower) c4Lower) c3Lower) c2Lower) c1Lower) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 11 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def raw7 : List (BitVec 128) := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000
]

def goal7 : BitVec 128 := 0xffffffeaffccf0c0ff00000000000000

def target7 : (Fin 7 → Bool) → Bool :=
  fun x : Fin 7 → Bool => (340282365257085323449308994597017354240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem hRaw7 : hcsCheckPow (fun r => (raw7.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem hGoal7 : hcsCheckPow (fun r => goal7.getLsbD r == target7 (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target7 t → 11 ≤ t := by
  intro t h
  have root : Lower (fullMask 128) (raw7.map BitVec.toNat) goal7.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) raw7 goal7 11 target7 hRaw7 hGoal7 root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 3]⟩,
  ⟨.or, [1, 3]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.and, [3, 4]⟩,
  ⟨.and, [10, 5]⟩,
  ⟨.or, [11, 6]⟩,
  ⟨.or, [7, 4]⟩,
  ⟨.and, [8, 9]⟩,
  ⟨.and, [13, 5]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.and, [16, 12]⟩
], 17⟩

set_option maxHeartbeats 0 in
theorem hWitnessEval : (witness.gates.foldl hcsStep raw7).getD witness.output 0 = goal7 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target7 11 := by
  have hfan : FanInTwo witness := by
    intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
    · exact ⟨Or.inr (Or.inl rfl), Nat.le_refl 2⟩
    · exact ⟨Or.inl rfl, Nat.le_refl 2⟩
  exact ⟨witness, hfan, Nat.le_refl 11, hcsWitnessEval raw7 goal7 witness target7 hfan hRaw7 hGoal7 hWitnessEval⟩

end PEqualNP.Outside.V_meta_113985__k11_aux

open PEqualNP.Outside.V_meta_113985__k11_aux in
theorem PEqualNP.Outside.V_meta_113985__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257085323449308994597017354240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257085323449308994597017354240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨upper, lower⟩
