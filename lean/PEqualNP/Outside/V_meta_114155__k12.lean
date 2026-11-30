import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114155__k12_aux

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

end PEqualNP.Outside.V_meta_114155__k12_aux
namespace PEqualNP.Outside.V_meta_114155__k12_aux.PackedRect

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

end PEqualNP.Outside.V_meta_114155__k12_aux.PackedRect
namespace PEqualNP.Outside.V_meta_114155__k12_aux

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

def e0Mask : Word := 0x1010101010101010101010101010101
def e0Goal : Word := 0x1010100010000000100000000000000
def e0Stock : List Word := [0x1000100010001000100010001000100, 0x1010000010100000101000001010000, 0x1010101000000000101010100000000, 0x1010101010101010000000000000000]
def e0Witnesses := unpackWitnesses e0Stock [28720, 290856, 552984, 831512]
def e0Cuts : List Bound := []
def e0Chart : Option RowChart := some ⟨[56, 88, 104, 112, 120, 56, 88, 104, 112, 120, 56, 88, 24, 40, 48, 72, 80, 96, 16, 64, 0, 32, 8, 24], rfl⟩
def e0Sample : DagSample := (0x181c0a070301c0c068141a0906824160a0580c1603038140e06038, 12)
def e0Links : DagLinks := dagLookupLinks 0xf20f20f20f20f20f20f20f20f20f20f20f20f20f20f20f20f01ee1ea2ea0e81e61e41e02de1dc1da1d81d42d40d40d21d01ce1cc1c82c61c41c21c01be1ba2b81b61b41b21b01ae1aa2aa0aa0aa0aa0aa0a249c39259208a48437a57436a56a06245c35254c34253c33253202a4034001 0x4962448624493244802447324463244563047624460244431843318456304593044624430184202441024403303d32442624413243f0183e018403303c324409303f6243e3183b00c3a00c3d3303c3243d6303c6243b3243a3183692c2c620183141500837624393303803037934333312f32528031230253692c2b620173141500835630323243403033931326342e626270311d019319302d318300242f9322e6322d628220251c0192c92c2b62016314150082a6302933026024289312763126334213261b31a259302432420018239322262521332203281a31a1f6301e6241900c1d6321c6261b3321a3261931c1892c1762016314150081492d1392c1262b11627106210f6200e32b0d3270c31f0b31b0a315093140802b070270601f0501b040130300f02009010080000f 12 5 12 7 1 7
def e0Data : Forest := fun i => decodeNode 6 18 0x324e00938624cc0933930bd892e018b989273249e4c2262484c62163071891b32468c61a3304c0c139344a4b106303c0c0f931398d0e93034090d932318c8c628324b0a620298c09330264c4863120cd089301cc90793219894633218ca0663015890563211898433210c98431c124b0262008c5020080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080403c0 i
def e0Tags := dagTraceTagged e0Mask 12 (dagTagBases e0Stock 0xff8fc7e3f1ff 0x770b83c1d0ee 12) 6 e0Data
def e0States := dagTrace e0Mask e0Stock 6 e0Data
def e0MoveCert : List (DagMoveRecord 128) := []
def e0Moves := dagMoves e0MoveCert
theorem e0Autos : DagMovesOK e0Mask e0Goal 128 e0Moves := dagMovesOfCheck (by decide +kernel)
def e0Check := dagCheckNodeFast e0Mask e0Goal e0Chart (dagKnownCloses e0Goal e0Cuts) 74 e0States e0Moves e0Links e0Sample e0Tags
def e0RootAt (token : Nat) : Bool :=
  let s := rootState e0Stock 6 token
  !dagAllowedRoot e0Witnesses s.2.1 || dagLocal e0Mask e0Goal e0Chart (dagKnownCloses e0Goal e0Cuts) s ||
  dagRef 74 e0States e0Moves e0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0RootAll : treeBlock 0 16 e0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0Blk_0 : treeBlock 0 32 e0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0Blk_32 : treeBlock 32 32 e0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0Blk_64 : treeBlock 64 10 e0Check = true := by decide +kernel
theorem e0Mrg_0_0 : treeBlock 0 64 e0Check = true := @treeBlock_merge 0 32 32 e0Check e0Blk_0 e0Blk_32
theorem e0Mrg_1_0 : treeBlock 0 74 e0Check = true := @treeBlock_merge 0 64 10 e0Check e0Mrg_0_0 e0Blk_64
theorem e0Roots : dagCheckRoots e0Mask e0Goal e0Chart (dagKnownCloses e0Goal e0Cuts) e0Witnesses (dagRef 74 e0States e0Moves e0Links 0) e0Stock 6 = true := e0RootAll
theorem e0Known : Known e0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e0Lower : Lower e0Mask e0Stock e0Goal 7 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e0Autos _ _ _ e0Known _ e0Roots e0Mrg_1_0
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
def e0Fact : Bound := (e0Mask, e0Stock, 7, e0Goal)

def e1Mask : Word := 0x10101010101010101010101010101010
def e1Goal : Word := 0x10101010100000001000000000000000
def e1Stock : List Word := [0x10001000100010001000100010001000, 0x10100000101000001010000010100000, 0x10101010000000001010101000000000, 0x10101010101010100000000000000000]
def e1Witnesses := unpackWitnesses e1Stock [30772, 292908, 555036, 833564]
def e1Cuts : List Bound := []
def e1Chart : Option RowChart := some ⟨[60, 92, 100, 108, 116, 124, 60, 92, 100, 108, 116, 124, 28, 44, 52, 76, 84, 36, 68, 12, 20, 4, 28, 44], rfl⟩
def e1Sample : DagSample := (0x1a1d0a874161b0986c12190886426170a85c0e170383c160f0683c, 12)
def e1Links : DagLinks := dagLookupLinks 0x119 0xe0f 3 1 4 2 1 3
def e1Data : Forest := fun i => decodeNode 1 5 0x33e i
def e1Tags := dagTraceTagged e1Mask 12 (dagTagBases e1Stock 0xff8fc7c3f33f 0x570a83c1d32e 12) 4 e1Data
def e1States := dagTrace e1Mask e1Stock 4 e1Data
def e1MoveCert : List (DagMoveRecord 128) := []
def e1Moves := dagMoves e1MoveCert
theorem e1Autos : DagMovesOK e1Mask e1Goal 128 e1Moves := dagMovesOfCheck (by decide +kernel)
def e1Check := dagCheckNodeFast e1Mask e1Goal e1Chart (dagKnownCloses e1Goal e1Cuts) 2 e1States e1Moves e1Links e1Sample e1Tags
def e1RootAt (token : Nat) : Bool :=
  let s := rootState e1Stock 4 token
  !dagAllowedRoot e1Witnesses s.2.1 || dagLocal e1Mask e1Goal e1Chart (dagKnownCloses e1Goal e1Cuts) s ||
  dagRef 2 e1States e1Moves e1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e1RootAll : treeBlock 0 16 e1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e1Blk_0 : treeBlock 0 2 e1Check = true := by decide +kernel
theorem e1Roots : dagCheckRoots e1Mask e1Goal e1Chart (dagKnownCloses e1Goal e1Cuts) e1Witnesses (dagRef 2 e1States e1Moves e1Links 0) e1Stock 4 = true := e1RootAll
theorem e1Known : Known e1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e1Lower : Lower e1Mask e1Stock e1Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e1Autos _ _ _ e1Known _ e1Roots e1Blk_0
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
def e1Fact : Bound := (e1Mask, e1Stock, 5, e1Goal)

def e2Mask : Word := 0x11111111000000001111111100000000
def e2Goal : Word := 0x11111110000000001100000000000000
def e2Stock : List Word := [0x10101010000000001010101000000000, 0x11001100000000001100110000000000, 0x11110000000000001111000000000000, 0x11111111000000000000000000000000]
def e2Witnesses := unpackWitnesses e2Stock [51296, 290864, 553000, 837668]
def e2Cuts : List Bound := []
def e2Chart : Option RowChart := some ⟨[56, 60, 100, 104, 112, 108, 116, 120, 124, 56, 60, 100, 96, 44, 48, 52, 40, 36, 32, 96, 44, 48, 52, 40], rfl⟩
def e2Sample : DagSample := (0x6070161b0c070301a05068160f0683c121905038180e0c064, 11)
def e2Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e2Data : Forest := fun i => decodeNode 1 5 0x1e i
def e2Tags := dagTraceTagged e2Mask 11 (dagTagBases e2Stock 0xf934d97b239 0x30304932238 11) 4 e2Data
def e2States := dagTrace e2Mask e2Stock 4 e2Data
def e2MoveCert : List (DagMoveRecord 128) := []
def e2Moves := dagMoves e2MoveCert
theorem e2Autos : DagMovesOK e2Mask e2Goal 128 e2Moves := dagMovesOfCheck (by decide +kernel)
def e2Check := dagCheckNodeFast e2Mask e2Goal e2Chart (dagKnownCloses e2Goal e2Cuts) 1 e2States e2Moves e2Links e2Sample e2Tags
def e2RootAt (token : Nat) : Bool :=
  let s := rootState e2Stock 4 token
  !dagAllowedRoot e2Witnesses s.2.1 || dagLocal e2Mask e2Goal e2Chart (dagKnownCloses e2Goal e2Cuts) s ||
  dagRef 1 e2States e2Moves e2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e2RootAll : treeBlock 0 16 e2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e2Blk_0 : treeBlock 0 1 e2Check = true := by decide +kernel
theorem e2Roots : dagCheckRoots e2Mask e2Goal e2Chart (dagKnownCloses e2Goal e2Cuts) e2Witnesses (dagRef 1 e2States e2Moves e2Links 0) e2Stock 4 = true := e2RootAll
theorem e2Known : Known e2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e2Lower : Lower e2Mask e2Stock e2Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e2Autos _ _ _ e2Known _ e2Roots e2Blk_0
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
def e2Fact : Bound := (e2Mask, e2Stock, 5, e2Goal)

def e3Mask : Word := 0x11111111111111110000000000000000
def e3Goal : Word := 0x11111110110000000000000000000000
def e3Stock : List Word := [0x10101010101010100000000000000000, 0x11001100110011000000000000000000, 0x11110000111100000000000000000000, 0x11111111000000000000000000000000]
def e3Witnesses := unpackWitnesses e3Stock [51296, 307280, 569416, 837700]
def e3Cuts : List Bound := []
def e3Chart : Option RowChart := some ⟨[88, 92, 100, 104, 112, 108, 116, 120, 124, 88, 92, 100, 96, 76, 80, 84, 72, 68, 64, 96, 76, 80, 84, 72], rfl⟩
def e3Sample : DagSample := (0xa070261b0c070301a0906826170a85c22190905828160c064, 11)
def e3Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e3Data : Forest := fun i => decodeNode 1 5 0x1e i
def e3Tags := dagTraceTagged e3Mask 11 (dagTagBases e3Stock 0xf934d97b239 0x30304932238 11) 4 e3Data
def e3States := dagTrace e3Mask e3Stock 4 e3Data
def e3MoveCert : List (DagMoveRecord 128) := []
def e3Moves := dagMoves e3MoveCert
theorem e3Autos : DagMovesOK e3Mask e3Goal 128 e3Moves := dagMovesOfCheck (by decide +kernel)
def e3Check := dagCheckNodeFast e3Mask e3Goal e3Chart (dagKnownCloses e3Goal e3Cuts) 1 e3States e3Moves e3Links e3Sample e3Tags
def e3RootAt (token : Nat) : Bool :=
  let s := rootState e3Stock 4 token
  !dagAllowedRoot e3Witnesses s.2.1 || dagLocal e3Mask e3Goal e3Chart (dagKnownCloses e3Goal e3Cuts) s ||
  dagRef 1 e3States e3Moves e3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e3RootAll : treeBlock 0 16 e3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e3Blk_0 : treeBlock 0 1 e3Check = true := by decide +kernel
theorem e3Roots : dagCheckRoots e3Mask e3Goal e3Chart (dagKnownCloses e3Goal e3Cuts) e3Witnesses (dagRef 1 e3States e3Moves e3Links 0) e3Stock 4 = true := e3RootAll
theorem e3Known : Known e3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e3Lower : Lower e3Mask e3Stock e3Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e3Autos _ _ _ e3Known _ e3Roots e3Blk_0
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
def e3Fact : Bound := (e3Mask, e3Stock, 5, e3Goal)

def d0Mask : Word := 0x11111111111111111111111111111111
def d0Goal : Word := 0x11111110110000001100000000000000
def d0Stock : List Word := [0x10101010101010101010101010101010, 0x11001100110011001100110011001100, 0x11110000111100001111000011110000, 0x11111111000000001111111100000000, 0x11111111111111110000000000000000]
def d0Witnesses := unpackWitnesses d0Stock [51296, 290864, 553000, 815128, 1093656]
def d0Cuts : List Bound := [e0Fact, e1Fact, e2Fact, e3Fact]
def d0Chart : Option RowChart := some ⟨[56, 60, 88, 92, 100, 104, 112, 108, 116, 120, 124, 56, 96, 28, 40, 44, 48, 52, 72, 76, 80, 84, 24, 68], rfl⟩
def d0Sample : DagSample := (0x5068241a0985c2a170486422190905828160385c0e0f0583c1a0f030580c0e05038180e0c064, 17)
def d0Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d0Data : Forest := fun i => decodeNode 1 2 0x0 i
def d0Tags := dagTraceTagged d0Mask 17 (dagTagBases d0Stock 0x1ff11cc7799ffbcffc79e1 0xee01883388eeb8bb879e0 17) 7 d0Data
def d0States := dagTrace d0Mask d0Stock 7 d0Data
def d0MoveCert : List (DagMoveRecord 128) := []
def d0Moves := dagMoves d0MoveCert
theorem d0Autos : DagMovesOK d0Mask d0Goal 128 d0Moves := dagMovesOfCheck (by decide +kernel)
def d0Check := dagCheckNodeFast d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) 0 d0States d0Moves d0Links d0Sample d0Tags
def d0RootAt (token : Nat) : Bool :=
  let s := rootState d0Stock 7 token
  !dagAllowedRoot d0Witnesses s.2.1 || dagLocal d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) s ||
  dagRef 0 d0States d0Moves d0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0RootAll : treeBlock 0 32 d0RootAt = true := by decide +kernel
theorem d0Blk_0 : treeBlock 0 0 d0Check = true := rfl
theorem d0Roots : dagCheckRoots d0Mask d0Goal d0Chart (dagKnownCloses d0Goal d0Cuts) d0Witnesses (dagRef 0 d0States d0Moves d0Links 0) d0Stock 7 = true := d0RootAll
theorem d0Known : Known d0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) e3Lower) e2Lower) e1Lower) e0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0Lower : Lower d0Mask d0Stock d0Goal 8 := by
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
  · simp only [d0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def d0Fact : Bound := (d0Mask, d0Stock, 8, d0Goal)

def d1Mask : Word := 0x44444444444444444444444444444444
def d1Goal : Word := 0x44444444444040404400000000000000
def d1Stock : List Word := [0x40404040404040404040404040404040, 0x44004400440044004400440044004400, 0x44440000444400004444000044440000, 0x44444444000000004444444400000000, 0x44444444444444440000000000000000]
def d1Witnesses := unpackWitnesses d1Stock [35906, 291890, 554026, 816154, 1084422]
def d1Cuts : List Bound := []
def d1Chart : Option RowChart := some ⟨[58, 62, 90, 78, 86, 70, 98, 106, 114, 94, 110, 102, 74, 82, 42, 46, 50, 54, 66, 26, 30, 14, 34, 38], rfl⟩
def d1Sample : DagSample := (0x17138345a251a82c5621188945a29168a456071383c3e170f86c3e251380c460d0e8543a190e88446, 18)
def d1Links : DagLinks := dagLookupLinks 0x119 0xe3001f 3 1 10 2 1 3
def d1Data : Forest := fun i => decodeNode 1 11 0x31883e i
def d1Tags := dagTraceTagged d1Mask 18 (dagTagBases d1Stock 0x3fe31287395dcee6fba47f1 0xbc21803194d4ae4eb243d0 18) 5 d1Data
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

def e4Mask : Word := 0x4040404040404040404040404040404
def e4Goal : Word := 0x4040404040000000400000000000000
def e4Stock : List Word := [0x4000400040004000400040004000400, 0x4040000040400000404000004040000, 0x4040404000000000404040400000000, 0x4040404040404040000000000000000]
def e4Witnesses := unpackWitnesses e4Stock [29746, 291882, 554010, 832538]
def e4Cuts : List Bound := []
def e4Chart : Option RowChart := some ⟨[58, 90, 98, 106, 114, 122, 58, 90, 98, 106, 114, 122, 26, 42, 50, 74, 82, 34, 66, 10, 18, 2, 26, 42], rfl⟩
def e4Sample : DagSample := (0x191c8a472151a8946a11188846225168a45a0d168343a150e8643a, 12)
def e4Links : DagLinks := dagLookupLinks 0x119 0xe0f 3 1 4 2 1 3
def e4Data : Forest := fun i => decodeNode 1 5 0x33e i
def e4Tags := dagTraceTagged e4Mask 12 (dagTagBases e4Stock 0xff8fc7c3f33f 0x570a83c1d32e 12) 4 e4Data
def e4States := dagTrace e4Mask e4Stock 4 e4Data
def e4MoveCert : List (DagMoveRecord 128) := []
def e4Moves := dagMoves e4MoveCert
theorem e4Autos : DagMovesOK e4Mask e4Goal 128 e4Moves := dagMovesOfCheck (by decide +kernel)
def e4Check := dagCheckNodeFast e4Mask e4Goal e4Chart (dagKnownCloses e4Goal e4Cuts) 2 e4States e4Moves e4Links e4Sample e4Tags
def e4RootAt (token : Nat) : Bool :=
  let s := rootState e4Stock 4 token
  !dagAllowedRoot e4Witnesses s.2.1 || dagLocal e4Mask e4Goal e4Chart (dagKnownCloses e4Goal e4Cuts) s ||
  dagRef 2 e4States e4Moves e4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e4RootAll : treeBlock 0 16 e4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e4Blk_0 : treeBlock 0 2 e4Check = true := by decide +kernel
theorem e4Roots : dagCheckRoots e4Mask e4Goal e4Chart (dagKnownCloses e4Goal e4Cuts) e4Witnesses (dagRef 2 e4States e4Moves e4Links 0) e4Stock 4 = true := e4RootAll
theorem e4Known : Known e4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e4Lower : Lower e4Mask e4Stock e4Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e4Autos _ _ _ e4Known _ e4Roots e4Blk_0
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
def e4Fact : Bound := (e4Mask, e4Stock, 5, e4Goal)

def e5Mask : Word := 0x5050505000000000505050500000000
def e5Goal : Word := 0x5050504000000000500000000000000
def e5Stock : List Word := [0x4040404000000000404040400000000, 0x5000500000000000500050000000000, 0x5050000000000000505000000000000, 0x5050505000000000000000000000000]
def e5Witnesses := unpackWitnesses e5Stock [50272, 290864, 553000, 836642]
def e5Cuts : List Bound := []
def e5Chart : Option RowChart := some ⟨[56, 58, 98, 104, 112, 106, 114, 120, 122, 56, 58, 98, 96, 42, 48, 50, 40, 34, 32, 96, 42, 48, 50, 40], rfl⟩
def e5Sample : DagSample := (0x6070151a8c070301a05068150e8643a111885038180e0c062, 11)
def e5Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e5Data : Forest := fun i => decodeNode 1 5 0x1e i
def e5Tags := dagTraceTagged e5Mask 11 (dagTagBases e5Stock 0xf934d97b239 0x30304932238 11) 4 e5Data
def e5States := dagTrace e5Mask e5Stock 4 e5Data
def e5MoveCert : List (DagMoveRecord 128) := []
def e5Moves := dagMoves e5MoveCert
theorem e5Autos : DagMovesOK e5Mask e5Goal 128 e5Moves := dagMovesOfCheck (by decide +kernel)
def e5Check := dagCheckNodeFast e5Mask e5Goal e5Chart (dagKnownCloses e5Goal e5Cuts) 1 e5States e5Moves e5Links e5Sample e5Tags
def e5RootAt (token : Nat) : Bool :=
  let s := rootState e5Stock 4 token
  !dagAllowedRoot e5Witnesses s.2.1 || dagLocal e5Mask e5Goal e5Chart (dagKnownCloses e5Goal e5Cuts) s ||
  dagRef 1 e5States e5Moves e5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e5RootAll : treeBlock 0 16 e5RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e5Blk_0 : treeBlock 0 1 e5Check = true := by decide +kernel
theorem e5Roots : dagCheckRoots e5Mask e5Goal e5Chart (dagKnownCloses e5Goal e5Cuts) e5Witnesses (dagRef 1 e5States e5Moves e5Links 0) e5Stock 4 = true := e5RootAll
theorem e5Known : Known e5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e5Lower : Lower e5Mask e5Stock e5Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e5Autos _ _ _ e5Known _ e5Roots e5Blk_0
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
def e5Fact : Bound := (e5Mask, e5Stock, 5, e5Goal)

def e6Mask : Word := 0x5050505050505050000000000000000
def e6Goal : Word := 0x5050504050000000000000000000000
def e6Stock : List Word := [0x4040404040404040000000000000000, 0x5000500050005000000000000000000, 0x5050000050500000000000000000000, 0x5050505000000000000000000000000]
def e6Witnesses := unpackWitnesses e6Stock [50272, 307280, 569416, 836674]
def e6Cuts : List Bound := []
def e6Chart : Option RowChart := some ⟨[88, 90, 98, 104, 112, 106, 114, 120, 122, 88, 90, 98, 96, 74, 80, 82, 72, 66, 64, 96, 74, 80, 82, 72], rfl⟩
def e6Sample : DagSample := (0xa070251a8c070301a0906825168a45a21188905828160c062, 11)
def e6Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e6Data : Forest := fun i => decodeNode 1 5 0x1e i
def e6Tags := dagTraceTagged e6Mask 11 (dagTagBases e6Stock 0xf934d97b239 0x30304932238 11) 4 e6Data
def e6States := dagTrace e6Mask e6Stock 4 e6Data
def e6MoveCert : List (DagMoveRecord 128) := []
def e6Moves := dagMoves e6MoveCert
theorem e6Autos : DagMovesOK e6Mask e6Goal 128 e6Moves := dagMovesOfCheck (by decide +kernel)
def e6Check := dagCheckNodeFast e6Mask e6Goal e6Chart (dagKnownCloses e6Goal e6Cuts) 1 e6States e6Moves e6Links e6Sample e6Tags
def e6RootAt (token : Nat) : Bool :=
  let s := rootState e6Stock 4 token
  !dagAllowedRoot e6Witnesses s.2.1 || dagLocal e6Mask e6Goal e6Chart (dagKnownCloses e6Goal e6Cuts) s ||
  dagRef 1 e6States e6Moves e6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e6RootAll : treeBlock 0 16 e6RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e6Blk_0 : treeBlock 0 1 e6Check = true := by decide +kernel
theorem e6Roots : dagCheckRoots e6Mask e6Goal e6Chart (dagKnownCloses e6Goal e6Cuts) e6Witnesses (dagRef 1 e6States e6Moves e6Links 0) e6Stock 4 = true := e6RootAll
theorem e6Known : Known e6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e6Lower : Lower e6Mask e6Stock e6Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e6Autos _ _ _ e6Known _ e6Roots e6Blk_0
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
def e6Fact : Bound := (e6Mask, e6Stock, 5, e6Goal)

def d2Mask : Word := 0x5050505050505050505050505050505
def d2Goal : Word := 0x5050504050000000500000000000000
def d2Stock : List Word := [0x4040404040404040404040404040404, 0x5000500050005000500050005000500, 0x5050000050500000505000005050000, 0x5050505000000000505050500000000, 0x5050505050505050000000000000000]
def d2Witnesses := unpackWitnesses d2Stock [50272, 290864, 553000, 815128, 1093656]
def d2Cuts : List Bound := [e0Fact, e4Fact, e5Fact, e6Fact]
def d2Chart : Option RowChart := some ⟨[56, 58, 88, 90, 98, 104, 112, 106, 114, 120, 122, 56, 96, 26, 40, 42, 48, 50, 72, 74, 80, 82, 24, 66], rfl⟩
def d2Sample : DagSample := (0x5068241a0945a29168446221188905828160345a0d0e8543a190e830580c0e05038180e0c062, 17)
def d2Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def d2Data : Forest := fun i => decodeNode 1 2 0x0 i
def d2Tags := dagTraceTagged d2Mask 17 (dagTagBases d2Stock 0x1ff11cc7799ffbcffc79e1 0xee01883388eeb8bb879e0 17) 7 d2Data
def d2States := dagTrace d2Mask d2Stock 7 d2Data
def d2MoveCert : List (DagMoveRecord 128) := []
def d2Moves := dagMoves d2MoveCert
theorem d2Autos : DagMovesOK d2Mask d2Goal 128 d2Moves := dagMovesOfCheck (by decide +kernel)
def d2Check := dagCheckNodeFast d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) 0 d2States d2Moves d2Links d2Sample d2Tags
def d2RootAt (token : Nat) : Bool :=
  let s := rootState d2Stock 7 token
  !dagAllowedRoot d2Witnesses s.2.1 || dagLocal d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) s ||
  dagRef 0 d2States d2Moves d2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2RootAll : treeBlock 0 32 d2RootAt = true := by decide +kernel
theorem d2Blk_0 : treeBlock 0 0 d2Check = true := rfl
theorem d2Roots : dagCheckRoots d2Mask d2Goal d2Chart (dagKnownCloses d2Goal d2Cuts) d2Witnesses (dagRef 0 d2States d2Moves d2Links 0) d2Stock 7 = true := d2RootAll
theorem d2Known : Known d2Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) e6Lower) e5Lower) e4Lower) e0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2Lower : Lower d2Mask d2Stock d2Goal 8 := by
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
  · simp only [d2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def d2Fact : Bound := (d2Mask, d2Stock, 8, d2Goal)

def d3Mask : Word := 0x50505050505050505050505050505050
def d3Goal : Word := 0x50505050504040405000000000000000
def d3Stock : List Word := [0x40404040404040404040404040404040, 0x50005000500050005000500050005000, 0x50500000505000005050000050500000, 0x50505050000000005050505000000000, 0x50505050505050500000000000000000]
def d3Witnesses := unpackWitnesses d3Stock [35908, 292916, 555052, 817180, 1084422]
def d3Cuts : List Bound := []
def d3Chart : Option RowChart := some ⟨[60, 62, 92, 78, 86, 70, 100, 108, 116, 94, 110, 102, 76, 84, 44, 46, 52, 54, 68, 28, 30, 14, 36, 38], rfl⟩
def d3Sample : DagSample := (0x17138385c261b02c5622190985c2a170a856071383c3e170f86c3e261380c460e0f0583c1a0f08846, 18)
def d3Links : DagLinks := dagLookupLinks 0x119 0xe3001f 3 1 10 2 1 3
def d3Data : Forest := fun i => decodeNode 1 11 0x31883e i
def d3Tags := dagTraceTagged d3Mask 18 (dagTagBases d3Stock 0x3fe31287395dcee6fba47f1 0xbc21803194d4ae4eb243d0 18) 5 d3Data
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
def d4Goal : Word := 0x550054004000400000000000000000
def d4Stock : List Word := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def d4Witnesses := unpackWitnesses d4Stock [35908, 298050, 581728, 836674, 1084422]
def d4Cuts : List Bound := []
def d4Chart : Option RowChart := some ⟨[70, 86, 98, 100, 112, 114, 116, 102, 118, 70, 86, 98, 96, 68, 82, 84, 66, 48, 50, 52, 54, 6, 22, 80], rfl⟩
def d4Sample : DagSample := (0x4864291c84462281c0c064301882c5622190a4562a1580c4621188c070211188846, 15)
def d4Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d4Data : Forest := fun i => decodeNode 1 6 0x3e i
def d4Tags := dagTraceTagged d4Mask 15 (dagTagBases d4Stock 0x7ffffd18a5922f9b37b 0x2eefac08a5820d8b15a 15) 5 d4Data
def d4States := dagTrace d4Mask d4Stock 5 d4Data
def d4MoveCert : List (DagMoveRecord 128) := []
def d4Moves := dagMoves d4MoveCert
theorem d4Autos : DagMovesOK d4Mask d4Goal 128 d4Moves := dagMovesOfCheck (by decide +kernel)
def d4Check := dagCheckNodeFast d4Mask d4Goal d4Chart (dagKnownCloses d4Goal d4Cuts) 1 d4States d4Moves d4Links d4Sample d4Tags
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
def d4Fact : Bound := (d4Mask, d4Stock, 6, d4Goal)

def d5Mask : Word := 0x55005500550055005500550055005500
def d5Goal : Word := 0x55005500550040005500000000000000
def d5Stock : List Word := [0x44004400440044004400440044004400, 0x50005000500050005000500050005000, 0x55000000550000005500000055000000, 0x55005500000000005500550000000000, 0x55005500550055000000000000000000]
def d5Witnesses := unpackWitnesses d5Stock [40012, 302154, 553000, 815128, 1088526]
def d5Cuts : List Bound := []
def d5Chart : Option RowChart := some ⟨[78, 58, 60, 62, 56, 88, 90, 92, 104, 106, 108, 94, 74, 76, 28, 30, 40, 42, 44, 46, 72, 24, 26, 14], rfl⟩
def d5Sample : DagSample := (0x94681713890580e1703c3e170f8345a0e0f0583c0c160343a150e81c4e0c0e0503825138984e, 17)
def d5Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d5Data : Forest := fun i => decodeNode 1 6 0x67e i
def d5Tags := dagTraceTagged d5Mask 17 (dagTagBases d5Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d5Data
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
def d6Goal : Word := 0x5554000040400000000000000000
def d6Stock : List Word := [0x4444000044440000444400004444, 0x5050000050500000505000005050, 0x5500000055000000550000005500, 0x5555000000000000555500000000, 0x5555000055550000000000000000]
def d6Witnesses := unpackWitnesses d6Stock [35908, 298050, 577632, 836674, 1084422]
def d6Cuts : List Bound := []
def d6Chart : Option RowChart := some ⟨[70, 78, 98, 100, 104, 106, 108, 102, 110, 70, 78, 98, 96, 68, 74, 76, 66, 40, 42, 44, 46, 6, 14, 72], rfl⟩
def d6Sample : DagSample := (0x4864251a84462241a0c064301881c4e22190944e261380c4621188c068211188846, 15)
def d6Links : DagLinks := dagLookupLinks 0x9 0x1f 2 1 5 1 1 3
def d6Data : Forest := fun i => decodeNode 1 6 0x3e i
def d6Tags := dagTraceTagged d6Mask 15 (dagTagBases d6Stock 0x7ffffd18a5922f9b37b 0x2eefac08a5820d8b15a 15) 5 d6Data
def d6States := dagTrace d6Mask d6Stock 5 d6Data
def d6MoveCert : List (DagMoveRecord 128) := []
def d6Moves := dagMoves d6MoveCert
theorem d6Autos : DagMovesOK d6Mask d6Goal 128 d6Moves := dagMovesOfCheck (by decide +kernel)
def d6Check := dagCheckNodeFast d6Mask d6Goal d6Chart (dagKnownCloses d6Goal d6Cuts) 1 d6States d6Moves d6Links d6Sample d6Tags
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
def d6Fact : Bound := (d6Mask, d6Stock, 6, d6Goal)

def d7Mask : Word := 0x55550000555500005555000055550000
def d7Goal : Word := 0x55550000554000005500000000000000
def d7Stock : List Word := [0x44440000444400004444000044440000, 0x50500000505000005050000050500000, 0x55000000550000005500000055000000, 0x55550000000000005555000000000000, 0x55550000555500000000000000000000]
def d7Witnesses := unpackWitnesses d7Stock [44116, 306258, 553008, 815128, 1092630]
def d7Cuts : List Bound := []
def d7Chart : Option RowChart := some ⟨[86, 58, 60, 62, 56, 88, 90, 92, 112, 114, 116, 94, 82, 84, 28, 30, 48, 50, 52, 54, 80, 24, 26, 22], rfl⟩
def d7Sample : DagSample := (0xa4701b158a0580e1703c3e1b0f8345a0e0f0683c0c160343a190e82c560c0e0603829158a856, 17)
def d7Links : DagLinks := dagLookupLinks 0x119 0x2c1f 3 1 5 2 1 3
def d7Data : Forest := fun i => decodeNode 1 6 0x67e i
def d7Tags := dagTraceTagged d7Mask 17 (dagTagBases d7Stock 0x1e4938db61ffb176269c73 0x1400344920db2176239c72 17) 5 d7Data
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

def d8Mask : Word := 0x55555555000000005555555500000000
def d8Goal : Word := 0x55555554000000005500000000000000
def d8Stock : List Word := [0x44444444000000004444444400000000, 0x50505050000000005050505000000000, 0x55005500000000005500550000000000, 0x55550000000000005555000000000000, 0x55555555000000000000000000000000]
def d8Witnesses := unpackWitnesses d8Stock [50272, 313440, 553008, 815144, 1098786]
def d8Cuts : List Bound := []
def d8Chart : Option RowChart := some ⟨[56, 58, 60, 62, 98, 100, 104, 112, 106, 108, 110, 102, 96, 42, 44, 46, 48, 50, 52, 54, 40, 34, 36, 38], rfl⟩
def d8Sample : DagSample := (0x6462301c0c068141a05c3e1b0f84c66160f0683c12190543a190e84462140e0603830190c062, 17)
def d8Links : DagLinks := dagLookupLinks 0x119 0x301f 3 1 5 2 1 3
def d8Data : Forest := fun i => decodeNode 1 6 0x87e i
def d8Tags := dagTraceTagged d8Mask 17 (dagTagBases d8Stock 0x1e4934db61edb03f051c71 0xc00384920c9203f011c70 17) 5 d8Data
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

def e7Mask : Word := 0x550055005500550000000000000000
def e7Goal : Word := 0x550054004000400000000000000000
def e7Stock : List Word := [0x440044004400440000000000000000, 0x500050005000500000000000000000, 0x550000005500000000000000000000, 0x550055000000000000000000000000]
def e7Witnesses := unpackWitnesses e7Stock [35908, 298050, 581728, 836674]
def e7Cuts : List Bound := []
def e7Chart : Option RowChart := some ⟨[70, 86, 98, 100, 112, 114, 116, 102, 118, 70, 86, 98, 96, 68, 82, 84, 66, 80, 64, 96, 68, 82, 84, 66], rfl⟩
def e7Sample : DagSample := (0xa472281c0c06430188886429158a85621188c070211188846, 11)
def e7Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e7Data : Forest := fun i => decodeNode 1 5 0x1e i
def e7Tags := dagTraceTagged e7Mask 11 (dagTagBases e7Stock 0xf998d0b9cbb 0x3098c028c2a 11) 4 e7Data
def e7States := dagTrace e7Mask e7Stock 4 e7Data
def e7MoveCert : List (DagMoveRecord 128) := []
def e7Moves := dagMoves e7MoveCert
theorem e7Autos : DagMovesOK e7Mask e7Goal 128 e7Moves := dagMovesOfCheck (by decide +kernel)
def e7Check := dagCheckNodeFast e7Mask e7Goal e7Chart (dagKnownCloses e7Goal e7Cuts) 1 e7States e7Moves e7Links e7Sample e7Tags
def e7RootAt (token : Nat) : Bool :=
  let s := rootState e7Stock 4 token
  !dagAllowedRoot e7Witnesses s.2.1 || dagLocal e7Mask e7Goal e7Chart (dagKnownCloses e7Goal e7Cuts) s ||
  dagRef 1 e7States e7Moves e7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e7RootAll : treeBlock 0 16 e7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e7Blk_0 : treeBlock 0 1 e7Check = true := by decide +kernel
theorem e7Roots : dagCheckRoots e7Mask e7Goal e7Chart (dagKnownCloses e7Goal e7Cuts) e7Witnesses (dagRef 1 e7States e7Moves e7Links 0) e7Stock 4 = true := e7RootAll
theorem e7Known : Known e7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e7Lower : Lower e7Mask e7Stock e7Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e7Autos _ _ _ e7Known _ e7Roots e7Blk_0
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
def e7Fact : Bound := (e7Mask, e7Stock, 5, e7Goal)

def e8Mask : Word := 0x5555000055550000000000000000
def e8Goal : Word := 0x5554000040400000000000000000
def e8Stock : List Word := [0x4444000044440000000000000000, 0x5050000050500000000000000000, 0x5500000055000000000000000000, 0x5555000000000000000000000000]
def e8Witnesses := unpackWitnesses e8Stock [35908, 298050, 577632, 836674]
def e8Cuts : List Bound := []
def e8Chart : Option RowChart := some ⟨[70, 78, 98, 100, 104, 106, 108, 102, 110, 70, 78, 98, 96, 68, 74, 76, 66, 72, 64, 96, 68, 74, 76, 66], rfl⟩
def e8Sample : DagSample := (0x946a241a0c06430188886425138984e21188c068211188846, 11)
def e8Links : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def e8Data : Forest := fun i => decodeNode 1 5 0x1e i
def e8Tags := dagTraceTagged e8Mask 11 (dagTagBases e8Stock 0xf998d0b9cbb 0x3098c028c2a 11) 4 e8Data
def e8States := dagTrace e8Mask e8Stock 4 e8Data
def e8MoveCert : List (DagMoveRecord 128) := []
def e8Moves := dagMoves e8MoveCert
theorem e8Autos : DagMovesOK e8Mask e8Goal 128 e8Moves := dagMovesOfCheck (by decide +kernel)
def e8Check := dagCheckNodeFast e8Mask e8Goal e8Chart (dagKnownCloses e8Goal e8Cuts) 1 e8States e8Moves e8Links e8Sample e8Tags
def e8RootAt (token : Nat) : Bool :=
  let s := rootState e8Stock 4 token
  !dagAllowedRoot e8Witnesses s.2.1 || dagLocal e8Mask e8Goal e8Chart (dagKnownCloses e8Goal e8Cuts) s ||
  dagRef 1 e8States e8Moves e8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e8RootAll : treeBlock 0 16 e8RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e8Blk_0 : treeBlock 0 1 e8Check = true := by decide +kernel
theorem e8Roots : dagCheckRoots e8Mask e8Goal e8Chart (dagKnownCloses e8Goal e8Cuts) e8Witnesses (dagRef 1 e8States e8Moves e8Links 0) e8Stock 4 = true := e8RootAll
theorem e8Known : Known e8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e8Lower : Lower e8Mask e8Stock e8Goal 5 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ e8Autos _ _ _ e8Known _ e8Roots e8Blk_0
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
def e8Fact : Bound := (e8Mask, e8Stock, 5, e8Goal)

def d9Mask : Word := 0x55555555555555550000000000000000
def d9Goal : Word := 0x55555554554040400000000000000000
def d9Stock : List Word := [0x44444444444444440000000000000000, 0x50505050505050500000000000000000, 0x55005500550055000000000000000000, 0x55550000555500000000000000000000, 0x55555555000000000000000000000000]
def d9Witnesses := unpackWitnesses d9Stock [35908, 298050, 569424, 831560, 1098818]
def d9Cuts : List Bound := [e3Fact, e6Fact, e7Fact, e8Fact]
def d9Chart : Option RowChart := some ⟨[70, 78, 86, 88, 90, 92, 98, 100, 104, 112, 108, 106, 96, 76, 82, 84, 74, 80, 72, 66, 68, 64, 96, 76], rfl⟩
def d9Sample : DagSample := (0x2a190986429188a070251a8c070301a0c06430188906826170a85c29158a85622190945a29168944e26138846224160a058211188846, 24)
def d9Links : DagLinks := dagLookupLinks 0x941282504a0941282504a094128250424840e91d03a0648c8190320548a81502a054089018001 0x1ac38664b1762050c51ac38624b166204cc519c38624b1562048c517c385a4b1562044c514c384e4b1262044c510c393f0e0e937364b0c6372d8aca62024cdc832b1cc7c6314140dc402b0c07c201304020001f 11 5 12 5 1 7
def d9Data : Forest := fun i => decodeNode 4 16 0xc38ec38b92cbc38792c76207c38292c262023142c391c381937192c1637162b16201337132b131f13141037102b101f10131008101f0 i
def d9Tags := dagTraceTagged d9Mask 24 (dagTagBases d9Stock 0xffc210143d8c0a71ecc13e63288df3 0x78000b01c84486168c036212809d2 24) 7 d9Data
def d9States := dagTrace d9Mask d9Stock 7 d9Data
def d9MoveCert : List (DagMoveRecord 128) := []
def d9Moves := dagMoves d9MoveCert
theorem d9Autos : DagMovesOK d9Mask d9Goal 128 d9Moves := dagMovesOfCheck (by decide +kernel)
def d9Check := dagCheckNodeFast d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) 27 d9States d9Moves d9Links d9Sample d9Tags
def d9RootAt (token : Nat) : Bool :=
  let s := rootState d9Stock 7 token
  !dagAllowedRoot d9Witnesses s.2.1 || dagLocal d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) s ||
  dagRef 27 d9States d9Moves d9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9RootAll : treeBlock 0 32 d9RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Blk_0 : treeBlock 0 27 d9Check = true := by decide +kernel
theorem d9Roots : dagCheckRoots d9Mask d9Goal d9Chart (dagKnownCloses d9Goal d9Cuts) d9Witnesses (dagRef 27 d9States d9Moves d9Links 0) d9Stock 7 = true := d9RootAll
theorem d9Known : Known d9Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) e8Lower) e7Lower) e6Lower) e3Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9Lower : Lower d9Mask d9Stock d9Goal 8 := by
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
  · simp only [d9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def d9Fact : Bound := (d9Mask, d9Stock, 8, d9Goal)

def c0Mask : Word := 0x55555555555555555555555555555555
def c0Goal : Word := 0x55555554554040405500000000000000
def c0Stock : List Word := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def c0Witnesses := unpackWitnesses c0Stock [35908, 298050, 553008, 815144, 1077272, 1346566]
def c0Cuts : List Bound := [e0Fact, d0Fact, d1Fact, d2Fact, d3Fact, d4Fact, d5Fact, d6Fact, d7Fact, d8Fact, d9Fact]
def c0Chart : Option RowChart := some ⟨[56, 58, 60, 62, 70, 78, 86, 88, 90, 92, 98, 100, 96, 76, 82, 84, 74, 42, 44, 46, 48, 50, 52, 54], rfl⟩
def c0Sample : DagSample := (0x260e0a838250e0a438301604838110e034580e160a864261901038080e04038261a0a870291189446251a0a4702a1189846291886070241a0a07025188506826170a85c25168486422190a45a11188905821188a058301c0c0680c1603c3e170f86c3e30190c0620b158383c160f0683c29158a85607138343a150e8643a25138984e031183038140e06038211188846, 64)
def c0Links : DagLinks := dagLookupLinks 0x8844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088440884408844088401883c188342883408830188300882c188281882808828088280882808828088280882418824088240882408824088201881c18818188141881408810188100880c1880818808088080880418804087fc287f8187f8087f0287ec187e8187e8087e4187e4087e0187dc187dc087dc087dc087dc087dc087dc087dc087d8187d4187d4087d4087d4087d0187cc187c8187c4187c4087c4087c0187c0087c0087c0087c0087c0087bc187b8187b4187b4087b4087b4087b0187b0087a8287a4187a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a4087a01879c187942879408790187900878c187881878808788087880878808788087880878418784087840878408780187800877c18778187741877408770187700876c18768187680876808764187640875c2875818758087502874c18748187480874418744087401873c1873c0873c0873c0873c08738187380873808738087341873408734087301872c18728187280872418724087240872018720087200872008720087200871c18718187141871408714087140871018710087082870418704087040870408704087040870408704086f8386f4186f0186ec186e0386dc186d8186d4186d0186d0086d0086cc186cc086cc086c8186c8086c8086c4186c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c4086c0186c0086c0086c0086c0086c0086bc186bc086bc086b4286b4086b4086b4086b4086b4086b4086b4086b4086b4086b4086b4086b4086b4086b4086b0186ac186ac086ac086ac086ac086a8186a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a8086a4186a0186a0086a0086a0086a00869c1869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c0869c08698186980869808698086980869808694186940869408694086940868c2868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868c0868818684186840868018680086800868008680086800868008680086800867c1867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867c0867818674186740867018670086700867008670086700867008670086700866c1866c0866c0866c0866c0866c0866c0866818664186601865c1865818654186501865008650086500865008650086500865008650086500865008650086500865008650086500865008650086500865008650086500865008650086500865008650086500864c18648186480864808648086480864808648086480864418644086440864408644086440864408640186400864008640086400864008640086400863438634086340863408634086340863408634086340862c2862c0862428620186200861c185fc885f8185d8885d8085d8085d8085d8085d8085d8085d8085d8085d8085d8085d0285d0085d0085c8285c8085c8085c8085c8085c8085c8085c8085c8085c8085c8085c8085c0285c0085bc185b8185b8085b0285a8285a8085a8085a8085a4185a4085a4085a01859c1859c0859818598085980859808598085980859808594185940859408594085901859008590085900859008590085900858c1858c0858c08588185802857c1857c0857c085703857008570085700856c1856818568085680856028558285580855808558085541855408554085501854c1854c08548185480854808548085480854808548085402853c1853c0853c0853428530185300853008530085300853008530085300852c1852c0852c0852c08528185280852808528085280852808528085241852408524085201851828514185140851408508385080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850808508085080850418500184fc184f8184f8084f8084f8084f0284f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084f0084ec184e8184e8084e8084e4184e0184e0084e0084e0084e0084d8284d8084d8084d8084d8084d8084d4184d0184d0084cc184cc084cc084c8184c8084c8084c0284c0084b8284b8084b0284b0084a8284a8084a8084a8084a4184a4084a4084a01849c1849c08498184941849408494084901849008490084900849008490084900849008490084900849008490084900848c1848c0848c08488184880848808488084880848808488084880848808488084880848808488084880848418484084840848408484084840848408484084840848408480184800847c184781847808474184740847408474084701846c1846c0846c0846c08468184641846018460084600845c1845c08458184502844c1844c0844c0844c0844c0843c4843818434184301842828420284200842008410484100840c18404283f8383e8483e4183dc283d8183d8083d8083d8083d8083d8083d8083d8083d0283cc183c8183c4183c0183bc183b4283b4083b4083b0183ac183ac083a8183a4183a40839c2839c0839c08390383900839008390083900838438384083840837c28378183741836c28364283640836408364083640836408358383541835408354083501834c18348183402832c583281831c3831428314083140831018310083100831008310083100830c1830c0830c0830c08308183080830808308082f8482f8082f8082f4182e8382e0282dc182d4282d0182c8282c4182bc282b8182b8082b4182ac2829c482903828c1828428280182800828008280082800828008280082800828008278282741826c2826818264182601825c182542825018250082500824c18248182480824418240182382823808238082380822c3822c0822c0822c0822c08224282201821828218082180820c382081820418200181fc181fc081fc081fc081fc081fc081fc081f0381e8281e4181e4081e4081e0181d4381d0181cc181c8181c0281ac581ac0819c4819c081942817c6817c0817c081742817408170181700816c1816c0816c08168181602815c1815c0815c0815c0815c08158181580814c3814c0814c0813c4813c0813c08138181302812c18124281201811828114181101810c1810c0810c0810c0810c0810038100080fc180f8180f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f8080f4180f4080f4080f4080f4080f4080f4080f4080f4080f4080f0180f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080f0080ec180e8180e4180e0180e0080e0080e0080e0080e0080e0080d8280d8080d8080d8080d8080d8080d8080d8080d8080d8080d8080d8080d8080d4180d0180d0080d0080cc180c8180c8080c8080c8080c8080c8080c8080c8080c8080c0280c0080bc180b8180b8080b8080b4180b4080b4080b0180b0080a8280a8080a0280a00809828098080902809008090080900808c1808c0808c0808818088080841808018080080800807c18078180780807808078080780807808078080780807808078080780807808078080741807408074080701807008070080700807008070080700807008070080700807008070080700806c1806c0806c0806c0806c0806c0806c0806c0806c0806c0806818068080680806418060180600805c1805c0805c0805c0805818054180540805408054080501804c180481804808048080441804408040180382803418034080340803408024480201801c180142800c2800c0800c07ffc47ffc07ff817ff807ff417fec27fe037fd047fcc17fc427fc017fc007fc007fc007fc007fc007fc007fc007fb827fb417fb017fac17fa817fa027f9c17f9c07f9c07f9817f9417f9407f8c27f8c07f8c07f8c07f8c07f8c07f8037f8007f7c17f7817f7807f6c37f6c07f6c07f6427f6017f5c17f5427f4c27f4c07f4c07f4c07f4c07f4c07f4037f3c17f3c07f3c07f3817f3417f2c27f1857f1417f1017f0437efc27efc07efc07efc07ef817ef807ef807ef807ef807ef417ef407ef407ef407ef017ef007ef007ef007ee047ee007ee007edc17ed037ec827ec417ebc27eb817eb027eac17ea427ea017ea007e9c17e9427e8447e7837e7417e6c27e6817e6807e6807e6807e6807e6807e6807e6807e6807e6027e5c17e5427e5017e4c17e4817e4027e3c17e3817e3807e3807e3417e3017e2827e2807e2807e2807e2807e2807e2807e2027e1c17e1427e1407e1407e0837e0807e0417e0017e0007df437df017dec17de817de417de407de407de407de407de407de407dd837dd027dcc17dcc07dcc07dc817dbc37db817db417dac27d9857d9417d9407d8447d8407d7c27d6467d6407d6407d5c27d5c07d5c07d5817d5417d5407d5407d5017d4827d4417d4407d4407d4407d4407d4017d4007d3437d3407d3407d2447d2407d2407d2017d1827d1417d0c27d0817d0027cfc17cf817cf417cf407cf407cf407cf407ce837ce807ce417ce017ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007ce007cdc17cdc07cdc07cdc07cdc07cdc07cdc07cdc07cdc07cdc07cd817cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd807cd027cc827cc807cb067c9867c8847c7c37c7c07c7037c7007c6437c4c67c3467c2447c1837c1807c0c37c0c07c0037c0007bf827bf027be827be027be007bd827bd027bc827bc027bc007bc007bbc17bb817bb807bb807bb807bb807bb807bb807bb807bb807bb807bb807bb807bb417bb017bb007bac17ba817ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba807ba027b9827b9807b9807b9807b9807b9807b8c37b8c07b8c07b8817b8417b8017b8007b7827b7417b7407b6c27b6427b6017b4c57b4817b4417b4017b3827b3807b3807b3807b3027b3007b3007b3007b2827b2027b0867af067ad087ac437aa097aa007a8087a7c17a54a7a5017a28a7a1c37a1817a1417a1407a1017a1007a1007a0827a0807a0807a0807a00279fc179f4279f0179f0079c0c79c0079b8279ac379985798847978479780797807970279700796827964179601795c1795c07958179541794c27948179441794407940179400793c1793c0793c079246791447914078f4878e8378c0a78a4778a0178a0078982789417894078901788c17884278801787c1787c07878178702783cd783c078381783807838078206781047810077f0877e4377bca77a07779c1779c0779c0779c0779c0779c0779c0779c0779c07798177980779807798077941778c27788177802775c97754277540774c2774c0774c0772c8772c0770c8770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770c0770427704077040770407704077040770407704077040770407704077040770407704077040770407704077040770407704076f8376f8076f8076f8076f8076f8076f8076f4176f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f4076f0176ec176e8176e8076e8076e8076e8076dc376dc076d8176d4176d4076d4076d4076d0176d0076d0076c8276c4176c4076c4076bc276b4276b01769c5769817694176901768827688076880768807680276800768007680076782767027658676406762087614375f0975d0875cc175a4a75a017578a757807578075741756c2756c07568175680754c7754c075403753c17538175380753417534075340752c2752c0752c0752817528075202751827510275082750807500274f8274f8074f8074f0274ec174e4274e0174e0074b0c74b0074b0074a8274a80749c374942748057470474604745827454174501744c1744c0744c0744c0744c074442744407440174400743c17438174341742c27428174241742407420174200741c1741c0741c0741c07404673f4473f4073d4873d0173d0073c8273c0273a0873943736ca736c073507734c1734427340173400733c17338173341732c2732817324173240732017318272e4d72e4072e0172e0072e0072e0072c8672b8472b80729887294172940728c27284272648725837230a723007214772101720c172081720417200171fc171f8171f8071f0271ec171e8171dc371d8171cc371c8171c4171bc27190b71882715cb71581715417154071540715407154071540714c2714c0714c07130771282712027120071200712007114371101710c1710c07108170f0670ec170e8170d4570d0170c43709ca709c0706cc706c0703cc70342702c2702c0702c070281701c3701c070046700016ffc16fe856fe416fd836fcc36fb856fac36f84a6f8406f54c6f5406f24c6f2406f2406f2406f1c26f1c06f1c06f1c06f1426eeca6ed076ecc16e98d6e9806e70a6e6826e1946df0a6de436ddc26dd036dc436dac66d9c46d8c46d7856d5c76d5816d4456d2876d1c36d1c06d1426cfc66ce466ce016cdc16cacc6cac06cac06c9c46c9036c8c16c8426c7c26c7426c6836c5456c4c26c14e6c0836c0026c0006bf436bf406bf406bec26be036bcc56bb856bb806b9c76b9c06b8076b6c56b44a6b2876b1066b1006b1006b0046af436af016ae046ad826ad026ac826abc36aa856aa026a68e6a5c36a5426a4446a14c6a1406a0836a0806a0806a00269f4369e0569cc569cc069b0769b0069947698056958a693c7692466924069240692406924069240692406924069240691c26914269140691406914069140691406914069101691006910069100690c1690426900168f8268d4968d0168c8268c8068c0268b8268b8068b80689886898068788687806878068780687026870068682686026860068543684c26848168480682c7682c068107681006810068100681006810068100681006810068100681006810068100681006810068100681006810068100680826808068080680806800268000680006800068000680006800068000680006800068000680006800068000680006800068000680006800068000680006800067f4367f4067f4067f4067f4067f4067f4067f0167f0067f0067f0067f0067f0067f0067ec167e4267e4067e0167e0067c4767bc267bc067b4267b4067b4067b4067ac267ac067a8167a806788867841678406764867640676406764067601675826758067580675806758067580674c3674c0674c067385673806738067380673806738067341673016730067300673006730067300673006730067300673006730067300673006730067300673006730067300673006730067300673006730067300673006730067282672806728067280672806728067280672806728067280672806728067280672806728067280672806728067280672806728067280672806728067280672806728067280672806728067280672806728067241670c6670816700266fc166f4266dc666d4266c8366c4166c4066bc266b8166a06669c16688566880668026678266780667806678066780667806674166740667406674066740667016658666541664c2664816640266286662026618266102660436600165f8265f8065f4165dc665d8165c4565c0165bc165b0365ac165ac065a03658c5658426570565700657006558665445653c26538165302651866510264fc564fc064fc064f4264ec264ec064e4264e4064e4064e4064e4064e4064e0164d8264d0264d0064cc164cc064cc064cc064cc064c8164c4164c0164bc164bc064b8164b8064b4164b4064b0164a0464a00649c164981649806498064941647c6647c0647816474164701646c1646c0646c0646816464164601645826458064541644c2644816444164401643c16428564280642806428064280642806428064280642806424164240642016408664041640406400163fc163f8163f8063f4163f4063f0163ec163e8163e0263e0063dc163d4263d0163cc163c8163c4163b0563a8263a02639c16398163902639006370863643636016354363483634416338363380633806318863102630436300162fc162f8162f0262d8662bc762bc062bc062bc062bc062bc062bc062bc062bc062b8162b8062b4162b4062a44629056284362840628406280162743627406270162700626c1626c06264262601625c1625426250162500624046238262302621c562181621026200461ec561e8161e8061dc361d4261bc66194a6158f61580615806154161501615006150061500614c16144261440613c26138161284611c361181611806114161101611006100460f8260f0260e8260d0660c8260b8460b416080d6080060782606c3605c4605426050160404603c1603c0603c0603c0603c0603c06038160302603006030060300602c16010760082600415ff445fe445fc875fc415fc015fc005fb825fac35fa815f9065f9005f8c15f7c45f6855f5c35f5c05f5c05f5c05f5815f4c35f4c05f4c05f4c05f4c05f4815f3c35f3c05f3c05f3815f3805f3415f3405f2c25f2815f2415f2015f1825f1415f1405f0445efc25ef425ee055edc15ed425ecc25ec425eb445eb015ea825e9845e8455e7835e7025e6c15e6c05e5465e2ca5df0f5dec15ddc45dd815dcc35dbc45db815db805db415db015db005db005db005dac15da815d9845d9025d8825d8025d6865d6025d5825d4c35d4c05d3c45d3815d04d5ce485ce405cd445ccc25cc815cb845cb805cb805cb805cb805cb415cb405cb015c9475c8c25c8815c8025c7435c7405c7015c6045c5045c3475c3015c2c15c2815c1065c1005c0825bfc35bf425be835be805bdc35bd035bd005bd005bb085bb005bb005bac15ba815ba805ba805ba805ba805ba805ba805ba805ba025ba005ba005ba005ba005ba005ba005b9c15b9c05b9815b9415b9405b9015b8c15b8c05b8815b6c75b6815b6805b6415b6405b6015b6005b5825b5805b5025b5005b3085b3005b3005b3005b2c15b2815b2805b2805b2805b2805b2805b2025b2005b2005b1435b1405b1405b1405b1405b1405b1405b1405b1015b0c15b0c05b0815b0805b0415b0015b0005afc15ae075adc15ad815ad805ad415ad015ad005acc15acc05ac425abc25abc05abc05a9c85a9815a9415a9015a9005a8825a8415a8405a7c25a7425a7015a6045a5c15a5815a4845a4805a4805a2885a2025a1045a0c15a0815a04159e8759e8059e8059e8059e8059e4159e0159e0059dc159dc059dc059dc059dc059dc059d4259d4059d4059c8359c8059c4159c0159c0059b4359b4059b4059b4059b4059b4059b4059ac259a8159a0259a005998259941598c259881597c3597c0597425974059701596c1596c0596c0596c0596c0596c0596c0596c0596c05968159506594c15944259401593825920659182590c359081590805900258fc158e8558e4158cc658cc058c4258bc258bc058bc058bc058bc058bc058b8158b8058b8058b8058b8058b41589c65898158902588c158842586c658642585c2585425848358441583c2583c058381582455820158086580415800157f4357f0157f0057e4357d0557c8257b4557b4057b40579c65788557802577c157742576055758257406574005740057382573025730057282572805728057280572805728057241571c257142571405710157100571005710057100570c15708157041570015700056fc156fc056f8156f8056f4156e4456e4056e0156dc156dc056dc056d8156c0656c0056bc156b8156b4156b0156b0056b0056ac156a8156a41569c2569c05698156902568c1568815684156705566c1566c0566c0566c0566c0566c0566c0566c0566c0566815668056641564c656481564805644156401563c1563c056381563805634156301562c1562425624056201561825614156101560c155f8555f4155ec255e4255e0155dc155d4255d4055b4855a8355a4155983558c355881557c3557c0557c0555c855542554835544155401553c1552465508755002550005500055000550005500055000550005500054fc154fc054f8154f8054e8454d4554c8354c8054c8054c4154b8354b8054b4154b4054b0154b0054a8254a4154a0154982549415494054844547c25474254605545c1545425444454305542c1542c0542035418253f0a53b4f539c6539c0539c0539815394153940539405394053901538825388053802537c1536c453603535c1535c053581535415354053444533c253342532c253146530c252fc452f8152c4d52c4052bc252b0352a04529825288452841528015280052800528005280052800527c1527425274052740527405270152547524c2524815238452284520c752081520415204051fc251f0351ec151d4651d4051d0151c0451ac551a0351a0051a0051a00519c15190351900519005190051900518c1518035180051800517c1517c0517815178051702516c15168151641515c25158151580514845140251382512455120151182511025108250f8450f4150ec250dc450c8550bc350b4250b0150b005088a504cf503465030150204501c150103500044ffc14ffc04ff814ff414ff404ff404ff404ff014fec14fdc44fd424fcc24fc424fac64fa424f9c24f9034f9004f8044f7c14f48d4f2884f2804f1844f1024f0044efc14efc04efc04efc04efc04ef814ef804ef414ed874ed024ecc14ec424eb834eb804eb414ea444e9444e7874e7414e7014e6c14e5464e5404e4c24e4034e3824e2c34e2c04e2034e1434e1404e1404df484df404df404df014dec14dec04dec04dec04dec04dec04dec04dec04de424de404de404de404de404de404de404de014de004ddc14dd814dd804dd414dd014dd004dcc14db074dac14dac04da814da804da414da404d9c24d9c04d9424d9404d7484d7404d7404d7404d7014d6c14d6c04d6c04d6c04d6c04d6c04d6424d6404d6404d5834d5804d5804d5804d5804d5804d5804d5804d5414d5014d5004d4c14d4c04d4814d4414d4404d4014d2474d2014d1c14d1c04d1814d1414d1404d1014d1004d0824d0024d0004d0004ce084cdc14cd814cd414cd404ccc24cc814cc804cc024cb824cb414ca444ca014c9c14c8c44c8c04c8c04c6c84c6424c5444c5014c4c14c4814c2c74c2c04c2c04c2c04c2c04c2814c2414c2404c2014c2004c2004c2004c2004c2004c1824c1804c1804c0c34c0c04c0814c0414c0404bf834bf804bf804bf804bf804bf804bf804bf024bec14be424be404bdc24bd814bd024bcc14bc034bc004bb824bb804bb414bb014ba044b7c94b6074b4084b2084b0474ae484ac484aa094a70c4a4c94a1cc49dd049cc4499cc49846498014958a493c7493814910a48f4748f4048e0548e0048cc548852486484825047f8b47b90478cb476c8474c8473c4472c446fcc46f8146e4546c8746c8046a8846a02468c546842467054638e462c34604a45e8745d8445b0a45ac145a42458094550c4511044cd144a4a4470d446824415543fc643f0343bcd43a07437c9434cc43442430ce4304242c5042a87424d7424424205041e87418d7414d0413c44130340e5340bca4094a4058f40388401883fe4d3fb4c3f8ca3f7853f6453f1d23ef0b3ea923e4983e2883dfcb3dd0b3d98e3d64d3d4873d2c73d2423d1443ce4c3ce403cd443ccc23ca0b3c9c13c8853c8803c6883c4c73c4423c3053c2823c1453bdce3bd033ba8a3b8c73b7c43b54a3b5403b4c23b2893af8c3ab903ab023ab003a74f3a7013a2d13a04a39d0d39c823975539644395c2393c8392c438dd438c4638b833884d3868738449383c23804e37d4c37cc2378d03770737157370c236cd036b07365573620d3604735fc235c0f35bc1358cc35746356833519434f4934f4034ec234c8934c8034c02346573428f340493399b3368c33602330d532c523294c328c232395323023208a31e0a31857316483138b30f9030ccb3090f3070830292300c72fc522fa482f5d22f4072ef922eb902ea842e9c32e5132e4822e4802e3842e3022de922dc0a2d98a2d5cf2d3892cf122cd082cb082c7cd2c4cc2c24a2c1052bfc52bb522b88b2b4122ae182ab4b2a78f2a29429e1229818296082934b2908b28d0e289cd2880728647285c22834a280ca27dcc27a8d2780a2758a2728c26f4d26d092694f266ca2644a261ca25f8925ad3259c425789255882524d2508724f8424c4d24a48248482450d243472424423f0d23cc92375623548233482308b22d0e22c43229ca229032268a225452238721d5921c4421bc221b422194821883217c3216c421642215442140520f9220e4520c09208102054b201ce201031fe8a1fdc31fd031fc041fac51f8891f7c31f54a1f4051f2471ec191ea861ea021e9041e8041e7821e7021e5c51e1521df481db501d88b1d58c1d30a1cf8e1cbcf1c94a1c60d1c2101be8e1bacf1b84a1b50d1b1101ae0c1a9921a60e1a24f19e8f19c0a1998a1968c1934d190ca18e4a18b4c1880d185c91820f17f8a17d0a17a8a1784917393172841704916e4816b0d16947168441650d163081610815dcd15c0715b04157cd155891501614e0814c081494b145ce145031428a141c313f4a13e0513c471361913504134821340213208131431308312f8412f0212e0412cc51285212705124c9120d011e0b11a8e119c31174a11683115c3114c411385111491108310e0a10cc510b07104d910346102c2101c4100c4100420ffc20fe850fa120f8080f4100f14b0ee4c0ebca0e84e0e48f0e20a0decd0dad00d74e0d38f0d10a0cdcd0c9d00c6cc0c2520bece0bb0f0b74f0b2540a96409fe6099990921e08add080e80791f072d906b5e0641d05a280531c0486b0409f03a590374c0315802b19024d90209101d8c017980115900b19006d10005a00001 0x1ff463040086607fd18a1002014200262440046688008cc1000312200063c40012787ff80d0ffe01a1fe86303ffc6307ff0060fff1921ffe0283ff80387ff1890ffa3141ffa01c3fe8c607fe98c0ffc1921ff83343ff0c607fd8cc0ff901a1ff663c3fe00687fda4f0ffa3181ff46283fe40307f68cc0ff80121ff23243fe40507fc0070ff83121fdc6303fdc6607f718a0ff71941fec6243fd80687fb0cc0ff53121fea63c3fd52787f980d0ff201a1fe86303fcc6307f90060ff31921fe60283fc80387f91890fee3141fe231c3fb8c607f898c0ff01921fe00343fc0c607f78cc0fec01a1fde63c3fac0687f7a4f0fee3181fdc6283fb00307f68cc0feb0121fd83243fb00507f58070feb3121fa86283fa86507f480a0fd43181fd43303fa46607ea18a0fe818e1fce01c3f50c607f418c0fe73181f1c3283dac63878f00a0efb00e1fcc01c3f940387f20ca0fe10141fc83303f8d2787f100a0fe11981fc093c3f7c0507ef00a0fdd0141fb831c3f640387ee18c0fdb31e1fac0183f680387ec98c0fd831e1faa0183f5c0387e99890fd23121fa23183f400187e79890fce3121f9a3183f540387eb0070fd60141faa0283f50c607ac0c74ee800e9fa66343f3c6687e918d0fce19a1fa86283f400387e9b0e0fd24961fa26323f3062879d00c8f2b0159f7e0123b440107e80070fcf61c1f9c92c3f34c647e58c50fa90191f3602b3f240247a08020fa819e1e7003c3e9867879b00f0fcc3141f963283f28c687e500a0fc831a1f780103f1c6687dd00a0fc90141f90f483f1c0387dd0070fc631e1f889483f140387e22520fc47a41f8201c3f0c0387e118f8fc119f1e4831a3f00c687e00ca0fbe31a1f720103ef46687db80a0fbf0141f7cf483ef40387db8070fbc7a41f7633c3ee86387dcbd20fb831e1f6e3283ed8c787da2520fb500e1f689483ed1e907d88070fb300e1f6463e3ec467c7c98c68fb00081f600103ebc6507d70ca0faf61e1f5c3303eb40387d68070fac18e1f5631c3eb18787d598c0faa18c1f523183e9c6687d28cd0faa1941f520283ea12607d318c0fa861e1f4e3283e998787d28c70fa20081f48f483e8c0387d10040fa20141f4201c3e800787cf8120f9e49e1f3a63c3e70c487cd8c60f4a1941e9201c3dcc6687b880a0f9c4a41f38f483e6c0507cd18f0f9949a1f2e01c3e65e907cc18d0f7001a1e8a01c3e580207cc18f0f977a41f2c33c3e54c907ca18f0f957a41f2863c3e50c7c7bb00a8f9300f1e960123e48c687c898d0f8f01a1f2063c3e48c507c880a0f8d4a41f1893c3e412607c70cd0f8f0141f166243e386787c69920f8c31e1f163343e2cc687c380a0f880141f140283e240507c50ca0f890141f0a0283e200507c300a0f871941f066303e046307c324f8f8531f1f0000d3e1067a7bf8c64f7901b1f08c483df8c487c198f0f8301a1efa6243de00807be0c90f770201f0493c3d60c507a20c70f431941f046343e040507c000a0f813141f000283dfd27c7bf18f8f7d3191ee80363dec0247bf00d0f721a01efa0343df00507be24c8f7101b1ef60343dd46327bd00a0f7a61f1ef263e3de004a7ba0034f733121ee46243de00687bb8040f774981ee20183dd86787baa520f733241eeaf483dc8c607ba00a0f737a41ee49303dc40387b818f0f6e31a1eda3343db00687b51920f6931e1ede6303dac6687b7a4f0f6e3141eda01c3db00387b598f0f681921ed49483da52787b40cd0f6819a1ebe3243d3c0807b200a0f6500e1ece0283d980387b398d0f6600e1ec20283d880387b28070f6300e1ec86343d846607ae8c90f6331f1ec433e3d7004c7b01920f5b1981ec233c3d686607a68100f6049e9eb23263d3006c7ab9890f563121eaa6243d506307af18f0f583141e883283d7cc647a480d8f4219a1eb60283d1c6807af80d0f5a0141ebc6283d740507ae0070f5d31a1eb801c3d6d27c7ad24c8f5931f1e8c0363d440247aba520f5649e1eaa9303d60c687abb0f4f554991eacc3e3d5527c7a918d4f533149ea802a3d4003c7a9a4f0f524981ea20283d412647a50cc0f4f1981e920183d2064c7a70070f471981e9e0283d340387a730f8f4d3129e9833e3d180347a58cf0f4a4a41e906483d29e907a398c0f490141e90f483d1d2607a30070f4519e1e863243d086487a1a520f423241e883343d0d87a7a130f4f4118c1e823283d000207a00040f3f0141e7c0283cfd87879f0cc0f3d00e1e7a01c3cf003879d8070f3c61e1e766303ce863079c8c60f3719a1e6a3343ce865079c80a0f384981e6c6303ce187879b80a0f3661e1e6a01c3ccc02079a0070f330081e660283cc9e907988070f3019e1e5e3483cb927879698f0f2c3121e563183b6805076c8070f0301a1e020283cb12907963d20f2b1941e5463c3ca52687938c70f297a41e506343c0006876a8070f230081e5063c3c9de907931920f2531e1e4cf483c94c7879298f8f060151e4801e3b6c02479198f0f2231a1e426343c7c06879018f0f223141e423283c7529078e24f0f204981e3c0343c7c05078d9890f1e19e1e3a6483c70c7878d80d0f1b31a1e303283c5c05078d0ca0f1a1941e320283c6405078b00a0f181941e266303c4463078a0cf4f1018c9e120363c5405078b80a0f1649f1e2a63e3c3c01a78a3120f0e3121e2663c3c4c6687869890f080201e183243c1c08078924f0ee83141da801c3b4c05078918d0f111941e226283c3c05078824f8f0e31f1e1a6323c1006c7858048f0f0141e1c3343c346687860ca0f020201e189323c0406c78580d0f0518c9e140283c2987c78498f8f080129e0800d3c0cc487811890f0801a1e0e0103c1d2607808060f0619e1e0a9483c0cc90782bd20f023181e080283c0de9078124c0f0100e1e0063c3bf8c6877e8cd0efc01a1df46483be4c7877f98c0efb01a1dfe93c3bf8c5077e8c70efc00e1df663c3be064877d2520ef949e1df00343be06687778c90edf0201dea3283bc803877b8ca0ef731a1dec01c3bd803877a0ca0ef100e1dea6343bd06607768c90ef33241dd83303bd06787758cc0edd0201de693d3ba864c76e00d8ef000e1de401c3bc4c7c7780cf8ee90131dce6243b98c487729890ee418c1ddc63c3ba0c5076a00a0eef3191db20363b480687760ca0eef19a1dd63283b5c08077718a0eed1941dda6343ba403877624f8eeb4991dd463e3b5806c7700048ee900e1dce9483b99278772a4c0ee831a1dcec3d3b9526477330f8ee549f1dc46353b8cc527720ca8ee118f1dc693c3b89260770a4c8ee00141db43303b7c66076c8060ed81931dbc01c3b5c66076f80a0edd00e1dbcc3e3b74c4a76e0cf8ed600d1db663c3b6929076c1920eda7a41dae6303b6405076c3d20ed74981dac01c3b54c787698c90ed21921da69483b48c9076a0cd0ed361e9da4c3d3b446307688ca0eb832a1da06483adc6a87678d20e9949e1d9c9303b1866a6258ca4ec001a951a0293ae987074d24c8c8719b96fa3142b2406e4df8020ece31e1d9a6283b3065076580a0ecd31a1d8a3353afc06a61da4c4ecc31a1d7c03529f126276598d0ec401a9c6863c3b28c607618cd4bf018e9d7a03528c803a75cb0e0e35319190c3372df062856400dc9be0041d9493c3b24c507640c70ec700e1d926343b0866a75e00d4bdd3189d903343aec06a50f18c4ec719a1d820353b18c906248ca0ec53141d880283b0d2905f68c70ec231a1d8201c3b00c9054580a0ebf3141d7c3283af52905178070ebc31a1d7631c3ae927875cb0f0eb832a1d70f493adc6a875bbd24c0631a14903342e70c504ef0ca0e6649616f631426f40106f3a4c0de63121d6c0403794c4a75a80d8eb41a01bc86253acc66c6741920b2a1a41d643343ac9e886738cf8b7a18a165203e26f00107559920eaa3241d52c483398c905940d20ce51a4164e0483ac4c507570ca0eb03141d5a3283ac5e8875830e0e654961d5e63e2c9807c4dd8020eae7a21d5ac38399125875618f8ce301f16f20083aa5e8874c30f8e6361c1d5092c3a98c545bc1880ea019513743143a5d2787558cd4eaa01a9d52f443989870753a4b0ce231f1d4a62a2ddcc405920cf8e9f19513723143aa1e88753b0e0e964991cc292c3384c7c5bb1880b2319f13703142f6d27c7533d10ea561c1d2a932398125875218f8ea33199d446202c8807c750807c9b7004143a93e3a81e8874fb0e0e944991cbe92c3a78c7c74e98cce9c31019be03e3a6c03e5ba8020e9a31e1d1632839c805073880a0e8a1941d3263c3a252807381900e801941cce0283a6129066f0d20b200241d2e63c3a61e8874bb0f8e904961d2c620337467c7468ca8e9518f16e83142c7c07c73f00a8e9400f136c008337069058f0120e9349a1d246343a44668749b0e0c8219b96e63142b1006e4da8020e9261c19f43142b0c06e4da0020e9161c19f2314320406e5b90020e9049e1d1e03c36718786f124c0de14981bc062439f465073e0ca0e7b00e1d1c03439e803873c8ca0e8d19e1cec01c3a31878744bd10e8261c1cbc92c377cc4a67c18809b318a187093d30d926274598d0e8a01a9d12f443a1d87c740b0e0e5d4961bbc62533dcc4058e8cf89b218a186ec3e30d927c74400a4e8761c1d0c9373a1526674224b0e5c3101bba31933d862856000dce8301593620083a09e88740b0e0e5b4961bb862533d4c4058e0cf89b018a1d0033c2afc08473b00d8e7d1941cf832839e003873f80d0e7700e1ce832839f867873b0070c7f0211cec02a39f5e8873e30e0e7b49f18fe93739e926673ca4b0e7831f157e63739dcc6673b18ace753139ce862033d0010739b0f0e707a21cd2c3839692586ed9894cf331016e231429bd27a536a4c4e7231a1ce203539c1e8873730f8e6861c1cb292c3768c4a6791880cd719f16e031429b987c536a4f8e6f0149cdcc3839b526e73624cce6b4961cb062037646326788c50c7d01b9cd402b2dbc010734bd10e6861c1cae92c3760c4a6781880cd619f16dc314399c67873324f0e6362419aa6482c5c69073130f0e653141cc8328398de8873130e0e6149619a863e3980c545b69880b1619f1cbe32a26bc62872f2500e5a3201cba9403964c8072f3d10e5d61c1cb893e396d2586771880b1519f135c314395803472d3d10e5961c1cb093e395d2586769880cd219f16d8314395403472b18d0e5519a19d8f442dad8704d6a4b0e540201bae6243758c486ea9890d2331016d431426b00106ea24c0dd33121ca60343748c6472900a8e5119a1ba263239406546689920b131a41c9e340393de886680cf8b6918a162403e26ac0107242520e474a41c8cf48333cc905888d20cce1a416200483938c687258cd0e4d31a1c943343939e88726b0e0e4c49f1a443142c3c07c4d50020e4b7a21c94c38392527c6908c50ccc01f16d00083919e88722b0e0e3349f1a4092c390cc6c5b39880e3d19b135231438c8c787240cd4e4701a9c8cf44391187068fa4b0ccb31f1c846362d98c405868cf8e3c19b13503143915e8872230e0e314991a3c92c3328c7c5b29880b0c19f134e314309187c721bd10e4261c1c8293e390126671fa4b0e301991a3a3142c2c07c71f00ac9a600414ccc3e38f5e8871e30e0e3b49f1c7493338e52587178cc8d1c18a199003e38e00565b20020e371a4198e6482c2469071b0cf0e377a21c6cc38346d25866318f8b63310161033e269462871aa4f0e2418e1c0601c38080387118c70e3449e1c449343804c686e79890dce3121c000103734c487108040e2018e1bfe01c387d2686ff18d0e1e49a1bfa6343874c506fe0ca0e1218e1be201c38cd8906628d20b070241c6493c38cde8871930f8e314961c52620331067c7180ca8e2618f16c43142c1807c71780a8e1000f1348008330c6905828120e2e4a01c5a62838ac65071618a0e2a1941c5cc3831e066e5b08c50aba01b934600838b587071624b0ab901b934400838ad87071524b0c7701b96c000836652786e624c0dcb4981b946243724c48714a4f0e2801e1c1e31c38386387068c70e0c0081c4e028382c0207050c70e2649e1c0e01038952787113d10e1f61c1c2a92c3720c6468d18809a118a17b263d2f5cc627120cd0e2301a9c44f44387987070da4f8e144961b8e6323464c405820cf89a018a1b8c330371466071080a0dc43181c4001c387de8870f30e0e1a49f1c2692c3460c405818cf899f18a1c3a01d2f6127c5eb98f8e1c00e9c36c38386925870c98dce183199c2e620370c64c68b8c50ab601b9c2c01f267801070abd10e1461c1c2692c3708c4c68b1880b0219f133a314384927855a8108e070151c1e31c38386387068c70e090081c2202838200207028c70e1049e1c0e01031d40847038078e0f7a21c1cc38383525870618f8c7531b9c166333828c407048cf8ab519b9c10333381c63e7030c6ce0518a1c0893c3805e886ff30e0df44961b826323454c405af8c50a0b31e9412631380c66870100d4e017a21bfac3837e927c6f9a4b0dc03191a2862032f467c5af0c50dbf1981b7c33038000506de98c0dff00e1bfcf4437f58706fca4f8df24961a2662032f067c5ae8c50dfc00e941493e2824c7c6fd8074dfa61c1bf292c37e0c6e6fb98ccdf63101b78326344862863980dcdf500f96b800837d1e886f9b0e0df24961b766263444c4065d8cf8b5b18a1be293c36d4c486da1890db361e1b6493036c52606d824c0cba1a415f804836bc6306d70c60dad4981be064037b06806d61890dab4981bde64037ac6806d51890da94981b5031837b40506f83d10def61c1bdc93e37a4c406dd0c68db818c9b4e318344062857d80f8ab301b933800836986306f680a0dec7a21bd6c3837a927c6f41880db918d1b6e31936946306878c50cb801f18e20372d680106d230f0da361e1bd263437a06686f1a4c0dd03181b6c62830706525dd0c74a5e01493f801d36d526869d0070db449a1ae831c36cde986b9a4d0d3931a1b64c4036c98806f3b100de761c1bcc93231b866e5ac8c50ab001b9336008379587c6f230f8de26201b3694c36712806ef9900ddb1a01bc664037858806ef1900dda1a01bc4f4437858706f024f8dc9499196e33e31b066e5ac0c50af901f155c03726680106efbd10dde61c1bba93e30592666ee24b0dd631f1b9c6323438c4057c00f8aad01b93f601d26640106edbd10dda61c1bb293e29592666ec24b0dd531f1b9a6323434c4065a80f8c6b01b977201d2d5c0106b924d0d3831a1ae293434dcc686ea3100dd749a1bac33437540686ea30e0dd349918d23372d5862855580dc9980041ba493e374527c6e63100d984a61b329343720c686e08cd0dd03201b96c40371cc686e00cd0dcf49a1b8c32836fc0506e4a4d0dce19a1b8a32837340686df00a0d964a01b8863436f46686e63d10dcb61c1b9493e372526465a0cf8c6719b96aa3142bd807c55480dc9970041b90f44371d8706e324f8dc54991b8892c370cc7c5d898ccdc231015ea03e2aa006e52980a49960041b82f4437018706dfa4f8dbe4991b7a92c36f0c7c4f898ccdbb310196403e319806e60880a4b540041b7433436e40686dc0cd0db701a1b66f4436b587c6d230e0d8e496175c6353610c545a998809f019a9aae32a26546286d624f0daa4981b6c63436d466a5d68ca4db401a93de02936ad8786d9bd10db161f1b46c38363525865898f8bac31a9b0662a2d48c405798cf89ee19a9aac32a26506286d900d4db161c1b5493236c12586c61880c6419b9b0431e2d4462855300dcd5500f132600836bc6506d700a0dad7a21b58c3e36ad8706d524f8da94961b3a6353678c526c59880cb019f18c233736a06546d38ca0d8118f16a03142bc807c55180dcda60151b4a028355003c4c90020da47a21b46c3833ad25865798f8d80315169e6202bc467c6a98ca899118a1b4402a3680c506cf8ca0da1014169c31426400106d030e0aa101b931e008367d87062f80dcb4d0041b3c93c367526062e8d04ba7194953e04127a40526ce3120d9b61e1b3294836612786cd24c0d97318195c3482bc00906ce3d10cad19f16983142bbc07c4c70020d9b7a21b34c3e3430c406560cf8b4b18a15dc03e26340106cb24c0d997a2195633e2d2862857680f898c0041b30f44365d87c6cb24b0caa19f16923142bb007c4c58020d943141b2232836540506c998a0d901941b28f44364d8706c918f8aeb01f153a03726280106c8bd10d9061c1b1e63e32a007c62d80dcb480041b1cc4036358806c73d10d8d61c1b1893e362d264675a4b0ca731f174c6292d1cc405748cf89e81949312314362804c6c42500d873261b12034352c03862ea508d8849f18b2342361d2786c22500d4a18e1b0694035246386bf98d0d480081b0d25435f8c686a38040d7d3201af434c35ec6506c280a0d460081af893435146386c23d10d8361c1b0493e36052646c024b0d7f31f1afc63735f4c666be1880ae801f153403727980526bc807c9880041af663d35e8c6254c8104d793201a8201035e12a86bba520d7649e1af0f4935d927c6bbbd28d764a51aea02a35cde886b930e0d604961a16620261c6286b81924d6d3241acc63d3590c626ba00d4d737a21ae2c3835b127c6afa4b0d0a31015ce33e26186286b93d10d7161c1ad693e35792586849880ae619f130a31435c1e926b2a4f8d6f3211ac863e35b803a6b6b0f4d6c61c1ad692c35a8c6e6b498ccd683101a103142a5c06e6b3807c9840041accf4a35952946b21928ae50251ac601e358803a6b08070d607a21abec3835792586839880ae419f130631435712806ad9930d5d19a1ab431c2a7d2846ae24f8a930211ab693c2a64c846ad18f8a920211a8202a355d2806a50c70d564a01a9231c3548c686a20040d5992a1aa2634350c0206a81900d4d1a61a9c32835600506a10040d4f49a1a7e31c355de886ab30e0d5549f1aa8932354d2586a918f8d5131b9aa0633353cc4065000f8c5701b9746029353003e5a30020d4e31e9a9a63131580826a61900d4100818ac942352d27c62a8108d4100f1a94f4435258706a418f8d4731b9a8c6333514c406a20cf8d4319b9a84333350463e6a00c6cd3f18a1a7c95434f529069e24f0d3e7a49a7893e34f5e9469e2528d3b1951a72f4434e187069324b0d06310168a31434d8c926999920d2c31e9a5463134e806a69cbd10d3761c1a6493e34952586829880c9e19f168831434e1e8869bb0e0d3149f1a4892c3410c4064e8cf8b4318a1a6cf4934ad27c69a9908d2a31f1a6801d34cd87a69930e0d314961a6063734bcc666971880d0318a18a603734b403e5a10020d2c7a51a5694a34a8c9464e0128d2900f1a5001d349c0386933d10d2561c1a4892c3408c4064d8cf8b4118a1a1c62434040506869890d000141a4693c348189064d1920adc1a41a3ec3c3488c506908ca0d207a21a3ec38347925864c98f8d1d31516806202b6c67c68e0ca898218a1a3603c346926868a98d0d1949a1a28634346126868998d0d1a7a21a32c38346125868b98f8d1631015b433e260462867f8098d157a21a28c38344d25868918f8d11310192e33e2cfc62867f0098d1031a1a1e334342d26868318d0d0a49a1a0a634343128068718d0d0d19a1a129343410c6868624c0d0b7a21a14c38342525868418f8d0731015b033e26006286833d10d0561c1a0892c340cc7c6811880c9519f167c314340465068000a0cff31419fc32833b1e8859eb0e097f49619fa04033f069064a1920ad61a419f633c33f1e8867db0e0cef496192663e2cf0c4056a8cf897e18a19f093433ccc6867ba4d0cf231a19f462833e465067a0c70cf87a219eec3833d927c67aa4b0cee31015a833e25f46286750074cf418e19e6f4433c9870678a4f8cf049619da620324467c59d8c50ce900e99de33c33b926867698d0cec7a21674c3825f12586763d10c9061f1672c382b4927c4bda4b0ceb00619d631c33a8c506748ca0ce532419d0f44339987066f24c8cdc49899aa92c3250c4067380a0ce67a419c493c3395e906720c70ce300e19c4c38337526466a24b0ce131019c031e337c03c66d98d0cd719a19bcf483374c7866c8ca0cdc7a4195a93032dcc4866c0070cdb61c19b492c3364c6c6699880cb618c9924314336003866bb0e0cd649619a462032d46326488c50cd57a419a893c334cc686690cd0c9061c199c9483345e88667b0e0cc7496198a632330cc6264d1880cd001a199ef48332d8786673d20ccd1941998028332d87066524b0cc43191932620332465466400a8cc77a4198c03c3308c5065e8ca0cc131419783283315e9066224f0cbf18e1986f4832acc6065a1890cbe0081984c3833052586601880cbf19b1966326326062865f0040cbd61c197892c32ecc406590c98c9718a196293032e9e906581890cb919a197003432bd260658b100ca5314193c32832dd2686561900cad31a196c33432d406865218a0c9d194196893432a8c8065598a0cb3194196402832c587065824c8caf496194e620329863c6500078cae7a4195a93c32b126065598f0caa318195231c32a0038653a4d0ca631a193e010329587065224b0ca331b99446333284c4064b0c50ca031a193e010327987064ea4b0c9c3199936620325462864d3d20c9949e1930628325c65064b18a0c951941920c383251e9064980f0c92314192232832418706478040c8e324191a94832300206459920c8a4a4191231c3225e8863e24b0c4f310191003e321cc906432520c8462a1906c3e31bcc626301894bff19b190a32a2e8063c6371890c8592a1908c5432124a86369890c0731a180c634320d8a863f00a0c8392a190462832040506400120c6c31218fe01c31fc03863f3d28c7d4a518d63192ff803c5cf8048c7c00e18f495431e527c63524c8c6031917fa3362e4c65463d8c78c6931218f725431e92a863d4950c68312173a6282e70c505cd98a0c794aa18e801c31e64a863c18d0c7700e18ce62431d809063a8040c7500818e8f4a31ccc946330c98bfb015172401231c98a86329890c7292a18c8624318cc486311890c6131218e203431bd8a86352550c6549a18c065431c0c985fc8cd0b9019418a801c31be4a863724d0b8f19418da93431b12685c70ca0c6b01a18d525431a52685fb0cd0c6849a18ce9342fd466863300a0c657a518c894a318d27c63124f0c6149918ba641316463c62b8078c6092a18be01c317a4a862ea4d0c5600e18b801c316c03862d0120c5931a18aa010316129062b98d0c561a617e80342e2c03862a8040c547a518a664a3148c7c62898f4c5031e17f402a2e440246278070bf331418989403138c686250d00c4d01a1890954310127862624c0c4b324189233430fd27862524c0c4931a1888f54312128460d9894b8a18f188e03431152906233d10c0b310188af443111ea86224950c4101a18860343109894620a528c211929834319301cc806168d00c031a61858034310128460c9894c3f1a1187033630d406c6158d00c06320185434030f8c6861b0d00c33020187a03430f0c6c60c1894c021a1187633630e806c6190d00c2449e182e62430c40686180100c3900e1870f4a30dd89461b2528c1618c985e02a30b805061abd28c34625186694a30c92586188ca4c30192982a319300408461780a8c2e014185af4430b187e615b0e4c2a61c185293e30a0c7e6139880c2619f984a337308c6666100c6cc1418c9818315302862860000d8c2802017fc042309c668609a4c0c260201848948309406861230f8c1249817f834c308c0806110070c2261f18223242fec0846108100b88314170e6283078c9860f9900c20020183a01c307d89060f30f0c1d61f17f40422eb98805c298d0c1b62a1832c4830618785d6a4d0c1c32017083282eb18805c198d0c1b7a49830c3e2fe06845c10ca0c1a01a1832f4a3061894609a528c1249f182e936303cc8260818d4bf71a1182c336303863c60a80d8c1401a181a01e304d87c5fb0d08c1261f17ea34230440506083120c0f61e174e9342e006505d324d0b7f314181cc3e303587c5d198d0bf402116fc01c3030680605bd20bf331a1814334301d8906042520c0949f180a93c30112645ff9924bfd1a497f2319300d27860124c0c0661e1810f48301527860124c8bf818c980ef443019870602a4f8bf318a1808f4a300d8946012528bfc19897ee319300405460000a0bff92a17fc01c2ff64a85fb1890bfc61e17ea6242fec0205fd0040bf97a517f094a2fdd2645fb1928bf531917e80122fcd2785f924d0bef32017dc3402fc40505f82520bec32a17c663c2fbcc605f68cd0be231e17dc6302fb46685eda4f8be131f17723242e7c0845f3b150bec32117706322e2466c5f580a0be962417d4f442fa12585f4bd10be87a417cec542f9e4a85f200a0be601417ca94a2f90c945e018c8bb7199173a6342f386685cc0d30bcd01417c66422ed8c645f10d08bd919517ac02a2f306685ce18d0bcb19a176a63c2f280505ed9920bc9014176863c2e5c6985f080d0bc8014178e3342e6cc685e30cd0be04a017ae3342f500685ef80a0bde49a97666322e586845ee8ca8bdc01517b663c2ec8c605e980a0bd201a17b40282f446685ecbd28bd84a517ae64a2ec46645e80078bcf00e17acf4a2f552945ea1928bd331b17a46322f44c405d80cc8b9502117a001e2f3c0385e73d10bcd61f9798c392f2d8705e524fcbc949b97909332f1d25a5e324b0bc531f177e33f2ef864e5d78c98ba218a17280362eb92605e23150bc36241784c3c2eb4c485d624c0bc47a49784c3e2eacc485e1bd28bc262517546242f0406c5e000d0b8831a170e6342efc0685c90108bbc326177a6342ef80685dd8070bbd4a4177893c2eed27c5c88108bae620170a6402ee12a85db2520bb349e175a9342ee8c805c20cd0bac62017066402ed527c5c78d08bb449f171c3422ee40685dc3d24bb349f171a3422e046685db80a0bb67a5176ac4a2ed187c5d9a528bb249a97506412ea4c525c60d08bb1195174a31e2ec00545d780a0ba400f175cf442eb587e5d630e0bab49f17549322e9cc6e5d31880ba300f17529482ea12785d3a4d0b8019a174c9342dfcc685d2a4f8ba449f17469342e2c0845bf00d0ba2194173a9482e812925cf1920ba131f173463c2e64c645c98d24b90193173063c2e58c605ce24f0ba092a171e3302e5cc785c70cc0b9f014173693c2e79e905cd18f0b96319171a3262e75e885ce30e0b9b496173463e2e65e945cc3128b97498972c64a2e3064c5ca8078b9400e17272542e480205c88040b907a5171e94a2e392645c69928b8c31917160122e212785c298c0b8a62a17126542e106485c3a4f0b833181714f492e18c605c10c90b897a4970c6302e046485c43d10b8761c170c63e2e15e885c230fcb8361c170493e2e04c7c5c00cdcb7f18a16fc0122df4c785be24f0b6b7a2167ac382decc785ac9890b784a416f40282ddd2785bc8c70b787a216eec382dd12645b6a4b0b7631016ea31e2ce007c5b898d0b7031a16e863c2dccc505b90ca0b4c49816b06242dc5e885b830e0b6f49f16dc92c2db0c405ab8c64b3b18a166e03e2db52785b618d0b6b7a21674c382dade8859cb0e0b3531f16d493c2d58c485b3b120b6901a16ccc3c2da06505b3bd10b6661c16ca92c2d88c645a01880b64195166803e2d8c0785af98a0b5e31416ba6282d892785b098d0b6018e16946302d54c485afbd10b5e61c16ba92c2d70c7c5ad9880b54193167e3142ccc07c5a9a4c0b5249816a26242d40c485ad0cd0b4f49816a6c402d14c505a93100b4431416b29342d612685a59900b4c31a16ae3342d0cc505ab24d0b5549a16926402d28c505aa0ca0b537a216a4c382d4527c5a824c8b4f496168e6202d1863c59880f8b4e320169a31c2d312785a5a4c0b4a31e16926302d206385a3a4d0b4631a168af442d118705a1a4b0b4231f16826202cf862859800f8b4049e167e6282cf8c5059ebd10b3a61c167af442ce587059718f8b3c01e16766282ce9e8859cb0e0b2d31f166ac382cb925859c18f0b37194166c0282cd5870596a4b0b3449e166631c2cc80385989890b3149a166031c2cbc03859730e0b2d49616586302cad2605939920b2a7a21650c382c8126458f24c4b1749615ac6202ca40505943d20b2449e164ef482c986385928070b2461c163e9322c592585919880b2218f164201e2c74c6858d0cd0b207a4163e63c2c6005058f3d20aef49815f26242c6c03858eb0e0b1c496162a6202be063256a0c50b1b00e1634c382c6525858c18d8b1431015ee3192b4c62858bbd20b1649e162a6342c5066856930e0b104a41626f442c45870584a4b0b07319160a6312b70c4058900d0b117a4161ac3c2c41e905878ca0b0e014161ac382c3125858318c8adb310161632a2c28054584bd20b0801e16086282c0065058198a0aff194160ef482c1927857e8070b057a415da6302bd8c485808040b0461c160692c2c08c4057a8c98ada18a16020102c0187057fa4b0afe31015fa3362bd064c56c8c50af349815f8f482bc8c4857d8cd0afa01a15e29302bcd88057398a0ae119415f29342bb8c8057798d0af819a15ee0342b98c505700ca0af649a15d86402bb4c5057a8ca0af401415e6c382bc9264578a4b0ae931015d031e2b8c03c5783d20aef49e15dc9302bb4c7857618c0aeb18e15d401c2ba526857418d0ae200815cec382b9925857298ccae431015b03142b8cc685710040ae161c15c092c2b7cc6e56f18ccadd31015ae3142b71e9056da4f0ada31415b23282b60c5056b8ca0ad261c15acf482b5407856a18a0ad319415a4c382b440385681920acf4a4159c01c2b34c905662520acb1941596f442af92585489880aca19f15926482b212905633150ac561f15626312a88c4a52080d8ac701513c401e2ac0c48563c950ac662a158d2542abcc485248cd0a4819a158ac542b04650562c950ac431415863282b080905571890abf00e1582f4a2b012945568c64a4000f13c20122afc03855f00a0abc4aa157693e2ab126455118c8a3f01b13aa02a2af403c5559890abd92a15789542af24a855518909df19413bc328277465055da550ab718e15772542ae8c6855c8c70aa931215700482ad402055bbd28ab6325155032628f40544ea0048ab50081568c542a9cc4855a4950aa6312154a6242a90c485519890ab319a1562c542ab12a8553a4d0aa232a156464c2a6063851d80d09d201415632542ac12684e880a0aaf49a155c9342ab46684e800a0aac92a155693428e006855524d0aa949a155032828dc068553bd28aa64a5154a93e2a91278551a4c8a9f320953431e2a4c03c5514950aa118e15412542a7d26854c8c70a9e18e153a31c2a7009054da520a9a31a153234c28d80684e68070a920081530f4a2a5cc9454b18f8a9531e952863c28f00544e98048a9331a15240102a4405051a8ca0a8e4a015206342a3c6685460100a8a4aa150493c2a392605469920a8b01a150293c2a3126054598d0a867aa15149422974c4a4e60078a8919a150e9482a21e885269880a877a2150cf542a1a4a85418cd0a8519a1508c4a2a0d2945318c94a5c18c94e864029246805398cd0a450261504942296cc4a53d0cd8a8102114de03629c8c805389900a481a0150063429e068053f8cd0a6d02014fc6362968c4a53e8cd8a4402114f803629dcc8053324f0a5931214ec33429d468053d8c70a7a7a514f2c4a29e129453ba4b0a7619494ea32529606325218108a6c01514d602829d1e88539b0fca7261c94e2c3829c127c53518fca6931014d033f299c66e5328ccca6218d94ae319293862a5260c50a4201b14def4a29b9894536a528a5618c94d802a29ac0505350d00a4002114d263429552605340d00a664a414ce334299987c52a24c0a651a014c831c28f809853230f8a53192147a042298c6804e50ca09c919414c064c2984c805310d00a5f18e14c2c48298187852fb0f8a3c02113e0c40271c66852eb150a5b62414b4c3c27bd26852f19009c601413dcc40271466852ebd24a5a61f1474042271005052e0cd0a5b7a514b4c4a295529452a24f8a5949b14a26412948c6a52c0cd8a5719a14a031e28e408452b00d8a4f00f14aac3e28e008452a30f8a53194146e0422949890528b0f09e949a138402827a12684e08ca0a5061f13cc63428d80844e00070a4f61f149c6402935e9052618d0a3519a1492c482929290525a4f8a4749e148c9322904c9251f8d24a3b18c948a93c291126052430f0a4a7a4148e93c291126451d0c64a497a21490c38291d27c51a8c50a467a5148ac4a291129451f0cc4a3918c948602a2908050520c950a4000e147f25428e0c4851f30f0a37312147a01028f002051dbd28a3a4a5147293228e0c9451b98c8a36009146a93c28d12685189900a33194146004028c92905171950a2531e146263028bc06851218f0a30318145e334287527c51198f89fb19213c204228a58a851719089fa319139603628b4650515b120a2c7a2145492c28ade885153d20a2962a145325428986505140ca0a274a5144c64a2808c644fc8cc8a1531a13be33428506504ed0130a2532113f0632286c6545120108a0b01514266342848c684ef0cd09f731e14223282874c905080ca09f631e1446334283c6504ec8130a0e31a141a63427746685112500a1919a1442328282406851024d49f5319143e32a276008450f00a8a1d31e13e8630286065050b8cd0a1c194142c634286de9450d2528a193251430636285cc6450b18809f319913ae042282003c5038070a157a21428c3f284d87250930e0a1149f9420937283d26650724b4a0d496141863e280467e5000c9c9f219313c8314275806c505bd28a0a4a5141264a27c46645040078a0700e13e093028198a8502b120a0461e13de62427b92605033d24a0461f13da6242815e9450231289ec312140633628086684e50cd09c919a140233427500844ff19309ff31a140033427f46384ffa5209fe49e13fa63e274c0844f831009c71a013f495427e12904faa4f09ef49a13f864027180684f731009c51a013ee93e27440844fb24f89fb19a13a004227e9e924faa4f89cf021138603427e46504fc3d289f762513ecc3e27d52944fa24d49ea32093d662927cc6544f90ca09e718f139c04227c40544f280789f07a213dec3f27b98704f6a4f89ec49913d263727a0c404f30c789eb4a413d493c27a52684e100d09e849a1382334279cc7c4f318d09cd0211380034279527c4f218a09df4a413c49492780c904f198f89dc31e13b663227546924e90c989da31e13b063027792784f149509d119813b263c27406604f080a09dd49e13c0f482770c784ec18c89cf19313bef4427798704eea4b09dc31f13b6f4a27698944eca4c49d8325139c326275c03c4eb00709d592a13a8010274c0204e93d289d14a513a0932273cc944e718c89cd009139493c271cc604e631509cb32a138c32427252784e298c09cc7a4939063027106484e5bd249c831813863242729e884e4b0e09c831f138ef44271987e4e2b0e09c449f138663e270866e4e08c509c0009137e63c26f92784d6bd1097f61c137a63c266cc484dd25209bc014137293c26ec6384dd3d109b961c136c93226bd2584dc18809b718f12f403e26ccc684d918d09b631e136a62826d06504c724c099a3121366f4426c98704d8a4f89b0496135c62026646324be8c5097901f135e93c26b8c684d6bd1097c61c135af4425ed8704bb98f89ac49e133062426a58904d580d09a861e135432826a5e884d430e09a749613486322608c404d30ca897601f134a03c2684c504d018a099f314134893c268cc684d10c7098c318132e6242685e884d030e099f496133c63e2674c404cb0c9898118a12ea03e26552604ca24c0993312132462426706684c8a4c0995620130e62826518804c318a099b49a13349342634c804c718d099919a130a62826612684cba4d098b320131862826586504cabd1099461c132693e26492644c8a4b0989310131031e25cc07c4c8190098f18e131c93c26352604c618f098b318131431c26252684c418d09877a2130cc3826152584c218f8983310130031425c807c4c124f0981314130062825fde884be30e097f7a212f6c3825c0c7c4bf00f097d31412f8f4425ed8704b798f897761c12e092c25e8c784bc8ca097801412eec3825bd2584bb24f097518e12e801c25ccc484b9a4d097218e12e201c25c18704b7a4b096e31812da9302564c824aa0d0496c00f12d601223bd87a43ab0e07fa49e8d2692c16d8c86244988038d1a184c031425a809247724f096749812d2648256066a2ab8ca495301a865c029253587047924c896831e0d2462016d466e2440c5038c01b84be008259d8804b318a09571a092ca32925906504a9010496301492c402825852903fc98f095f31812ac33513e063a4a880d42cf00e9298c38258127843a24b07fd3190b68337121c6281c580dc25e00412be9402578c684aa8d0495d18e92b831c25400824ad807495a00e12b2c3823b527a4ac24d49574988ff063d2558c6a4aa98c455619509ee31e253d8724a5b0e090a49b91e2933229525a439a4b081d31b8ff86331e48c563ba189c6e43108d22620255187047624f495349a92a49311fdcc7a4a898d4950318865a02a0b3803c4a730e494a61c121293723c126645224b487249610386371fecc663c898ac7733138dc66211a40c404843d348eb7a490e2f44206d89a3fb312468f61c0b6694d12192581c5193425d3101292342251c67c4a28cd8943199128232a24f863c4a7990494e1a0928001e24f40244a6b1048df61e90e0c3825312823ef24f468e49612966411214c404a50d0425c18a128c032250804c47530f486f61c0fea93d1a35258242188025b18a123ef4825264a0474bd10948625123a94a1dc8c4a346188061f1a509063140fd809412d0020947928128cf4a1a2d25830f192848231007ea34a096462848f31209459280fe8f4421b98704a2252883a3250ee263218746942408c503f402504b0008250e4a04a13d2886d61c0c3864a1200c401f98d2825718a12832502501e9643630e068a496127e64a24fa4a049ebd2c86b61c0d1292c24f0694451bd1486a7a20f20c431dbd87e37130e468861c0aaa94313d926e23fa4b032c321859a6370958c4049b8d0c93419f925e33724b06664938cac92318f90d2f441a1d87023f24b0255310127604224e806c49c80a893800f126f25024d9e94443bd1091b6251144c381e3d28249aa4f476e4988d0c92c186cc942aa190447d31007e434a0cac68212a0c5093301912692502285e88342b0e061a4a508f892c0fc4c9412998809331a1126403624c4054498007892f92810d0f4424b98943c7b10892d61f0d56c3820e12943b6a4f86e14960c3264a13d4c6a23d98803f01a505983350948628495809892c92810cef441b8187030c252847a49607de64a0944c404958cd892a021125202a24a003c493c9408667a20d08c3824992942aa250892549f09ea9362491264491c9408657a20d06c382488c94195990892131f05986362480c6448fb0f486261c123c93d1a012584743d208df624123a040247006844fbd1091761c0ed693d245526a39ca4c467f496122463511e4c404878cd425018a1236041246806a48c992089e496123063c19f8c4023c0c5024f004122ef4419f52582d7990c477310070c343093862848b00f89157a21228c3e22752583b518905ae1a188ec3140e1408612680209137a50b5a34e2449e88488b0f889c4960ed262519f0c404883d28384027121ef44243987c44da4b07683128cf662024324a04843d108e661f11c2c3d22698703c625349044a511fe94923ed29033d24b054e32688ea6200c9469a1260c509033240c2e3540fb80a8486bd1090761c11ca932238126244ca4b06793100c2c34811d06281f6812024b004121925019e125830a992847331007d834a092862848580a08e449e11f4648242866a48480d4908928120ef4a226187047f24f48f949e0cee92c1850c9423918803eb1a5049231423e0c904830c7090500e1209250240de9448118806131a5120231e11c46281f5012890000f049000823fe4a047f3d108e361f112ec3818486942798ca48fd18e08e03140fa409416500a48fc00e048e00823ede8847d30fc8f961c11f093f239d26647124c889649611ee620184467c47b0c7c8f518f08de3140fa007c47a007c8f300f048c00823ae4a04733d388e17a6912af44236d8703b3a4f48d749a8e5a93119d125846a18d88cb31a918e63411b8c4045e8cd88b219a915c334091462847231308f26200b4834d23c46824650ca48c619406f604d23c008245880a48ad01411def4423b988444a30e08da4960ecc6311cb0c4a33998808ed1a191a632a11b4628476010c8bc01504880082314c684560cd08eb92811d0f4a224de8846fb1288a061c0eca93d235926a395a4c46724960c2064a2348c6c46498d48c431a08d86200f9c69445d8cd88b019a9156334090c62847501288e901a91d0f4419c4c402d18d0c46b18a06f4043090801047399208c0194114e028239a4a0472bd288e462511b292c238cc7a47118f06703100c1e34a23386542350c503e6025116e02a0904010470c9408e07a50cde62018386942348c503e50250480008237de8846f18a066e3100b4434323746502340c5037902191b802808fc01046dc9408da7a51140f442365884336a4b060d3250b42643119cc401f20d283781a1847c31423600944668ca08b601411af2502359e8846ab1287d661f0e6493022492583f918f87643120c1834a16806862330c503e302506ee04308f40102cf8d388b401411a9250234de944693d108d16250b3ec43234187e467b0e08ce4a1119a31d19b06281f10128376021919803722f803a459807023c00411972502329e96464bd108c8625112292c1d8cc4a33598808c77a2118cc3f231587246230e08c349f918493e14e9266460a4b08c031b912062020d467e4030cdc7f1199917e3271df463e3b10c646de18a8cd43140f8407c1ba80dc30b00f859201308ec01045f0ca0374027117b25022f1e9445dbd108ba62506e8c4322e587e45c30e08b74a1116c31d19a4628304812859e021916a03722d003a4598070465004116525022c5e964583d108af625111e92c1d84c4a33418808ae7a2115ac3f22b1872455b0e08aa49f915293e0c3d26645424b08a731b911c62020d067e4028cdc7f0199914c3271df063e3b00c646dd18a8cce314182007c2ce80dc53400f89e40131190010451c94089a7a7112af4a1ded8823afb0f466661c0a66941118d258185190423a310111634e22206944428cd888119910fa32a21e463c44a31208a53209148341222409844c3d308937a4110e348228e4a044fbd2877a6208ebcc3d1995870303a5285324a088c492c0f78c941849904239310111a34a221066c4400cc887c19510f031e228808245080f48a0008913ef44227988444ea4d466449611386351184c4044d8cd423818a110c03e21fc04c44d49408997a51130c38225d27a44b24f06634960c0c64a1180c401ee8d2823718a112b2502251e94449bd1089249a8cc492c1814c9444898d489031a08be6200f706944478cd488e19a046c314223009443f009888d7a21118c3e1d75262330a4b059b32188bc6200dc868611a8c5088b9281114f4a222589433018806041a508ba3140f6c09411a0020888928110ef4422198943ae24c465f4960c0664a1664c8627898ac45c31007b434a0dc06861640cac23318a110b2502211e88441a52888249f106664a1fbcc7c3010d285981a188b63140f640941b7810c23200411032502201e8843fb12887e61f0c0264a165cc8622d18803d81a506dc34308c462843ec94087c7a20cbc92c21ecc9443d18f887992810f0f44197525843b8d2887619f10e2f4521a9e88402310c7ee61f8db8c3919718702cb250c4f049b88b292c0db4c8616398dc23031010b8343215c67e4288cdc84d199908e32b210463e4383d1087561c0fda93d21d126a3eea4c465b49610e66351160c404390cd422f18a10b404121c64a04383d288016208fd8c3d196987030025285934a088ae92c0f5cc941b5190422e31010b2341215867a437812886e01b10da03221b0054435807886a7a21064c3f1b6d87232cb0e05ff49f09de93711592581eb18f82c631b845a620218467e4280cdc84c199908c32b210063e41d8c5486901f90d0037219c06643300ac86500f90c8013218c01e43100248617a20cb0c381155258116188086002110be036217805442e807885c92810b6f4a216989442cb0e085849e8cae92c17f8c9422a18803d51a50456314215406442bc9408567a20cacc3817f5294229a4b03d43250454620215468442a00d885301510a401e21464a04283d1084f625109cc3e20c52943f5a4f86da4960bf864a13b8c5222918803d31a5058a32908a4628425809884d9281098f441b658702fda52845149607a464a08a0c404258cd8842195107831e212808442480a884800f108f2502119e8832ab0e08454a5108893e210d26442100c88419281080f44195187041f992883e31f107a63220f006441dbd106514960fd4c481f7929041d00d08390141064f441d6d87c36c30e082d4a10e7293e20ad25841398a44503101046329089c62841c00d48370148eb493c20d8c6841a8cd083401a0eb2c3c20cc0684193d107e961f0daec3820b92843eea4f882a496104c629113cc404110ca422618a106203520c1890417a4f082e4960dac6201138628112802082d7a21058c3e1d60c4836a98805901a1889a3140d9c086112002082b7a21054c38163cc8622618803661a1844631420a407c414312858e1a7104ef442099870412a4f87573190da862020918941b281388237a21044c38208527c3ab18c86d3310103f250206de883c631348176251024c49203989040230e07e749f0fc293d1b49258273993444b310057c34d088862840b25205fa1aa07a20542081e8840d30e08034960fcc6321f80c6236898805f91a408943140f40090110802081f9281004c3817e0c9422498803cf1a504403142078068406a5207e531e103a335207006a40dc94081a7a51022c3d2031878400b0e06d04960bee64a1120c401e70d2821f18a1032328206005040bc9408167a5102a92c17d869440a0ca844718a079a04a204c05410f00208129281022f441f90c7c36798805f51a50a5833520406502230c503cc0250606035203c05010e802080e7a2101ac3f2031870405a4b07fe31f8fd06331f8cc6436718805f419f101432b20246542228c503cb01f101002b201c05410e0020806194100a02820124a0401bd288027a21002c381f892643efa4c46cd4960be664a138cc8222218803ca1a50574341086c62840000f87ff01e0ffcc481fda4a03f73d107e76270fc2c4d1d5587c36630e07d94a10e5a93e1f512583e798a87c53148f80628110cc403d88ca87a51948f4032808686283f2a5307fd4a00b0834d1ff06823e20c747bf18e06b604d1fec0823d2007479f00e0ff4f441fb58703fca5087544990d9692c1cb0c643e998807f81a18f9c31e11086283fb810c7b000f04320081ef8c503cf0ca07f69280fd8f441fa98943a9b0f86ca61c0fbc94a1f61284395a4f86df4960be464a1f34c543e198a47bd31408826200f246943d78ca87a31948f3a32808606283fa81287f40148ea493c1fccc683de0c7079c00e0f7631c1e6c0383a8a4f07f249a0faa6401f58c683f88cd07ba18e0fe00341e680383a830f07b93140f323281fbc0683f749407ed7a50fd8f441fa58943f131087df6208d92c381f752943e924b05f13250f9862a1f08c523dc18a0440310079034a1eb86543d10ca4798194042e3141fac06a3f53d107e961c0b0634310fc6281ad010c2160040fd0c481ecc6383c980707e79280fccf4a1f958943f224f47e349e0fc492c1f44c402f80d287c818f087c3140f1c0943d500782150040fc32501f81e943efb0e05ef1a5087a3140f1809410a00207de7a20fbac381f70c682c10d0c7db18e08783140d640863ed00702130040f8e31c1ea40383ecc9407d87a20faec4a1f5987c3eaa4f872f3180e9e6241b20c402f70d285811a188763140f140941ac010c2120040fa92501f4de9436fbd107d261c0fa294217b4c942c0190c43a310078834a0d5c6861088c507d00250afe34e1e9c0383e7c9407ce7a50f9af441f318703e5a52857f4a18f9493f1f252583e419087c719b078604a0d580863e300ac7b20088f4c01008400103e2c9407c47a58f86f441f098703e0a52874e3190d8e6201f01e883dfb0fc7be61c8f7ac381ef127e3dda4dc7ba4998f7292d1ee12583db98fc7b631f099a6331ed4c4e3da18807b319b8eee32b1d3464c3630c503c201f06aa0370c0405614a004c20f0040f6431c0d5009c3d8c9407b07a50f5ef441eb98703d6a5283544a18f5893f1ead2583d519087a919b0bd404a15f80863d400ac7a70088f4c01010e40103d2c9407a47a58f46f441e898703d0a52874c3190d8a6201e81e883cfb0fc79e61c8f3ac381e7127e3cda4dc79a4998f3292d1e612583cb98fc79631f05446331e54c4e3ca188079319b8eec32b1d2c64c3620c505e901f0afa03714a805625e804c4380040f212501e31e9c3c43d2877f7a20ef6c381d292643a324c47424980d8692c1328c8221b98802a11a0841c3141e1d8903c2b0f07413120f24341132466a3c881042a001a8f0cf481d012603c8494078e7a50efcf441de98703a4a4c87454988e7e9301b092582f419284c8320886c6200efc69414f8d0420d18a0f1e0411cf8c483c73d1078561f0f1ac381de52583a418987443128e7a6241b04c402bd8d0c43518a06a404308300103c6494078b7a50bce34a10d06281df012820b0040e786241e286683c480d07889280f0ef4a1e19e883c2b12878461c0ef092c1d1cc4c3a1989473b3120d8062017986942bc0d0c78319b0f0433410cc6281de812834f0218f020361e00068105002077f9280efcf441ce92602f2992857732188646200ef06941a70d0c20918a0efa3281df00503bdc94077a7a20ef2c4a1de187c35fa4b05e432508626200eec6941040c5077718e0eec01c1dbe4a03b3bd2875f7a20eaac4a1d298843a331047426200d7cc381cd129c396a5287284960a4264112e4c6a39018a87173148e2262810c0c4017c0d0429019a8e0232a1bd86523780ca020718a0eccc481d512903a0a4d072c3240eea6401dd06822900cd44b81948e2c31d1c406383b981042f701a851e0291bd403a37780707657a40ea6c481d01880395a52070f3140ddc3281dc80803b880d07700140edf2501dade943af3d1075b6250e92c421d1588239fb1006bd61c0e7294a1c9d2582f1992851f320896e6351c7cc5438a98a470e314085e6200ee869417b0d0428e19a8e0032a1bd06523768ca020618a0edc0411db406a3b600a476b7a20ea493e1da926835e24b05751a18ed233512d86522170c5034c0218ed00350a34052102802070d18e0dd801c1d9e4a03b33d287657a20eb494a1d4527c3b224d06bb4960e626401cc8c682f10d285731a18ec63351d8866825a8ca442d18a077204a0d280863b080d476001a051802908100103afc94075e7a20eb2c4a1d4187c35d30e07304a10bc264a12d0c6a38a18a470c31408586200ee06941458cd46f31948dd6328080c6283ae812875c01f0eb6f441d6987c3acb0e075849a0ae4343146866a3ab8ca442b18a06920430bc406a3ab00a42020040e0e31c1b980383aac9407547a50ea6f441d498943a8b0f875061c0e9e9341cb8c8039798a05e01a50ae0343146466a3a70ca474d19408543140edc0941a3810c2f001a8e980291d2c050100802070618e0dca01c1d2a4a03a4bd107486250e8ec3e177c6942b78d0c42918a076c04a0d1808610000207469280e8af441d118943a1b0f85de1a50adc34310a06281da812834502183fe0081d09e883a0b0fc74061c8e7ec381cf927e39ea4f873c4998e769321ce925839a98dc7263100bba33e15b466e2580ca472218f8e3431e109c6281da00f834401b850e0291c1003e37d80781fe0040e72f441ce0c802b60d0c73718e084c3140d0c08639b00701fd0040e6a93415ac69a28c0cd44ae1948e4231d1c646381a101342ef01a850a0291c0c03a37d00707349280e66f4a1cc9278398a4c07304960e5e63c1cb8c6035c98805dc1a50a4632b12ec63e2128c503b302505f402b0a4803e0fe002072d9280e58f4a1cade882ed8d285691a18e5431c10906281d901283400218e5201c07ec01039449407277a20e4c9341768c942b4190c51731a895a629108cc401d88d2833f1a185dc3350a106520fd0c507250250e4803e15ad89c391b1287224a00e4264e159c69c28b0d004ac1940df001c1c824a038fbd1071e4a50e3a9431c7127e28b24d471b4960e3463412b0c5438c8d083b0025067c0430bb406a38c00ac28300e8e040111bdc0200fc80207179280e2cf4b1c55e8838a30e07134a50e2493e1ae0c40388bd1071061f8e1ec391c39870386a4dc70c4960e1663f1c28c7c38498cc7083100e0e3371c1865635b8c503af01f067a0370be4056148804c1f80040684c4e1c1589438225007033270e0431c0cf009c17601002820140e032501c01e8837fa5286fe4a18dfa93f0bb126a37e24b06fb31a050462a1be86842eb81285660218a2a0351be405625580746f80088dee010108801037b49406f57a58de8f441bcd87037925286f149f0d6c6201bc1e88377b0fc6ee61c8ddac381bb126e375a4b06ea31f8dd263e1ba0c6637398806e619b8dca32b1ad46282eb00f856501b8a4402b12e802621080206e29280db8f441b4989c36631286c36210d7cc3e12a926a21024b028131a83ee6201ac069c3560d286a71a10d4233e1a7465434c0c786cb4a40dc86411b8c68235701306d06260d94c481aac69037149406db7a20db0c4a1b0988435eb0f85d54a50952935107d2581d6192828031a83ec6201ad06943530d086a019f0d3832a1a5c63c37080d46e00188dbe0111af127835181006bb49e0dbc6341b7466835101006bf6200d74c3c1b724a036dbd106d76250d9ac421b2587c2ea25284a849a883c92c0eacc9413f98d41f53100d6634a1ab46843550cf869b1950d2c31e1b6806a36c80c46d87a20daec381b5928436aa4d86d4314883a6201b4c6520fa0c506a901f0d3e0321b4a4a0368bd286d061c0d9e93d1b39278366a4b05d332508386200ea86940f98c506cc9280d96f4a1b29e88364b0e06c849b0ba464a1b1cc5236318a041b310075234a1b146523620ca01f218a0d6404a1a78064361c9406c27a20d82c4a1b0187c35fa4b05d132508346200ea06940f88c506be9280d7af441af189435db0f86ba61c0d729421740c9428998d46b83148d6e6281064c401d38d282ea19a8d6c3291ad46500f80c506b10250d5003e1ad1e88359b0e06b249f0d62932158cc8620c188033a1a183de3141ac24a0357bd286ae6250d5a92c173c69420b8c503a602503dc0081ab24a0355bd106aa61c0d5294a1aa12642e719285613218a246371058c401d28d283381a185d233707b4628353c9406a67a20d4ac4a1a9187c351a5286a249f0b9a34a158068620a8c503a4025066e04307b0010350c9406a07a20d3e94a1a7927c2e6192855f32188286200e8c69419b0d0c1eb18a0d3b2501a71e8834db0e069a3250d3263e1a624a034bbd1069661c0d2a34a1a5067c347bd146887a20cf4c4319d187e33330e465c61c0abc943144526e209a4b033532185d063707a8c403250d0c64419f8c7a33718d86663178cac62818f8d1cf441a4d870339a4f469249a8cdc931196d25834898d44123100d2033507a4628324010468f9280d1cf4a19dd88233930f465a61c0b9694a156d282208a4b03a2325066464107a0c403238d0464319e8d1a04a1a3006c34580c868a0150d1201e1a21e8833fb0fc66561c8cb2c38172927c28824dc410496074263e0b9cc6e0f3988065019f8c7833718d46663170cac62718f8c423151a1c07e34300dc6850198d0802b1a0c03e341004c6810078d0000919fde88338b0f866461c0cfc94219b927c33ea4b067c314881e62019ec6520f30c5063901a8cf525019e5e9433c3d1067761c0ce093219bd262331a4b05c93250a1c6411038c401d00d282e51a083ca31419d807c33a80f06749280ce6f4a19c9e88338b1286706210cdec411989870337252866d4960b9064a19b0c5433598a466a314081a6200e7c6943348ca86681948cce328079062831c00d46669280ccaf441991894331b10866261f0b8e94a142d26a20624b039e32505c4635078cc4031b8cd46341988cc204a198008432f80f865e0150cba01e1971e8832db0fc65a61c8cb2c38171927c2aca4dc40b496073a63e0cc0c6e0f1188064f19f8c8a33719086663168cac62618f8c40315196007e32b80dc6560198caa02b195003e329804c6520078ca20091941e88327b0e040a49603c2620193808432680d864c0150c9601e192a4a0324bd286486250c8ec38191927a322a4b05c532508126200e706940f00c506410190c89250190de8832130e05c44a5081092c0e6cc940ef98806411a10c8003618fc05431f007863d9280c78f4418ed89431d30f86394a50c7093e18dd2582e1992850a314880e6200e686941708ca41de18a0c6602618da4a031abd1063461c0b8494a10192581cc99281dd3100c6633618a46543110c786320210c6202a18c003c317c94062e7a20c5ac3818b1294315a4f862a4990c5203218a24a0313bd1062661c0c4a64a1890c7c31198c86220190c42f44188187030a310461061e8c00c3817dd2822f924f45cb4960c3e036187806430e80a861c0130c0ec3917fd8702f424dc5e34998baa92d172925830d80dc61a0198c3202b186004e30bbd246167a40c2af441851870307a4c860e4988c0c92c179cc8230998f861231e8c2263c1724c403083d1060f6210c1cc411815870306a4b05e23188c18629176cc4a2e4188060b1950c14328182405430400a06077a20c0cc42181587c2f224d45e14988b8e92c181008430180f86020150c0202618018722ffb0e05f349b8be2933175125a2e324b05fe01b8bfa03317f00562fd809c5fa7a48bf2f4817e1e882fbb0e05e74a08bec93e17d527a2fa24f05f34960be063217bcc622e998805f27a20be2c3817c12842f7a5045e04990ba492c17b8c6c2ed98c85ed3100bd831e17ac6382f500785e900e0bd0f44179d8842f330f85e561c0bc892c177cc4c2ef18945dd3120ba2620178de882f130f85e161c0bc093e177d26c2ef24d45dd49a0ba092c1770c842ed98f85da3100bb231e17606382eb80785d600e0baaf4417518702e9a5085d249f0ba293617412642e781085ce01f0b9a03617300642e5b0e45ca61c0b9293717212662e3a4b45c64960b8a03717100662e180ac5c20138b7125016cde882a731345a76248b2cc38139d29a2c4252455e4960a126361290c542e0bd105b14aa8b5894917012822d524f459232a8b1a64916fcc822c598f45be7a28b7af4416c98702d825245bc4a18b7693f16952662ce24b45954960b2264916e8c862dc98fc5853198af862b15d8c4e2b2188455d3100a1032a128c63c2dc494059461c0ab892c16dc0202db30e05a449e8b6a93516892622c218f45b431a8b04631141c6542510c785b39280b64f4a169987a2c9b0e058749e8ab692c1418c6c25098a85b192a8b6125416ad8942d1b0f85aa4a50b4493e16bd2582ba98c45ae3148ad8625140866c2d68ca84a018f0b5925616ad8ac2d525585a94960ae863116a0c522b518945a79280b4cf441568c402820ca05a592b0b48f56168d8ac2d125585a14960ae66311680c522b4989450119b0b3e32a127c63c2cf00a859d0140b392561400c6824f18a859b02b0b3404a166407c2cc00a85970130b2d2501655e942ca3d1059361c09c6941161927a2aca4b049d3150b2525516464a82c6252858349f0ae4932162cc942c118f859031b0ad8632163cc4027f8cd84991950b1c31e16364ac2c625585714990b166561628c6c2b518c85893100b11250161de882c330e049b18e0b0b2561611eac2c1a5585704990b046561604c6c2b498c858031009fc33612606542bf8c7857e00f0afa01c15f24ac2bdb15857a6250af2c4815e187c2bbb0e056f3130adc62515b4c482bb495857562b0ae8c4a15cd87c2b925585714a50ae093e15bd26c2b724d456d49a0ad865615acc9a2b5192856931f0ad062013f466c27e0cd0497195092c328159c63c2b3007856500e0ac925613ecc6c24a98a056302b0ac404a158407c2b000d855f0190abd2501575e942ae3d1055b61c0a1c941156927a2aca4b04fa3150aab2501539e9c2a2bd285377a20a66c381329282293a4f45214988a2292c1424c9c24a18a855362a8aa4c5415118942a531245436240ab0c3e152187a29fb0f05574a109926351480c4a2838d385561a1092631e1509e942a0bd205063260aab2501545e9429b3d1053261c0990941149927a28fa4c4510496092462a15500822a9c9545497a50a90c4a1549e922a8bd1055061f8a7ec3e153d870298a4b051e3128a1e62014146842488c7854e9280a9af4a1531e902a598f050e3100a952561525eac2a4315852931e8a3a625151c06c2a300d05459280a88f4b150de942a13d145417a20a80c4b14fd89429f30e453d61c0a6a94b14c1258297992c52d3218a5663f14f0c6e29d98cc5243138a386251450c4228698805031a10a74336141066829c80d853801a0a6f25014d9e8828da4c450c4960a6af4a140869c2808d385340140a6725014c9e88298b12853061f0a4a931142d25828019084903150a5ef4a146926027f8d3852e6240a5ac3e14b1290295bd2851949809fc34e14a8038294bd285283270a4f2501499e88292b0e048e18e0a48f4a148cc9c27e8d3848d1940a4401c14864a02903d2c51f7a20a3cc4a147587e28e30f851b61c0a3494a146527c25824d05134960a30643145cc4027e0d0848c1950916328145863c28a80785147a50a2693013ecc9c24518a05120250a232501441e88287b12850e6210a1ac3e1431870285a4b04fa3210a1402914264a02843d285076258a0cc38141529428224f05034990a0464b1404c6628018804ff1a589fc33313f463627e0c644fb18a89f431413da4a02783d104e762709bac4a1329884261b0f84c161c097293e12a9258252193849432109da95513b12a826e25284e24a489b694813e527c27024f44d249e099293613e0c8425c18c84a21a709ee342124c66c26d31284d9624094264c13da4a0277bd104eb6250990c42130987c26030e04b749f095292c1248c8427a80d44d84a5096c63c128069c27a25204d749f09e6648135929425a98f049f1a709e4034135589425a24f049e327092064013c409427849404ef7a209d4c4a138d88426a30f84bf61c095092c1274c8427700a44ed92a89c2c4a13812942763d244eb7a209d4c3813a527e26924f84e84960966632129cc4024e0d0848f19b09cf2501399e94272bd204e449e09c692c138a4ac270b1584c561f09c095612c8c7c26f80a84de01409bb2501371e9626dbd284da7a289b2f44136189626bb10c4d661f89aac391351870269a52c4d24a509a29371341266267a4b44ce496097c64b12f0c6625898c84a63100934342133465424d8ca04cc0150996028132a4a0264bd2c4c87a2098ec4a131987c25818904c5625098894e130e4a02613d104a5310091c32813064a02603d104bf61c095e93212f989424c8d384981a7097a01c12f189425d99384971a7091834012e803825cc9404b87a5896ef4412d989425ab0f84b461c096694a12c927e258a4f84b049a095e92c12b8c8625698804961a1091a336122c6682560c784ab00f095525012a5e8825430e04a74a5094c93e129526424a990848a31b0949250128de94251312c4a161c094094b127d26624f24b449d496093864a126cc7824d18c84991a58930333125c64e24b0c9849518a0929250124de962493d10491625092092c123cc9424718c048d1930918325122c6482450c504867a288fef4411d588623730fc46361c88b2c38112d286221a4fc43749b8860933108125a209a4b04857a20912c3811b527a24424d446849888b092c1108c7a24398d443c3188824620121a4a0242bd2847262088d8c3d115d870224250444149e882292c1014694242012848301b09040321204054240009847f7a208f2c3f118987222b30e045049f886c93710bd26620fa4b4410496080833e11f807e23e80dc47c01988f602b11e804e23cbd1046b61f08c2c3811e128423424f8477496085c63111d8c52213189440f31008eb25011d1e94239bd1047261c08d493211a526223024b043432088e263e11c0c7a23798f040e310080604a11ba4a0236bd2846c7a208d6c4a11a9884234b10445f61c08d094a119d25821698c446631488486251034c402328ca8464194080404a118e4a02313d1046162508c0c42117d87c218a4d442c498881892c100469422f012845d02108b803e116c05422d00984597a208b0c3f115d87222b30e044f49f8888937110126620f24b440b496080033e115407e22a00dc45301988a402b114404e2283d1044f61c087e93e10ad26420ea4b044e321087863e1134c6c21318c844c31008972501129e94224bd1044861c0868941111d27c22324f444549e088892c10f8c6421e98c441c31007fe04a110e4a02213d284417a20880c3810fd29421f250843d4a08854932106d25821e192843b31b084863210e8c4021c8c7843818e07fc04a10de4a021b3d104356250868c4210cd87c21930e0431496085262610a0c4a213989041a31007fa04a10c24a0217bd1042e625085ac3e10b1870215a52842a49f085293610a126a213a4d0419496084c64a1094c8421218f8423310084431e10846381fe0128420928083ef44107987020ea52841c4a1083693e106926c20ca4c83fb1a5083004a105c08420b00f841501b0828032104de8820930fc41161c8820c38103d27e20724dc40d499881892d102d2581fd0cf840a01f8812037102006620380ac406013880ac391011870201a4dc402499880292d10012581ff98dc3fe31987fa62b0ff0c4e1fd98843fa31007f20370fe00561fb807c3eb62087cec3d0f5d8701e725043c949e874492c0fd806c1fa80c83f401507e60260f798721eb30e03bf49b87749330eb125a1d0a4b03f201b87e20330fc00561f7809c3ee7a487daf480fb1e881f5b0e03e649907ca9310f752581df19043ea31f07d263d0fa0c781d018803e77a207ccc420f958821ee30e03e449607726310f8cc521d9189439f31007c432a0f846501f000a83df01407bcf440f758841ee30f83bb49a87709310e792581ed81083da01f07b202a0f6004c1ebb0e43d661c07949370f212661d5a4b439d49607aa0370f500661e980ac3d201387a2f490f41e901e7bd103ce61c077c9410f3527c1e624f43cb49e079492c0f1cc641e318c43aa3100792f440f218701e3a5083c64a0876e9320ea52581e298d83b231907886200f0c63c1e10c703c100f078001c0efde881df31083bd61f0778c380eed2581db18983b531287686240ea0c401dd3d103b961f0770c380edd27c1db24d83b549a87689340e9d2581d999083b231f07626200ec063c1d78c703ae00f075a01c0eb1e881d5b0e03aa4a1075293e0ea126c1d3a4c83a6021074a03e0e9006c1d180c83a261c8742c380e8126e1cfa4cc39e496873a92c0e7006e1cd80cc39a01587320270e3e4a01c53d1032562686fcc490db587015f253435f4a4866a92c0b8066c13d8ca83987a207109550e0d2921cba50438149e86d26550d90c921cb190436231e872af450e51e881c4b0e03874a487269430e4927e1be24cc37349686d892c0da0c921c8990c39031f86b86330d4cc561a6989c33b31086686200b7c05413d007838f92806d6c380ccd2581c7007038d61c06f693d0e3126a1bca4c435b31e87166350d64c6216f00a827900f07152500e25e941beb0f436a61c06bc93d0cc925816e8cd827819507112550e1e4a81c1312837a61f070294a0de527c1c324b034c318870a6290d0cc4a16c80d838401504ee01e0e0e4ac1c131583814ab070092c0d2cc621bf98a434131286fd2500df5e8819898802db01406f92560dedeac1bd31583794ab06f092c0d28c621bb98a434031286ec32a0dd465016c00d837401504ec01e0dce4ac16b8cd027519506e40560dc40941b800f836f01506dc0260db64a01b63d2836b7a206d4c380ae92821aea4f433049604e832a0da64aa1b449503634a506b493e0d252641b1192835931f06ce6360d0cc641b318802d601b04e002a0d9403c1b249583634ab06909320d88cac1b098d834131906c06200d7e4a01af3d1035d61c04e401c0d724ac1adbd5835a4ab068e9320d64cac1ac18d834031906ae6200d5863c1aa8c702d501b04de02a0d5003c1a9c95835262b06a2c4a0d418901a7b0f834e61c068c6260d14c4a1a2189034d92b0698c560d2d8941a530f83494ab069094a0d1d27c1a324d834549a86889340d0ccac1a11934341325068063e0cfcc4019f0c7833d18e05a80360b4c06813700a826d014067801e0cee4ac1690cd826c19406740560ce409419c00f833701b066c0320cd64a019a3d283337a20664c380b95282198a4f433049605a232a0cb24a0192bd3831c7a5061cf440c29870150a5042fe49e85f09310ba12581700d3826b1950654c550ca58a818db1283216248634c480cbd87c18fb0f431661e065c9420a80c6a17b98942de027065a04209a803c18cbd283187a405ba34c0cb24a01943d2830d7a20612c380a7d28217ea4f42f649885ce92c09a4654195810432a92a8640f4a0c7d894194bd243287a2064ec3f0c5987c19330e030849605ea6250b98c4016e010826800f064b2500c91e94191bd2032231e05ca6200c864ac1903d5831f62b060063d0bd0c4a18f0cd831d19a06392500c6de9618d3d283197a28630f440c5d89618b312831561c8628c380c31296183a4b030632586086430c08c7e18998dc31231985f66270bccc4a17598842e431006223360c4066816d010830f01b05b60340c3a4a0186bd102f249885c692c0c31e9416c813830b19405b004e0c2a4a0184bd10308625060ec3e0bf126217124b02d71a104ce32a0c19e94178a4c02d6027060ac480c1187c181a5203027a505e09300c0463816a81383007a505fe64e0bfa4a017ebd102fc61c04ca01c0bede9417d19382f918e05a804e099005017c49402f77a585ecf440bd589417a30fc2f361f05e4c380bc529417824f828749a05d492c0bbcc8617718802ed18f05a6042098c05413100a02ec00f05d6f4a0ba92601690d3826119405d204a0ba24a0173bd102e662505cac420b9187c171b0e02e249605a23420b8405217049402df7a505bcc4b0b7587016e25282db49e05b49320b64c9616c18cc2d731005ac34b0b5466616a0c6c2d318c85a43150b44628166c9402c77a2057cc4e0ad1894150b10829a61f0530c380a4127c140a4b027b1a704d63420b112aa161a5502b34a505729490ac929016824f82b749e855293c0a8126c167990828f31904f204e0b3808413500d82b16250560c4809e0698166c9402c67a20584c4a0a7d88414cb0f829761c051c93e0a012581348d082cc01a855e94a0a34c7813b81382cb4a4055c93e0b28c90156a52828c31e059233409d809c156312828b49e04ea34e099c68016401282c7928058cf440b0589415d31082ab61f052cc3809fd25813a0d082c501485892550ae189415ba5282c37a48584f440b0587016024fc2a949f057e92c0a28c6413f188027302104cc0360afa4a015ebd282bc7a4057693c0ae925815cc9582b862b0538c3e0add2ac14498f82b6195056a3280ad24a0159bd2c2b27a50562f450ac1e88157b12c2ae621855ac3f0ab1872155b0e02aa4a5855294a0aa126e153a4cc2a6496854a92c0a54c9614998cc28831904fa6200a906541518ca0271021054402a09c8050150c9402a07a5853ef440a7989414eb0f82873120538c4a0a6d29c14d49402997a204f8620099405014c49402977a2052cc380a1926414ab128270027052831c09bc09c149b128292327052231c09b809c1318100290928051ef4b0a39e88146b12828c61f0516c380a29294144a4fc28849f050e9340a19258142990c284310050631e09b408413200d826201a050401e0a064a01403d1027f61c04fc94a09f527c13e24c826c1a104c233609ee4a013d3d2827962584f0c3809dd29613b24cc27549684e892c09ccc9413918f027131904e034b09bc6661370c9c26d19304d831409ae4a01353d2c2697a204d0c4a099d258133192826531804c8326098c64a1310c9026118a04baf450959e88126310c24561f8474c3908c1870111250c21a49f841c937081d2660fba4b41ea49604b8f44098187012224f425f49a847e93108bd25810c98f425e31a842663107a4c4012ec94025c7a50492c41090d87a11730e021f4a0843093d07a12580ee0d2825b02504b4036096406412c00a825701304acf44094187e11cb0e422d61c044e93f083526e10324cc1f649683ce92c076c67c12a80fc25401b84a60330948056128809c2507a20484c3e08e1870127a50823f49f049c92c0814c6212698a41fd31283cc62009324a0125bd2824a7a20492c38090526412024c423749604166410920c7c12398f424631e03ca6200768094122c9402447a50486f440909894120b108240620846cc3808fd29411f24b0204318847a62907ecc4a0f2188023c1950476328076409411d49402397a20470c4a08dd88411b30f820849a8406931078d2580ec0d28235025046804208cc07c11900a82310130460f4408bd87e11730e422d61c044c93f086d26e10ba4cc1f549683c492c075c67c11600fc22b01b845403308a4056114009c2277a2044cc38085927c10124c81f4496044a642084cc7c11218d81fd3190446620088a4a0110bd282207a2043ec38082d28210f24f821d49e843893c086d25810a98c821431883e6620075809410d49402197a50430f44085d87010b25282154a1042894108052640f924b0213325042463607ecc64108988021018f041e31c0754094107494020d7a20418c4a082d88410530f820961c041092c0800c4c0ff98941fe31203e26200750094103c9402067a2040ac4a081187c101b0e02024a5040293e080126c0ffa4d41fe49a03e092c07f4c940fe19081fb31f03f462007e463c0fc0c701d302503ef25007d9e880fab0e01f44a503e694207c927c0f8a4d81f049903a434a07bc0940f701081ed01f03d803607ac0640f53d101e961f83d0c39079d8700f324fc1e549b83c8933078d25a0f124b01d119f03c203f078006e0ef80cc1de01583ba02707718720edb0e01da49b83b2933076125a0eba4b01d631b83aa6330750c560e9989c1d231083a2620074006e0e780ac1ce00f8382f4506cde880cfb10c19461f82fec3905c58700ab250c14749f825a937047926608124b40ed49601a064302f0c6e05298ac08c31000de343016c66e0220cac02b18a0380f4506fde880e6b0e41cc61c0336943064d27e0c924f41cb49b839493507252660c5a4c417e49682e092c0548c860a318fc14531e8390637071cc6a0e318cc139318825862b0474c4e08098840ec3100198343071466e0e20cd40bb195814831f022c628035810c1c301b83840350168056021807c02a00403832500701e960dfbd281aa6258334c41064587e0c830f417d61c82dec3805952960a8a50414449f828693d04ad26e08e24cc10049681d692c0370c9406599040ba31b814662b0228c4003d8d2806a1a080b233701086560148c501be025037a03706f006c0dd80c81ba015837202a06e004c0db807c1b600f036a01306d00240d9bd101a961f82f8c3905b98700b224fc12a49b823693303fd25a07524b00db31f01726370288c56044988007a19f00b033701046560140c501b201f836203706c00660d780ac1ae013835a01f06b00260d580241aa7a28352f4406658860c7b0f817b61c0350943069d2840c5a4f81a649602a06430508c7e09198dc11a318834a62b0690c5208798940fe31081d262003286860590cdc1a31958344329028463e0440c5006902180a203706840560d000a404000f804e008067e4a00cf3d2c19d7a50338f44066d8960cd30e01994a5831c93306352640c624c417a49602c664b049cc820cc18fc19731f032c63d0654c780a098cc11931381fa62103a0c4006d0d280b61a0814031f021c62803c8128055020807e01f00980100ca49401937a58324f4a0645e8a0c83d1018f625031cc4306358840c6310417961c031694a06292580b1192c14b321828063f0488c6e08c18c418931583106290430c4a07e18840e731001b234a031c6860588cdc187195830c32a06146520c20ca009f18f810c31401e0094033010c05001b830602b06080540c080a4180014007c01f00940100bfc94017e7a582faf4505f1e880bdb12817a62102f2c3e05852960a5250c13f49f8242935045d26207da4b40e649601b064a0318c8605818d409e315810a62001dc6940328d0c04f19a807a32b00906280bc012817702102ec03e05d40540ba009817300f02e401205c5e880b830fc16f61c82dcc38058127e0a4a4dc13e49981f492d039525806b98f80c531b813a62b0210c4003b0cf806419b807832b008c6280b680fc16c01b82d603305a80560b4809c16800f82ce01305980120b2bd141647a202c6c43058987e0b0b0e416061c029094304f527c09024dc11649901f292c057cc860af190813931f02ba6370570c6c08798c815b310018834302bc66e0498cac15a18f82b231d020c628031810c04e01b806402b056003e0ab807402200402ad2500555e960aa3d281537a202a4c4b05458700a8252c1274a0829e93f053927c0a6a4f414c49e0296933052925a0a4a4b0148325827863304ecc6409d18c411531381f0620035869404d0d040ae195810431401d409401c810404d0158042008051e4a00a33d2c1457a50288f45050de880a1312c1416218280c3f04fd87209f30e013d4a5027894304ed28409d250411f49b822893203dd25809c992813831b826e6360430c6409b18800d51a5018234302b466e0490cac13518f826831e04cc63a0990c7008118a00e804a018008602600dc031015826201f04c003c097807412e00e004000804b64a00963d2c12b7a28254f4404a58960943128127621024cc3f049587c09230e01234a5824493f0485258090192c11f31f82266270448c4c088989411031201ec62003506940600d0c09719a810031401cc09402f810c03601a803e008047a4a008ebd2c11c7a28236f44046989408cb10c11861f022ec38045929408aa50c11449f0226937044926c088a4d411049a01ea92c043cc94087190c10d321021863e042cc400698d280bf1a1815433702a466a0488cac090194821431f042463c0840c7410718e00fe31401c809402f010c04901b809003500c005601780a410600f820a01e041003a081807001e00402052500405e960803d140ff7a201fcc4b03f588607e30fc0fb61c81f4c3803e529407c25080f749f01ec93603d526406919280be3218150637023cc5203f18800711a500ba343011c66e0170ca401d18a01e804a03cc08407900f80f101b01e003203bc03c07700480ed7a201d8c3f03ad87207530e00e949f81d0937039d26607324b40e549601a263e02f4c6e05398ac07d31000e033e017066e0230cac01c18a01c803f038c06e07100cc0e101581c0027037c03e06f004c0dd00481b8c39036d87006d24dc0d949981b092d035d25806b18dc0d531981a862b034cc4e06918840d131001a1250033de960673d280cd7a20198c4b032d870065252c0b64a0819293f032127a063a4cc0c6496818a92c0310c9604d19040c331f818463d0304c6606018ac0bf313817c62102f4c400530ca808e18f017925002ede9605d3d140b97a20170c4b02dd89405b31080b561f8168c3e02cd870059252c0b149f816092c02bcc96057190c0ad31f812e63502b0c6605598c40aa313815262502a0c4205398800a61a1011a31e02964a00523d2c0a37a28144f440285896050310c09f61f813cc39027587004e252c09b4a50134942026527e04c24f809749b012c933025526404a24b0093325812463f0244c6604818c808f310011c342023466c0463d1008b61f8114c39022587004424fc08749b810c933021525a04224b008331f81046370204c6604018ac07f31380fc62101f4c4003e00f807b61c80f4c3801e526e03c24cc07749680ec92c01d4c6e03a18cc07331580e462701c4c42038188006f92800dcf4b01b5e940363d1006b62580d4c3801a529602aa50406849f80ce93d0199266032a4b406449600c664b00e4c8203118fc06131e80c0633017cc5602f189c05d31080b86200114054016807805b92800b4f4b0165e8a02c3d1005762580acc4a015588402a30fc05361f00a4c38014529602824fc04f496009c64b0134c8602618fc03631a80966330128c62024989c048312808e6210118c40022810802c00f0089250010de960213d140417a20080c4b00fd88601f30fc03d61c8078c3800ed29601d25280394a1007093f00dd27c01b24d8035499806893200cd258019192c03131f806063300bcc64017188002d021005803600ade8801530fc02961c8050c38009d27e01324dc025499804892d008d25801118fc02131b8040633007cc5600f189c01d3108038620006c07c00d3d1001961f8030c39005d87000b24fc01549b8028933004d25a00924b001131f8020637003cc6600718ac00d3138018621002cc400050cf800919b801032b001c63e0030c5000501f0008037000c056001007c001004000003f 20 6 13 13 1 8
def c0Data : Forest := fun i => decodeNode 12 25 0xa3e44661f1893cf7f0147b99893dc8c61edc630f6949e7ad18a3d58051e90624f471947908cc3c71279e1e630f0b0147819893c08c61dfc630ef949e77598a3b98661dbe028ed831276b8cc3b34661d98630ec93187640073a90039d3c330e8c49e74580a3a18661ce693ce7201473680a3904051c76630e2531e7120073864c61c0863ce0300e6fc00a3718051b7e628dab61c6d424b36a0c65b5001cda761c6d324b3698c65b4c628d8c1946c600a3624051b04f48d7f00e6bf18f35d4039ad4f48d6600e6b298fb58867dac4328d5d0146aabd23548039aa2f48d4819e6a40c7351de91a8863cd441946a198f34ec039a60f48d2c00e69598fb4a067da50010ce061e66d0cc3368039992c3ccc03186600ca32c4051962c3ccad194656b0f32ac639956f48ca400e65180a328003993a03cc90024646a4f31fcc798eaf48c6501463118f3181e918bc63cc587a462b8cf3159e918a863ec5100f62898a313405189a930c4c0146258cf3128c9189263cc4131a6200ca30ec051876028c3719461a24fb0bcc7d85ec48c2701a61298d3064c5182c028c1649f60a80d3050069826932c1201a607b0fb004c7d802034bfd4985fe0cf2fede917f2028bf87a45fba4c2fd80397ec63cbf549e5f818a2fc00397e001cbef31e5f72522fb52797c8334be331a5ee8072f740397b0634bd531f5e80cfaf4067979493dbc601a5da98a2ed0c6976201cbb149f5d824caec0c7d760634bae61edd630faead27d75602abab49e5d424c2ea005174c932ba40145cc30fae54c4b72a33eb9519e5c93d22e4005171ef48b8e4985c68072e34679718334b8561edc1b0f6e086516a2010b2261e58c8cc2c64039616c3cafe31857f0ca2bcc0515e6c3caef014577b0f2bb40395da01cae6014571bd22b800395be33cad21a4567a4f2b08c79570f48aa719455218f2a89e9154063ca9b7a454d3d22a60c7d52a01ea9531e54998a2a3c65151e930a8e0145468cf2a30c9151663ca8331a5410ca29f80514fa328a7901453724fa9b0c7d4d8c48a6919a53398d296cc514b293ea5801452b8cd29586694aa932a5401a52830fa90cc7d486034a3f49851f0cf28f5e91476028a3a7a451ca4c28e003947063ca3749e51918a28c863946401ca3131e51825228bd27944c334a2531a510007287cc6943433ca1149ed068072828c7d41033ea0819a4fb98a27d8c693e893e9f34994f998fa7cc0393e46349f061ecf730fa7b527d3da32a9ed49e4f524c27a92653ce0289e60144ed30fa75cc4b3ae33e9d731e4ea3d227480513a2f489d04984e7807273cc7939c3349c761ece2b0f671065132664896d1a44b618f25a0c692ce63496531a4b1a4f2580c692be33495d19a4ad9922564c512b00289584a44ab98d25580392ac6489543144a98ca254d2912a463495118e4a8a4f253987929af499407a4c9e810245006d22434091119b487bd12431e891fcc388fe31f47f3d123f58711fa63e8fd19ac7d80d63ede891f4f448f861c47c3d123d98711ec63e8f6319c7b18823d803f1ecf448f461c47a18fa3d0c671e86208f400fc7a18f23ccc791def448e361f471988238c63d1c601e8e361c46fb0e23798711ba93c8da01e46d00d234467919ec3c8cb31a46380d631de8918a0298c461c461a4de30d26718692c8c3015c61bd1230987118433c8c101a45d0cf22e1e89168c388b449f45a24ce2d125916863e8b4319c5a18ae2d0c4f1686208b461e45918d22b806b15cf448ac014c55b0e22a926f1549338aa49645500ae2a9e89152c388a919e45424f227cc511303288987a244bb0e225d25912e62a89719544bbd1224587112293e891496448bd1223d87111e93e88f49644798d21fc6690fe04086401a41480aa09866904a32a8227a240fbd1204587102293e8117a240830e204127d02033580e01ac073d12035e89018c3880c7a240530e202927d01493380a49640500ae029e89010c3880849f40424ce02125901002b8087a240030e2001278ffc93c7fa7a23f230f9f91258fc832a7e40153f230e1f75870fb892c7dc61c3eda4b1f6d278fa403c7d20143e5a4f1f25278f8a3347c001abe03d11ef8050f7601c7ba7a23dcb0e1ee403af7201d7b861c3dba4b1edcc6ef6e6337b73103db807dedde88f6ac387b54963daa4f1ed0050f5a93c7ab7a23d3b0e1e9d258f4e63e7a7319bd39881e9c67cf4e3337a718fbd38c6de9c628f4e93c7a519a3d000d5e81e88f3c02879b00e3cd3d11e65870f3201d79900ebcc30e1e5d258f2e637797319bcb9881e5c03ef2ef4479561c3caa4b1e55278f28f4478361c3c1a4f9e0c050f04f4478161c3c0a4f9e04c68ef233477961c3b5a4c9dad87ced4c3e7693203b3bd11d95870eca93e7657a23b1b0e1d8d27cec692c7637a23b0b0e1d8527cec292c76149a3ad8cd1d6c068eb6c387594993aca4f9d6127ceae64075549a3a98cd1d48068ea4f4475061c3a824f9d41264ea0f4474e61c3a724f9d39264e9c92c74e31f3a71881d39e88e98c3874c49f3a624c9d31258e9863e74c3103a60cd1d20068e9033474401a3a218d1d0866ae840357427a23a000d5d01870e7c92c73e19439e80a1cf5e88e78c3e73c61c39e24f9cf1258e7832a73c19439e00a9cf0050e78f4473b61c39d80a9cec050e74c3873861c39ba4f1cd9260e6cf447337a239930f9cc9e88e60f4472f61f397a4b1cbc050e5cf4472b61c39598f9cade88e54c3872a31f3953d11c9d870e4e93e7274993938099c9c068e4893e72349e3914951c78050e3af4471b61c38da4f9c6d264e3692c71b31f38d98ddc6cc66e3662071b31eb8d18c5c68c80e32f497147a5389a529c4c054e260357117a2387bd11c35870e1af4970c3213860075c3187ae16c3870b49638598ddc2cc66e1662070b00fb85bd29c29294e1464a70a00f3850075c28038e14f4470961c384a4b1c24668e0c93e70549e38218f9c0e4a8dfe0286fe7a237e30e1bf127cdf89326fc49637e18f9bf0c6edf86336fc31037e18f5becc62df66406fa49f37cbd11be1870df063e6f831bb7c18cdbe0c40df033e6f819bb7c0ccdbe063edf031b6f818a37c3d25bcde94de494a6f219537900d5bc1e88ddcf446ec61c3763d25bacc84dd601d6eb61eb7530e1ba9258dd46376ea319b751881ba803edd4f4a6e94a53749929ba403cdd201d6e900e374bd11ba1870dd092c6e849e36b98a1b40650da0f446cf61c367a4b1b3cc54d9e32a6cf01e3673d11b1d870d8e92c6c731f3639881b1de88d8ac386c549636298f9b14c40d8a6346c119a36098d1af0668d789306ba7a235c30e1ae1258d7063e6b831035c3d11ad9870d6c92c6b631f35b1881ad8650d460286a331434f8ca1a7c080d04f4467661c33b18a19bc650cdef4466b61c335a4f99ad258cd631c66a7a233430e19a127ccd092c66819e33224d198cc68cc6f4465a18e32998a18e4650c72f4461701430b3d21855e90c2831c61300e309b0e1848c40c2431e61200f3093d21840c78c20f4860f61c305a4b182cc6cc1601c60a61c304a4b1825e90c0e93c60731a3030cd1819e88bf40345f97a42fc3d217dc650bec0285f661c2faa4b17d4654bea02a5f57a42fa00f17d1e90be293c5f17a42f830e17b1258bd86205ec19b2f600417ad870bd492c5ea3102f53d217a0668bce0345e749a2f18cd178c068bc69345e11942f080a1785870bbc9325de4962ef3d21775278bba9305dd31e2ee98c1774638bb801c5dc49a2ed98d1769870bb292c5d931baec98cd764c40bb26345d80082ec30e175d258bae6335d73102ebbd21751278ba86285d31942e998a1744650ba2f485ca01e2e518a1724650b92c385c70082e11921705290b800105bf3242dea5216ede88b7003e5b83242db25216d64a8b5d2545ac92a2d218a168c050b460485a200e2cfbd29679294b3c01c59592a2c7c9516364a8b0863458300e2c18121604020afef4a57e3252bf49515f0068af264c57792a2bb24d15d9268aea93457401a2ba49515cd268ae693457249a2b880a15c5e94adc94a56e49f2b724f15b9264add25456d00e2b6c9515b1268ad801c56b00e2b501215a4c68ad094856731a2b38d3159c020acef4a5663252b318f9598c7aacc63c56600e2ae98d1564068ab29305583242ac24c155cc68aae94255301a2a8bd11535e88a9925454a01a2a4b12951d294a8e9425441a12a218d1504068a8263654019b2a000d9500038a78f4a53b62529da5294ede94a74c4a53a4a529d24b14e8652a7432553a01529d00a14e9e88a72c3f53961ca9cb0e14e527ca7204053619a29881014c0068a5cc3e52d02029630f94ac080a5404052562429230f149187ca466405217a4a8f80d1479e94a3ac4a51d49b28e8cd947406ca3a03451d61f28db0f9468050a34c4851961e28cb0f945d87ca2c3405157a42878cd143927ca12f485067a2282b0e141527ca0af4a5046252822529410054a0802850492a281807140a4a8a00c3c4ff00827f80413f9e949fa94a4fd49927e99293f4c649fa0124fd49e27da4d13e80509f49484f931827c98c13e06689f06424ed0142753d11399e889caf484e492a27100a13852949be64a4df32126e0d093700689ae9404d401426a24d534c6549a602a4d331e26900a1345e9499c94a4ce3252673d2933529499a64a4cd31b26698c9334c4099a01e4cd00e266bd1133187e998c394cc61c26624fd33126e9989334cc496a6624b1330c7c998f494c87a5263b12931c06c98e0344c601a25f80d12f529097893c4bc49f25d99012e406896cf494b4014259bd292c9894964c3e4b24a525924d52c865496402a4b20142593d112c587e962c384b149f258a4c92c529095e93c4af49a257a4d12b927c95a93e4ac49a2560ca129cc7c9492544a10142503d21275e88938c3849c49624e18f9271e94936c4a49b498a4d992926c03c93601c49b92a24d0041264020930f4a4974a524ba4c925cc9492e63249700924bbd25249e92920f4448f61c24798f923de88918c3f48c61c24624f9230c7c91833748c18a2460049230c7891293c48831e23c80a11d06388e2f4447061c23818811c063c8e063c46b3142348ca11a5e888cac3846549f232a4b11952788c26344607a222ba4f113c0688943284477a222330e111925888c32a44601e222a4f10fcc6887a31c43d7a221cb0e10e525887263e43931021c8cd10d126885e93442e19a21724d10b126885632842b7a221430e10a127c850932428496214190109c63884e93c42649821318f1098c6084c31c42549a21218d108de88844c3842249621118f9088c4084493c41d31420e18a1069e8882203c40f3142073d1103187081863c40419420180a100d87080293c40018e1ff8070ffd2687fa31c3fd00e1feb0e0fed2587f66303f94981fc3d10fb80507daf483ec7a41f58c70fa80387d4c383e93101f48c78fa403c7d2f483e731e1f3bd20f998707c492c3e200e1f0b0e0f812587c06363e07a41ef24f0f78c687ba3343dd7a21e880d0f41e9079ef483ce1941e680a0f3587079892c3cc1951e600a8f31e9079603c3cb7a41e424f0f21e9078ec383c34961e19880f0c020784c383c14961e09880f0466c782f483bf19a1df00d0ef92687743343ba01a1dd24d0ee06507700283b861c1daa4c8ed525876af483b449e1da24c0ed0c787686303b418e1d98070ecd2687646343b161c1d824b0ec0c667606203b031a1d78040ebd87075c92c3ae31b9d718cceb8c4075cf483ab49e1d598a0ea86507546283a81941d43d20e840787426283a01941d030e0e780387326483984a41cb8070e58c907289483927a21c78cf8e3cc9071a94838c92a1c2c950e0e4a86f662837a1941bd0120de5e946ec94a37600e1ba80a0db24a86cd25436492a1ad98d0d686386b40483587a51ab1928d580206ab25435319a1a81930d3a4a869a93434d49a1a624d0d2c66869725434a49a1a524d0d252686903283487a51a2a528d1527c68a93c3454991a2c950d1063868925434349a1a18c70d086386820483404a419f98d0cfc69867ef4a33e32519f18f8cf8c7a67c63c33e31a19e8040cf405066863433019a19824c0cbcc9065e93032e31a1972508ca8668650f443247a2191c950c84668640c4a31e4a518f2508c6c08463663431819a18c18d8c5c66c62e03631718e189bd28c4989462494a3124961890ca4c4864a624f4431161f988b0e4c4587062293e3117a51883128c4129462002a3100141880d00c34c6861034030719a182b0f8c10680606c3e3021a01808d00bf18905f6c3c2fb61f17d1900be1e925ec3342f57a517a3128bd126c5e83362f419a17a00d8bd187c5e4c3e2f1194178b120bc18785e0c3e2ee61f1769900bb1e905cc6342e549f1703d20b75e885b8c382dc49f16e3d28b6d8945b694a2db01516d80a0b6e4a85b401c2d992a16bb0f0b580205ac0102d57a516a2528b512645a864a2d431916a0048b512785a49342d1194168a520b40c605a06302cf19a1679908b10650582f442bd7a215e3d20aee4a85723282b84a515b1928ad8c845660422b319a1572500aac6505569352aa19515500a8aa8c785523282a87a5152a528a94c9454a6362a53191529880a95e88548c3f2a461c95230e0a9127e5489372a449995224b4a9125854863e2a47a5151a528a8cc9454601e2a300e151bd24a7de9453cc4a29e19b14f0cd0a7466852c3342944a4149a4f0a4cc7c52464029019a146bd24a2c650514f4a289625144b0f8a252945129352891951448ca0a24054512f4428861f94430e0a2127c5109322884a414324f0a1926850c93428531f14218d0a1127c50662827e31f13dc9509e00504eef482747a2139b0e09cd2584e663e2737a513931289c92624e464a27200f13900709ca4a84e2010270008137bd289b92944dc93226e32513718c89b80244dcf492697a4933bd109998704cc63e2667a2131b0fc98d8704c693e26331f1318cdc98c6284c601226331e13024f097cc784a002824b18e1243d1091d87048e62024718f12398f0908c504803282407a211e30e08f127c47892c23c49e11c18d08dde8845c93c22601a1108ca0879e8843ac3821d49610e8ca887407843893c21631a10a0c70851e88420c3821049610818f8840c4042033420b49a10324d081466840a93420349a1010ca0809e883fec381ff49f0ffa4c87fd2583fe6401fe18e0ff24f07f52603fa63c1fd3180fe8c707f12683f66341fa7a20fcb0e07e52583f263e1f93100fca4f07d0c503e66281f17a20f400f0798c503caf441e361c0f198f076c6503b40281da61c0ec24f075c6383ac01c1d649a0ea0c707500383a8c381d24960e918c074126039e01e1ce0090e70124734c9039863c1cb6200e518a07286523943281ca0148e500a072929039293c1c84a00e398d071c63a38e31c1c700e8e3807071d87038c9351c64988e318d4718c6238cc381c449a8e224c4710c6a3886311c43208e08d047058823809411c03208e00d047024a037ac4a1bd9280de3d286f24a037494a1ba9280dcbd286e64a036ef4b1b73250dbc9406d5e9636a34a1b50210d980d86cc05436601e1b39280d93d286c927a3652501b11a10d880d86c405436201e1b19280d831286c187c3612501af19b0d781086bc05435e01e1af9280d725286b927c35c9321ae9280d699286b4c7c35a6321ad61e8d624f46b00803560341ab0208d500d46a8c9035263c1a87a20d380f869de8834ac3e1a57a50d23d1068d87c346f4a1a27a20d0b0f8685e8833d25019d0140ce8cd467006a33925019b7a50cd8c706640383332501987a50cc188066063c33001e1989280cbbd1065c63832e01c1977a20cb30fc65987032c93f1963100cb0c7c65863c32c01f19600f0cb31006506823280411947a20c9b10864c6863260431939280c8812864406a322f441903240c7c940639e9431cc4a18e31e8c718f063a4a031af4a18d7a20c618a063065031802818c9280c5bd2862d88431604a18b9280c4bd106258943132501877a50c3bd1061d89430ec3f18761c0c3a50861c63a30e0371879280c33d2c619e8830cc4a1867a20c2b0fc61587230ac3818549f8c2a4f861525830a6371851938c28ca06124a0306f4a1837a20c1b12860d87e306c381834a10c18c7460c06e30601d18300e0c1c940609e96304f441826250c13d1060587e302c3918161c0c0a4fc60527c30292c18131b8c08c9c604c822fe34117f9280be81045f407a2fa01117d7a20be31085f126a2f863517c19a8be49405ede942f6c3817b49e8bda4f05ee4a02f4f4a17a7a20bd24d45e8c6a2f463417a19a8bd0cd05e9e882f2c3e1799280bc3d285e18942f12501777a20bbb1285de4a02ecf441764a50bb24f85da4a02eaf441756250bab0f85d64a02e8f441743250ba18f85d24a02e6f441731a50b98cf85cd8702e293517131a8b88cd45c64a02e0f4a1700250b800d85c00642e002a17000f0b83d105bc07e2de03716f0198b780ac5bc03e2de01316f0078b780245bde882dc04216e01b0b700a85b803c2dd25016d7a50b6b1285b58702da93d16d9280b63d105b06842d803616c0150b600785b24a02d6f4416b6250b5b0f85ae4a02d4f4416a19b0b501085a80542d401e16a9280b4bd105a52942d293e1694990b480c85a64a02d0f441683250b418f85a0c642d00321687a20b380d05980502cc0351650148b298d058c6682c603416301a0b13d1058406a2c2c4816049e0afa4b057de882bac3e15d7a20ae30e057007c2b8c4a15b7a20ad30e056927c2b4c4a1597a20ac30e056127c2b0f441559280aa00d055066a2a60351539280a93d285486502a00281509280a7bd2853d25829e32a14f0150a7c940539e8829c32814e0140a73d1053587e29ac3814d4960a68cac53465429a02b14d0150a68ca053005029925014a7a50a53d1052987029403e14a01e0a5312052528028e3411470208a3bd1051928428c3431460218a3494051009428802914431a0a1a4d050466828203414101a0a049404fde9427ef4413f01a89fbd104f987027cc4813d92809e3d284f189427893d13c49e09e24b04f24a0276f4a13b61c09dbd104e987027463413a18e09d00704ea4a0270f4413862509c30f84e127c2712501377a509bb0e04dd28426e04a13792809abd284d5e8826ac381354a509aa4fc4d525826a64213519b09a80ac4d64a0268f4b1347a209a30e04d1294268f4413361f899b0e44cd87026693f13349b899a4cc4cd25a26692c13331f89998f84ccc4e26662013319b8998c704ca4a0262f4a1317a2098b0e04c529426293f13149609899084c466c26202b13100889880404c64a0260f4b1307a209830e04c1294260f4412f61f897b0e44bd87025e93f12f49b897a4cc4bd25a25e92c12f31f89798f84bcc4e25e62012f19b8978d044b408225b25012b020895bd104a58702532501287a50940cd049c06824f2501267a50933d1049989424cc3812619b0930cd049806c24c034126928092bd104946502460281239280913d10489894244c3e12218e0900070480c8023c34111e02088f010047406823a02811d92808e010447006a23802911c7a208da4d046c66a23603511b92808cbd28465e8823293411919a88c8cd046406a23203411992808c3d1046009423003e1187a208bb0f845d87022e93411719488b80a445e4a022af4a1157a208ab12845587c22ac3811549a08a8ca445465022a02911501408ac94044de88226c4a11361f089c940449e88224c4a11261f0893d1044587e222c3911161c088a4fc44527c222933111499088a4b0445e8822064011018e088007044126821f25010e7a508724f043926021c92c10e31e08718c043a4a021af4a10d7a20868c7043403821b25010c7a208624d043009421803e10c625085a50042cc9c21725010a7a2085252842928621493f10a49608518d042868421402b10a928084bd2c425e88212c381094a5084a4f8425e88210c3f10861c88430e042126e21092c10831f88418f8420c6621062010819b8840cac42189420e9401073270838c7041e4a020cf441064a5083250c41927e20c92c10631a0830d0841805620c0111060080834940415e9620af4410561c082a52841527c20af4410461f88230e441187020893710449608218fc410c7c2086331043100820cdc4106562086411021a0881494040006a20003110000888018d03f46681fb2500fb7a207d80d43ec0621f6f440fa61c07d25083e926c1f46290fa19487d49403e5e941f2c380f949e87ca4f03e52581f32500f87a507c3d103e18701f09360f831487c18a03e06521f03280f892807bbd103dd8941eec3e0f749607bc9403d9e881ecc4a0f661f07b30e03d92841ec6290f631407b0ca43d86501ecf440f561c07aa4f83d52641eb2500f47a507a31283d12581e92500f37a2079b0e03cd2941e69320f39280793d103c98941e4c3e0f24a507924f83ca4a01e2f440f14a5078a4f83c64a01e0f440f061c07819283c0c7c1e12500ef7a2077b0e03bc6941de33e0ef61c076a4d43b4c6a1da3350ed9280763d283b00941d80360ec01907600a83b003c1d8f440eb01f87580dc3ac0661d602b0eb00f875804c3ac01e1d60090eb7a207525083a92581d46290ea19487549403a5e941d2f440e961c07480f83a40781d32500e87a50743d103a18941d0c420e862087425283a12581d062a0e831487418a03a06541d03290e8194074494039de881cec4a0e7621073b0f839c0941ce0420e701f07380a839c03c1cef440e661f87330e43998701cc03f0e601b87300cc3980561cc01f0e6009873003c3980121ccf440e561c072810839406c1ca02a0e500f072c940391e941c8c4a0e461c07224f43912581c92500e37a2071b0e038c6841c60360e3015071807838e4a01c4f440e262507130f83892941c493e0e24960714940385e881c2c380e119b07081083840541c201e0e19280703d103818701c094a0e049f07024c83800641c12500df7a206fb0e037cc941be63e0df31906f80c837de881bcc380de01b06e80c83740541ba0260dd01b86e00cc3700561b80270dc7a486dbd2036de881b6c380db31f06d98f436cc781b6f440da62106d31043692581b46290da19506d0ca03680541b40280da7a206cb10836587c1b20420d901f06c80a836404c1b2c390d861c06c00dc3600661b002b0d801386c3d2435de901aef440d761c06ba4f835d27a1ae93c0d749606bbd103598701ac9420d64a086b18d8358c401ac31e0d618e06b00783580381acf440d562106ab0f83558701aa92c0d57a206a30f83518701a893e0d449b06a24d43512681a86420d431f06a188035063c1a831c0d400f06a0070351e881a6c380d34a1069a4f834d26c1a69320d302106980f834c06c1a60320d361c86930e034926e1a49330d249686924b034806e1a40330d2015869009c349e881a09410d03208683d1433de8819e9430cf49f867990c33cc7e19f2500ce00806730e033526a19a6350cd9280663d283324aa1972540cb49606598a432c6541972560ca62b06525583292581946290ca928064bd103264ac190f560c862b06425583212581906290c819506400a83200501912560c702b063812831c07c18e02a0c7013063c940319e9418cf440c661c06349543164a818a6360c53100628c783164ac1889560c432b06218d8310c401892500c37a2061b0e030e4ac184f560c24ab0611958308c6c1846200c218f06100783080381852560c162b060b128305890182c3e0c161c060c9583018ac180c4a0c061f060255830129418093e0c049b06024d43012681806560c03268601928300c7c1806200c018f06000783000381812560bf02b05f81282fc07c17e0360bf01905fc9402f9e9417cf440be61c05f24f42f925817cc3e0bc4a105e0d082f24a01740410ba92a85cbd242e1e88170c3f0b861c05c49402dde9416ef480b731e05bc9582d9eac16cc560b601b05b00d02da4a016af4b0b57a505abd142d5e8816ac4b0b562505ab0e42d587016a6370b531985a8cd82d406c16a0340b592805a3d102d1e941660280b2928058bd102c5894162c3e0b17a505831202bd87c15e9480af7a505700702b9e9415a64e0ad9280563d102b1870158f4a0ab32705580702ae4a0154f4b0aa7a205531282a987e154c3e0aa61c05525282a927c1546430aa3100550c782a803c154f4a0a949805481282a64a0150f440a862505431082a187c150c380a849605400a42a24a014ef4a0a7625853b0e029d29414e93c0a7499053992c29cc6614e6200a71a58538ccc29c63614e3190a718a8538c5029d27c14a6420a51a1052c94028c06a1469480a132405080d028009413f25009e7a204f00a427a4aa13af4909c7a204e30e027127e13892c09c92804dbd2826de9013693c09b49604dc9582698ac13495609a01504d00a026a4a0132f4b0997a504cbd14265e88132c4b09962184cb0fc265872132c380994a584ca52826526e13293309949684ca4b026465413202a09901404cc940261e96130f4409862504c30f826189412e94e09792804b3d1025a4a012af4409561c04ab128250038126c4a092327049007024a4a0122f4b0917a2048b12824587c122c380914a5048a4fc24527c122934091496048990c244c4012231e09100f048c940241e88120c380904a504824f824126412125008f7a5047b12c23d87011e94b08f499847a4b423d25811e64a08f31e04798c823c69611e33308f1938478c9823c62811f25008e7a58473d1023989411c92c08e32504718c023864c11c32508e1920470c5023987011893508c31a846494022de9411604a08b01b04580c822c05411602608b7a204500fc22806e11403308a015845009c229e8811294208949604498a42264a0110f4a0887a204430e0220c7c11063d08831e044494021de9410ef44087625043b10821d88210e94a08749604398a421c65410e3280879280433d1021989410cc4208661f043012821808410c03e0860150430098219e8810ac3f08561c842b0e021407e10a03708501984280ac21404e10af4408461c0421908210c6c108620084928041bd2820de88106c3808349f041a4f420d27810692c0839280413d28209e88104c380824a5041250820928210464a08231b041188020863c10431c082928040bd10205894102c4208161f040b0e02052581032500807a2040312820187c100c380804a504024f820126c10093508049a0401928200c8410063e0803100400c7820063810125007f7a203fb0e01fd2940fe94207f49f03fa4d81fd2640fe04a07f02103f80f81fc06c0fe03207f7a203f30fc1f98720fcc3807e49f83f24dc1f92660fc92d07e49603f00fc1f806e0fc03307e01583f009c1f98720fac3807d49b83ea4cc1f525a0fa92c07d31b83e98cc1f4c560fa62707d31083e98801f406e0fa02b07d00f83e80d81f00640f802a07c01303e00dc1ec0660f602b07b01383dbd241e9e900f4f4407a61c03d18f81e8c7a0f463c07a7a203cb1081e58820f292c07931483c8ca81e46500f202a07901403cbd101e18840f0c3e07802103c00f81e00540f002607861c83bb0e01dc06e0ee03307701583b809c1dde920ecf480767a203b30e01d927c0ec93d07649e03b24b01d9e880eac380754a103aa5041d4c6c0ea62007518f03a8c701d403c0ea01c0757a203a31081d187c0e8c3807449603a3d101cd87c0e6c3807349f039a4d81cd26a0e693407332103998f81ccc400e631e07318e03980781cc0380e6f4407261c03925081c927c0e493607249903901081c807c0e403607201903930e41c58700e2937071499838a4b41c52580e203707101983880ac1c404e0e2f4406f4a083799041bde8a0dcf4406e4a183724fc1b8c860dc63f06e92803680701b58700d893506c31a83649401ade940d725506a92a03524b01a8c520d402a06a92b034b1581a52ac0d292c069314834c9401a1e880d12560677ab033b15819d2ac0ce92c0673148338ca819c6500ce02a06792b03301581980940cc03e066015033009819a4a00caf4a0657a2032b0e01964aa0c925406431b032188019003c0c92560634ab031995818cc6c0c66200639280313d101898700c52560617ab030a558184cac0c26360613100308c781846380c201e06192b03031581818940c0c4806061f03030e01824ac0bec5605f62502fb0f817d2ac0be94a05f49f02fa4d817d26a0be93405f32b02f993417cc940be63e05f31002f8c7817c6380be01e05f92b02f01581780940bc03e05e01b02f00c817a4a00baf4a05d7a202eb0e017527a0ba92c05d61f02da50816c0840b725005902082cc954161e920aef4405761f82bb0e015e4a00acf4a0567a402b18f015a4ac0aaf5605562b02a8cd81546680ab2500547a582a3d28151e8a0a8f4405462582a31281518720a8c3805431b82a18cc15066c0a833405401b02a494014de880a6f4a052194028c940141e880a0c4a05061f0283d2813d89009cc3e04e4a40273d2813463809af4a04c327026494012de88096c3804b7a502519381286380952500497a5824bd10125894092c3f04961f024b0e012529409293e049321824988012463c09201e0497a502424c01200940912500477a2023b12811d88408ec3e04761c023a4b011c05208f2500467a5023312c11987008c94a04649e02324c8118c9608c6330463100230d2c11866608c31b04618c8230c5411862808c93e04432102201081124a00840350424a4020192010066807e04a03e92801ebd100f405207b25503c7a481dbd100ed87007693f03b49601dc9400e9e94074f4803a49e01d24b00ea4ac072c560394ab01c8ca80e46500732500387a581c3d280e1e8a070f4403862581c310c0e187e070c3903861c01c252c0e129407093703849981c24b40e125807032a03819401c00a80e24a006ef4b0377a201bb1280dd87c06ec4a0364a701b49400d5e8806b2500347a201a30e00d189406631c03262501899380c46380632500307a58183d100c1894060c3e03061c01825280c127e06093e03049a01824b00c0c8606062003018f01800780c24a005ef4402f61c017a5280bd27c05e93202f9280173d280b989605cc3802e4a581724cc0b925a05c92c02e32501718f00b8c6405c34b02e1998170c9c0b864c05c31402e928016bd2c0b5e8805ac4a02d49601699280b4c6005a32602d1928168c900b462805ac3802b49a81598d40ae4a0054f4a02a02501500d80a806405402a02a0130153d100a407e05203702901981480ac0a404e052f440284a101424b00a0c520512500277a5013bd1009d87004e63e02731e81398f009e4a004cf4a0267a2013312809988404cc410264a501324b0098c5204c32a0261940134940095e8804ac4a025621012b0f809409404a04202501f01280a809404c04af4402461f81230e409187004803f02401b81200cc0900560480270247a2011b0e008cc84046636023310011c940089e94044f4402261c01124f808927a04493c0224960114940085e94042f4402161c010a52808528404294102132501098d8084c4004231e02118e010c940081e88040c4a02062101030f808187004092c02092800fbd1007d89403ec3e01f61c00fa52807d27c03e93601f49a80fa4d007cc9403e64201f31f00f988007c63c03e31c01f92800f3d1007987003c94a01e4a100f24f807926c03c93201e02500f010807807c03c03601e01900f3d1007587e03ac3901d61c00ea4fc07526e03a93301d49680ea4b007407e03a03701d01980e80ac07404e03ac3901c61c00e24dc07126603892d01c49600e18dc070c6603862b01c31380e1884070c4003803701c01580e007c071872034c3801a49b80d24d406926603463701a31a80d18cc06866e03433501a01b80d00d406a4a0032f4b0197a500c812806406e03203601901900c80ac06405403202601900f80c80780640260320120197a200c00fc06006e03003301801580c009c06003e03001301800480c3d1405de8802e9430174a100ba4b005cc5602e62901719580b8ca405c05602e02901792800b3d2c059e9402cf4401662580b30e005929602c63f01631f00b18f4058c7802d2500157a580abd28055e8a02af4401562500ab10c05588402ac410154a500aa4b0054c5602a62901519580a8ca805465202a32801501580a80a805405202a02801592800a3d2c051e8a028f4401462500a310805187c02804a01402100a00f805005402802601400f00a0048051e88026c3f01361c809b0e004c07e02603701301980980ac04c04e02601f013009809802404de8a024f4401262180930fc049872024c380123218091908048c6e0246360123100090c7c04863a02401f01200e8094940045e96022f4a0117a2008b12c04587002294b01149f808a4f804527a02293c011499808a4b404525802264b0119280083d2c041e94020f450107a2008312c041886020c3f01061c80830e00412940209430104a10082504040c9402063701031b008188004063e02031e01018e8080c7004003e02001e01000e80800700424a001ef4b00f7a2807bd1003d89601ec4a00f621007b0fc03d87c01ec3800f4a5807a4fc03d25801e64b00f31f807c940039e9601cf4500e7a2007312803988601cc3e00e61c007252803928601c93e00e49b80724d803926a01c93400e325007190c038c8401c63e00e3100070c7c03863c01c31d00e18e007007c03803c01c01d00e00e0074940035e9601af4500d7a2006b12c03588601ac3f00d61c806b0e003529401a94200d49f006a4d803526401a04a00d02100680f803406c01a03200d00f0068048035e88018c3f00c61c80630e003127e01893700c49980624b403125801803f00c01b80600cc03005601802700c00f806004c030012018c3900b61c005a4dc02d26601692d00b49600598dc02cc6601662b00b313805988402cc4001725000a7a58053d28029e88014c4b00a61c005252c02927e01493d00a49980524b402925801464b00a31f80518f4028c6601462b00a3138051884028c400152500097a5804bd14025e88012c4b009625004b10802587e012c3e00961c004a52c02527e01292c009325804990c024c7e012633009318804989c024c4a0126210093100048d080264a0010f4b0087a28043d10021896010c4300861f80430e402187001094b0084a5004250802127e01093e00849b00424cc02126401092c00832580418fc020c660106320083100040d0802066c010f4400761f803b0e401d87000e93f00749b803a4cc01d25a00e92c00731f80398dc01cc6600e62b007313803988401cc4000e03e00761c80330e001926e00c93300649680324b0018c6e00c633006315803189c018c4200c620006928002bd2c015e9400af44005625802b0e001529600a93f00549e802a4cc01525a00a92c00532580298fc014c7a00a633005315802989c014c4200a6200059280023d2c011e8a008f440046258023128011884008c3f00461f00230e001129600893f004496002192c010c8600863f00431980218c4010c4e00862500431080218800100840092500037a5801bd1400de88006c4b003621801b0fc00d872006c380034a5801a52800d28400693f00349f001a4d800d266006932003496001992c00cc7e006633003319001988000c0840060360037a200130fc009872004c3800249f80124dc00926600492d00249600118fc008c6e004633002315801189c008c4200462000201f0013d1000587e002c3900161c000a4fc00526e002933001496800a4b0004c7e00263700131980098ac004c4e0026210013100008cf800466e00232b00118f8008c5000407c002037001015800807c00401000203f000 i
def c0Tags := dagTraceTagged c0Mask 64 (dagTagBases c0Stock 0x9e3ffffff8e38e3f67f33f1ab7dc71cff9d114e56f3f71cff9e209e55f1cfdc0060cc0d807bf8e30000ce2268763fe3 0xf863feeedf0c30c30e040111233cc30c51c99b4444d37514a1b264ba10e18ed8c4e30c0d8073d8613300f22268722fa2 64) 10 c0Data
def c0States := dagTrace c0Mask c0Stock 10 c0Data
def c0MoveCert : List (DagMoveRecord 128) := []
def c0Moves := dagMoves c0MoveCert
theorem c0Autos : DagMovesOK c0Mask c0Goal 128 c0Moves := dagMovesOfCheck (by decide +kernel)
def c0Check := dagCheckNodeFast c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) 4099 c0States c0Moves c0Links c0Sample c0Tags
def c0RootAt (token : Nat) : Bool :=
  let s := rootState c0Stock 10 token
  !dagAllowedRoot c0Witnesses s.2.1 || dagLocal c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) s ||
  dagRef 4099 c0States c0Moves c0Links 0 token s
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
theorem c0Blk_288 : treeBlock 288 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_320 : treeBlock 320 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_352 : treeBlock 352 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_384 : treeBlock 384 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_416 : treeBlock 416 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_448 : treeBlock 448 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_480 : treeBlock 480 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_512 : treeBlock 512 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_544 : treeBlock 544 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_576 : treeBlock 576 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_608 : treeBlock 608 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_640 : treeBlock 640 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_672 : treeBlock 672 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_704 : treeBlock 704 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_736 : treeBlock 736 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_768 : treeBlock 768 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_800 : treeBlock 800 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_832 : treeBlock 832 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_864 : treeBlock 864 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_896 : treeBlock 896 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_928 : treeBlock 928 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_960 : treeBlock 960 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_992 : treeBlock 992 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1024 : treeBlock 1024 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1056 : treeBlock 1056 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1088 : treeBlock 1088 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1120 : treeBlock 1120 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1152 : treeBlock 1152 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1184 : treeBlock 1184 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1216 : treeBlock 1216 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1248 : treeBlock 1248 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1280 : treeBlock 1280 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1312 : treeBlock 1312 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1344 : treeBlock 1344 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1376 : treeBlock 1376 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1408 : treeBlock 1408 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1440 : treeBlock 1440 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1472 : treeBlock 1472 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1504 : treeBlock 1504 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1536 : treeBlock 1536 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1568 : treeBlock 1568 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1600 : treeBlock 1600 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1632 : treeBlock 1632 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1664 : treeBlock 1664 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1696 : treeBlock 1696 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1728 : treeBlock 1728 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1760 : treeBlock 1760 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1792 : treeBlock 1792 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1824 : treeBlock 1824 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1856 : treeBlock 1856 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1888 : treeBlock 1888 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1920 : treeBlock 1920 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1952 : treeBlock 1952 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_1984 : treeBlock 1984 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2016 : treeBlock 2016 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2048 : treeBlock 2048 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2080 : treeBlock 2080 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2112 : treeBlock 2112 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2144 : treeBlock 2144 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2176 : treeBlock 2176 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2208 : treeBlock 2208 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2240 : treeBlock 2240 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2272 : treeBlock 2272 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2304 : treeBlock 2304 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2336 : treeBlock 2336 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2368 : treeBlock 2368 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2400 : treeBlock 2400 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2432 : treeBlock 2432 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2464 : treeBlock 2464 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2496 : treeBlock 2496 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2528 : treeBlock 2528 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2560 : treeBlock 2560 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2592 : treeBlock 2592 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2624 : treeBlock 2624 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2656 : treeBlock 2656 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2688 : treeBlock 2688 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2720 : treeBlock 2720 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2752 : treeBlock 2752 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2784 : treeBlock 2784 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2816 : treeBlock 2816 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2848 : treeBlock 2848 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2880 : treeBlock 2880 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2912 : treeBlock 2912 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2944 : treeBlock 2944 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_2976 : treeBlock 2976 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3008 : treeBlock 3008 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3040 : treeBlock 3040 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3072 : treeBlock 3072 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3104 : treeBlock 3104 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3136 : treeBlock 3136 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3168 : treeBlock 3168 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3200 : treeBlock 3200 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3232 : treeBlock 3232 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3264 : treeBlock 3264 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3296 : treeBlock 3296 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3328 : treeBlock 3328 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3360 : treeBlock 3360 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3392 : treeBlock 3392 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3424 : treeBlock 3424 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3456 : treeBlock 3456 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3488 : treeBlock 3488 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3520 : treeBlock 3520 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3552 : treeBlock 3552 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3584 : treeBlock 3584 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3616 : treeBlock 3616 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3648 : treeBlock 3648 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3680 : treeBlock 3680 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3712 : treeBlock 3712 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3744 : treeBlock 3744 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3776 : treeBlock 3776 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3808 : treeBlock 3808 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3840 : treeBlock 3840 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3872 : treeBlock 3872 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3904 : treeBlock 3904 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3936 : treeBlock 3936 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_3968 : treeBlock 3968 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_4000 : treeBlock 4000 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_4032 : treeBlock 4032 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_4064 : treeBlock 4064 32 c0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Blk_4096 : treeBlock 4096 3 c0Check = true := by decide +kernel
theorem c0Mrg_0_0 : treeBlock 0 64 c0Check = true := @treeBlock_merge 0 32 32 c0Check c0Blk_0 c0Blk_32
theorem c0Mrg_0_64 : treeBlock 64 64 c0Check = true := @treeBlock_merge 64 32 32 c0Check c0Blk_64 c0Blk_96
theorem c0Mrg_0_128 : treeBlock 128 64 c0Check = true := @treeBlock_merge 128 32 32 c0Check c0Blk_128 c0Blk_160
theorem c0Mrg_0_192 : treeBlock 192 64 c0Check = true := @treeBlock_merge 192 32 32 c0Check c0Blk_192 c0Blk_224
theorem c0Mrg_0_256 : treeBlock 256 64 c0Check = true := @treeBlock_merge 256 32 32 c0Check c0Blk_256 c0Blk_288
theorem c0Mrg_0_320 : treeBlock 320 64 c0Check = true := @treeBlock_merge 320 32 32 c0Check c0Blk_320 c0Blk_352
theorem c0Mrg_0_384 : treeBlock 384 64 c0Check = true := @treeBlock_merge 384 32 32 c0Check c0Blk_384 c0Blk_416
theorem c0Mrg_0_448 : treeBlock 448 64 c0Check = true := @treeBlock_merge 448 32 32 c0Check c0Blk_448 c0Blk_480
theorem c0Mrg_0_512 : treeBlock 512 64 c0Check = true := @treeBlock_merge 512 32 32 c0Check c0Blk_512 c0Blk_544
theorem c0Mrg_0_576 : treeBlock 576 64 c0Check = true := @treeBlock_merge 576 32 32 c0Check c0Blk_576 c0Blk_608
theorem c0Mrg_0_640 : treeBlock 640 64 c0Check = true := @treeBlock_merge 640 32 32 c0Check c0Blk_640 c0Blk_672
theorem c0Mrg_0_704 : treeBlock 704 64 c0Check = true := @treeBlock_merge 704 32 32 c0Check c0Blk_704 c0Blk_736
theorem c0Mrg_0_768 : treeBlock 768 64 c0Check = true := @treeBlock_merge 768 32 32 c0Check c0Blk_768 c0Blk_800
theorem c0Mrg_0_832 : treeBlock 832 64 c0Check = true := @treeBlock_merge 832 32 32 c0Check c0Blk_832 c0Blk_864
theorem c0Mrg_0_896 : treeBlock 896 64 c0Check = true := @treeBlock_merge 896 32 32 c0Check c0Blk_896 c0Blk_928
theorem c0Mrg_0_960 : treeBlock 960 64 c0Check = true := @treeBlock_merge 960 32 32 c0Check c0Blk_960 c0Blk_992
theorem c0Mrg_0_1024 : treeBlock 1024 64 c0Check = true := @treeBlock_merge 1024 32 32 c0Check c0Blk_1024 c0Blk_1056
theorem c0Mrg_0_1088 : treeBlock 1088 64 c0Check = true := @treeBlock_merge 1088 32 32 c0Check c0Blk_1088 c0Blk_1120
theorem c0Mrg_0_1152 : treeBlock 1152 64 c0Check = true := @treeBlock_merge 1152 32 32 c0Check c0Blk_1152 c0Blk_1184
theorem c0Mrg_0_1216 : treeBlock 1216 64 c0Check = true := @treeBlock_merge 1216 32 32 c0Check c0Blk_1216 c0Blk_1248
theorem c0Mrg_0_1280 : treeBlock 1280 64 c0Check = true := @treeBlock_merge 1280 32 32 c0Check c0Blk_1280 c0Blk_1312
theorem c0Mrg_0_1344 : treeBlock 1344 64 c0Check = true := @treeBlock_merge 1344 32 32 c0Check c0Blk_1344 c0Blk_1376
theorem c0Mrg_0_1408 : treeBlock 1408 64 c0Check = true := @treeBlock_merge 1408 32 32 c0Check c0Blk_1408 c0Blk_1440
theorem c0Mrg_0_1472 : treeBlock 1472 64 c0Check = true := @treeBlock_merge 1472 32 32 c0Check c0Blk_1472 c0Blk_1504
theorem c0Mrg_0_1536 : treeBlock 1536 64 c0Check = true := @treeBlock_merge 1536 32 32 c0Check c0Blk_1536 c0Blk_1568
theorem c0Mrg_0_1600 : treeBlock 1600 64 c0Check = true := @treeBlock_merge 1600 32 32 c0Check c0Blk_1600 c0Blk_1632
theorem c0Mrg_0_1664 : treeBlock 1664 64 c0Check = true := @treeBlock_merge 1664 32 32 c0Check c0Blk_1664 c0Blk_1696
theorem c0Mrg_0_1728 : treeBlock 1728 64 c0Check = true := @treeBlock_merge 1728 32 32 c0Check c0Blk_1728 c0Blk_1760
theorem c0Mrg_0_1792 : treeBlock 1792 64 c0Check = true := @treeBlock_merge 1792 32 32 c0Check c0Blk_1792 c0Blk_1824
theorem c0Mrg_0_1856 : treeBlock 1856 64 c0Check = true := @treeBlock_merge 1856 32 32 c0Check c0Blk_1856 c0Blk_1888
theorem c0Mrg_0_1920 : treeBlock 1920 64 c0Check = true := @treeBlock_merge 1920 32 32 c0Check c0Blk_1920 c0Blk_1952
theorem c0Mrg_0_1984 : treeBlock 1984 64 c0Check = true := @treeBlock_merge 1984 32 32 c0Check c0Blk_1984 c0Blk_2016
theorem c0Mrg_0_2048 : treeBlock 2048 64 c0Check = true := @treeBlock_merge 2048 32 32 c0Check c0Blk_2048 c0Blk_2080
theorem c0Mrg_0_2112 : treeBlock 2112 64 c0Check = true := @treeBlock_merge 2112 32 32 c0Check c0Blk_2112 c0Blk_2144
theorem c0Mrg_0_2176 : treeBlock 2176 64 c0Check = true := @treeBlock_merge 2176 32 32 c0Check c0Blk_2176 c0Blk_2208
theorem c0Mrg_0_2240 : treeBlock 2240 64 c0Check = true := @treeBlock_merge 2240 32 32 c0Check c0Blk_2240 c0Blk_2272
theorem c0Mrg_0_2304 : treeBlock 2304 64 c0Check = true := @treeBlock_merge 2304 32 32 c0Check c0Blk_2304 c0Blk_2336
theorem c0Mrg_0_2368 : treeBlock 2368 64 c0Check = true := @treeBlock_merge 2368 32 32 c0Check c0Blk_2368 c0Blk_2400
theorem c0Mrg_0_2432 : treeBlock 2432 64 c0Check = true := @treeBlock_merge 2432 32 32 c0Check c0Blk_2432 c0Blk_2464
theorem c0Mrg_0_2496 : treeBlock 2496 64 c0Check = true := @treeBlock_merge 2496 32 32 c0Check c0Blk_2496 c0Blk_2528
theorem c0Mrg_0_2560 : treeBlock 2560 64 c0Check = true := @treeBlock_merge 2560 32 32 c0Check c0Blk_2560 c0Blk_2592
theorem c0Mrg_0_2624 : treeBlock 2624 64 c0Check = true := @treeBlock_merge 2624 32 32 c0Check c0Blk_2624 c0Blk_2656
theorem c0Mrg_0_2688 : treeBlock 2688 64 c0Check = true := @treeBlock_merge 2688 32 32 c0Check c0Blk_2688 c0Blk_2720
theorem c0Mrg_0_2752 : treeBlock 2752 64 c0Check = true := @treeBlock_merge 2752 32 32 c0Check c0Blk_2752 c0Blk_2784
theorem c0Mrg_0_2816 : treeBlock 2816 64 c0Check = true := @treeBlock_merge 2816 32 32 c0Check c0Blk_2816 c0Blk_2848
theorem c0Mrg_0_2880 : treeBlock 2880 64 c0Check = true := @treeBlock_merge 2880 32 32 c0Check c0Blk_2880 c0Blk_2912
theorem c0Mrg_0_2944 : treeBlock 2944 64 c0Check = true := @treeBlock_merge 2944 32 32 c0Check c0Blk_2944 c0Blk_2976
theorem c0Mrg_0_3008 : treeBlock 3008 64 c0Check = true := @treeBlock_merge 3008 32 32 c0Check c0Blk_3008 c0Blk_3040
theorem c0Mrg_0_3072 : treeBlock 3072 64 c0Check = true := @treeBlock_merge 3072 32 32 c0Check c0Blk_3072 c0Blk_3104
theorem c0Mrg_0_3136 : treeBlock 3136 64 c0Check = true := @treeBlock_merge 3136 32 32 c0Check c0Blk_3136 c0Blk_3168
theorem c0Mrg_0_3200 : treeBlock 3200 64 c0Check = true := @treeBlock_merge 3200 32 32 c0Check c0Blk_3200 c0Blk_3232
theorem c0Mrg_0_3264 : treeBlock 3264 64 c0Check = true := @treeBlock_merge 3264 32 32 c0Check c0Blk_3264 c0Blk_3296
theorem c0Mrg_0_3328 : treeBlock 3328 64 c0Check = true := @treeBlock_merge 3328 32 32 c0Check c0Blk_3328 c0Blk_3360
theorem c0Mrg_0_3392 : treeBlock 3392 64 c0Check = true := @treeBlock_merge 3392 32 32 c0Check c0Blk_3392 c0Blk_3424
theorem c0Mrg_0_3456 : treeBlock 3456 64 c0Check = true := @treeBlock_merge 3456 32 32 c0Check c0Blk_3456 c0Blk_3488
theorem c0Mrg_0_3520 : treeBlock 3520 64 c0Check = true := @treeBlock_merge 3520 32 32 c0Check c0Blk_3520 c0Blk_3552
theorem c0Mrg_0_3584 : treeBlock 3584 64 c0Check = true := @treeBlock_merge 3584 32 32 c0Check c0Blk_3584 c0Blk_3616
theorem c0Mrg_0_3648 : treeBlock 3648 64 c0Check = true := @treeBlock_merge 3648 32 32 c0Check c0Blk_3648 c0Blk_3680
theorem c0Mrg_0_3712 : treeBlock 3712 64 c0Check = true := @treeBlock_merge 3712 32 32 c0Check c0Blk_3712 c0Blk_3744
theorem c0Mrg_0_3776 : treeBlock 3776 64 c0Check = true := @treeBlock_merge 3776 32 32 c0Check c0Blk_3776 c0Blk_3808
theorem c0Mrg_0_3840 : treeBlock 3840 64 c0Check = true := @treeBlock_merge 3840 32 32 c0Check c0Blk_3840 c0Blk_3872
theorem c0Mrg_0_3904 : treeBlock 3904 64 c0Check = true := @treeBlock_merge 3904 32 32 c0Check c0Blk_3904 c0Blk_3936
theorem c0Mrg_0_3968 : treeBlock 3968 64 c0Check = true := @treeBlock_merge 3968 32 32 c0Check c0Blk_3968 c0Blk_4000
theorem c0Mrg_0_4032 : treeBlock 4032 64 c0Check = true := @treeBlock_merge 4032 32 32 c0Check c0Blk_4032 c0Blk_4064
theorem c0Mrg_1_0 : treeBlock 0 128 c0Check = true := @treeBlock_merge 0 64 64 c0Check c0Mrg_0_0 c0Mrg_0_64
theorem c0Mrg_1_128 : treeBlock 128 128 c0Check = true := @treeBlock_merge 128 64 64 c0Check c0Mrg_0_128 c0Mrg_0_192
theorem c0Mrg_1_256 : treeBlock 256 128 c0Check = true := @treeBlock_merge 256 64 64 c0Check c0Mrg_0_256 c0Mrg_0_320
theorem c0Mrg_1_384 : treeBlock 384 128 c0Check = true := @treeBlock_merge 384 64 64 c0Check c0Mrg_0_384 c0Mrg_0_448
theorem c0Mrg_1_512 : treeBlock 512 128 c0Check = true := @treeBlock_merge 512 64 64 c0Check c0Mrg_0_512 c0Mrg_0_576
theorem c0Mrg_1_640 : treeBlock 640 128 c0Check = true := @treeBlock_merge 640 64 64 c0Check c0Mrg_0_640 c0Mrg_0_704
theorem c0Mrg_1_768 : treeBlock 768 128 c0Check = true := @treeBlock_merge 768 64 64 c0Check c0Mrg_0_768 c0Mrg_0_832
theorem c0Mrg_1_896 : treeBlock 896 128 c0Check = true := @treeBlock_merge 896 64 64 c0Check c0Mrg_0_896 c0Mrg_0_960
theorem c0Mrg_1_1024 : treeBlock 1024 128 c0Check = true := @treeBlock_merge 1024 64 64 c0Check c0Mrg_0_1024 c0Mrg_0_1088
theorem c0Mrg_1_1152 : treeBlock 1152 128 c0Check = true := @treeBlock_merge 1152 64 64 c0Check c0Mrg_0_1152 c0Mrg_0_1216
theorem c0Mrg_1_1280 : treeBlock 1280 128 c0Check = true := @treeBlock_merge 1280 64 64 c0Check c0Mrg_0_1280 c0Mrg_0_1344
theorem c0Mrg_1_1408 : treeBlock 1408 128 c0Check = true := @treeBlock_merge 1408 64 64 c0Check c0Mrg_0_1408 c0Mrg_0_1472
theorem c0Mrg_1_1536 : treeBlock 1536 128 c0Check = true := @treeBlock_merge 1536 64 64 c0Check c0Mrg_0_1536 c0Mrg_0_1600
theorem c0Mrg_1_1664 : treeBlock 1664 128 c0Check = true := @treeBlock_merge 1664 64 64 c0Check c0Mrg_0_1664 c0Mrg_0_1728
theorem c0Mrg_1_1792 : treeBlock 1792 128 c0Check = true := @treeBlock_merge 1792 64 64 c0Check c0Mrg_0_1792 c0Mrg_0_1856
theorem c0Mrg_1_1920 : treeBlock 1920 128 c0Check = true := @treeBlock_merge 1920 64 64 c0Check c0Mrg_0_1920 c0Mrg_0_1984
theorem c0Mrg_1_2048 : treeBlock 2048 128 c0Check = true := @treeBlock_merge 2048 64 64 c0Check c0Mrg_0_2048 c0Mrg_0_2112
theorem c0Mrg_1_2176 : treeBlock 2176 128 c0Check = true := @treeBlock_merge 2176 64 64 c0Check c0Mrg_0_2176 c0Mrg_0_2240
theorem c0Mrg_1_2304 : treeBlock 2304 128 c0Check = true := @treeBlock_merge 2304 64 64 c0Check c0Mrg_0_2304 c0Mrg_0_2368
theorem c0Mrg_1_2432 : treeBlock 2432 128 c0Check = true := @treeBlock_merge 2432 64 64 c0Check c0Mrg_0_2432 c0Mrg_0_2496
theorem c0Mrg_1_2560 : treeBlock 2560 128 c0Check = true := @treeBlock_merge 2560 64 64 c0Check c0Mrg_0_2560 c0Mrg_0_2624
theorem c0Mrg_1_2688 : treeBlock 2688 128 c0Check = true := @treeBlock_merge 2688 64 64 c0Check c0Mrg_0_2688 c0Mrg_0_2752
theorem c0Mrg_1_2816 : treeBlock 2816 128 c0Check = true := @treeBlock_merge 2816 64 64 c0Check c0Mrg_0_2816 c0Mrg_0_2880
theorem c0Mrg_1_2944 : treeBlock 2944 128 c0Check = true := @treeBlock_merge 2944 64 64 c0Check c0Mrg_0_2944 c0Mrg_0_3008
theorem c0Mrg_1_3072 : treeBlock 3072 128 c0Check = true := @treeBlock_merge 3072 64 64 c0Check c0Mrg_0_3072 c0Mrg_0_3136
theorem c0Mrg_1_3200 : treeBlock 3200 128 c0Check = true := @treeBlock_merge 3200 64 64 c0Check c0Mrg_0_3200 c0Mrg_0_3264
theorem c0Mrg_1_3328 : treeBlock 3328 128 c0Check = true := @treeBlock_merge 3328 64 64 c0Check c0Mrg_0_3328 c0Mrg_0_3392
theorem c0Mrg_1_3456 : treeBlock 3456 128 c0Check = true := @treeBlock_merge 3456 64 64 c0Check c0Mrg_0_3456 c0Mrg_0_3520
theorem c0Mrg_1_3584 : treeBlock 3584 128 c0Check = true := @treeBlock_merge 3584 64 64 c0Check c0Mrg_0_3584 c0Mrg_0_3648
theorem c0Mrg_1_3712 : treeBlock 3712 128 c0Check = true := @treeBlock_merge 3712 64 64 c0Check c0Mrg_0_3712 c0Mrg_0_3776
theorem c0Mrg_1_3840 : treeBlock 3840 128 c0Check = true := @treeBlock_merge 3840 64 64 c0Check c0Mrg_0_3840 c0Mrg_0_3904
theorem c0Mrg_1_3968 : treeBlock 3968 128 c0Check = true := @treeBlock_merge 3968 64 64 c0Check c0Mrg_0_3968 c0Mrg_0_4032
theorem c0Mrg_2_0 : treeBlock 0 256 c0Check = true := @treeBlock_merge 0 128 128 c0Check c0Mrg_1_0 c0Mrg_1_128
theorem c0Mrg_2_256 : treeBlock 256 256 c0Check = true := @treeBlock_merge 256 128 128 c0Check c0Mrg_1_256 c0Mrg_1_384
theorem c0Mrg_2_512 : treeBlock 512 256 c0Check = true := @treeBlock_merge 512 128 128 c0Check c0Mrg_1_512 c0Mrg_1_640
theorem c0Mrg_2_768 : treeBlock 768 256 c0Check = true := @treeBlock_merge 768 128 128 c0Check c0Mrg_1_768 c0Mrg_1_896
theorem c0Mrg_2_1024 : treeBlock 1024 256 c0Check = true := @treeBlock_merge 1024 128 128 c0Check c0Mrg_1_1024 c0Mrg_1_1152
theorem c0Mrg_2_1280 : treeBlock 1280 256 c0Check = true := @treeBlock_merge 1280 128 128 c0Check c0Mrg_1_1280 c0Mrg_1_1408
theorem c0Mrg_2_1536 : treeBlock 1536 256 c0Check = true := @treeBlock_merge 1536 128 128 c0Check c0Mrg_1_1536 c0Mrg_1_1664
theorem c0Mrg_2_1792 : treeBlock 1792 256 c0Check = true := @treeBlock_merge 1792 128 128 c0Check c0Mrg_1_1792 c0Mrg_1_1920
theorem c0Mrg_2_2048 : treeBlock 2048 256 c0Check = true := @treeBlock_merge 2048 128 128 c0Check c0Mrg_1_2048 c0Mrg_1_2176
theorem c0Mrg_2_2304 : treeBlock 2304 256 c0Check = true := @treeBlock_merge 2304 128 128 c0Check c0Mrg_1_2304 c0Mrg_1_2432
theorem c0Mrg_2_2560 : treeBlock 2560 256 c0Check = true := @treeBlock_merge 2560 128 128 c0Check c0Mrg_1_2560 c0Mrg_1_2688
theorem c0Mrg_2_2816 : treeBlock 2816 256 c0Check = true := @treeBlock_merge 2816 128 128 c0Check c0Mrg_1_2816 c0Mrg_1_2944
theorem c0Mrg_2_3072 : treeBlock 3072 256 c0Check = true := @treeBlock_merge 3072 128 128 c0Check c0Mrg_1_3072 c0Mrg_1_3200
theorem c0Mrg_2_3328 : treeBlock 3328 256 c0Check = true := @treeBlock_merge 3328 128 128 c0Check c0Mrg_1_3328 c0Mrg_1_3456
theorem c0Mrg_2_3584 : treeBlock 3584 256 c0Check = true := @treeBlock_merge 3584 128 128 c0Check c0Mrg_1_3584 c0Mrg_1_3712
theorem c0Mrg_2_3840 : treeBlock 3840 256 c0Check = true := @treeBlock_merge 3840 128 128 c0Check c0Mrg_1_3840 c0Mrg_1_3968
theorem c0Mrg_3_0 : treeBlock 0 512 c0Check = true := @treeBlock_merge 0 256 256 c0Check c0Mrg_2_0 c0Mrg_2_256
theorem c0Mrg_3_512 : treeBlock 512 512 c0Check = true := @treeBlock_merge 512 256 256 c0Check c0Mrg_2_512 c0Mrg_2_768
theorem c0Mrg_3_1024 : treeBlock 1024 512 c0Check = true := @treeBlock_merge 1024 256 256 c0Check c0Mrg_2_1024 c0Mrg_2_1280
theorem c0Mrg_3_1536 : treeBlock 1536 512 c0Check = true := @treeBlock_merge 1536 256 256 c0Check c0Mrg_2_1536 c0Mrg_2_1792
theorem c0Mrg_3_2048 : treeBlock 2048 512 c0Check = true := @treeBlock_merge 2048 256 256 c0Check c0Mrg_2_2048 c0Mrg_2_2304
theorem c0Mrg_3_2560 : treeBlock 2560 512 c0Check = true := @treeBlock_merge 2560 256 256 c0Check c0Mrg_2_2560 c0Mrg_2_2816
theorem c0Mrg_3_3072 : treeBlock 3072 512 c0Check = true := @treeBlock_merge 3072 256 256 c0Check c0Mrg_2_3072 c0Mrg_2_3328
theorem c0Mrg_3_3584 : treeBlock 3584 512 c0Check = true := @treeBlock_merge 3584 256 256 c0Check c0Mrg_2_3584 c0Mrg_2_3840
theorem c0Mrg_4_0 : treeBlock 0 1024 c0Check = true := @treeBlock_merge 0 512 512 c0Check c0Mrg_3_0 c0Mrg_3_512
theorem c0Mrg_4_1024 : treeBlock 1024 1024 c0Check = true := @treeBlock_merge 1024 512 512 c0Check c0Mrg_3_1024 c0Mrg_3_1536
theorem c0Mrg_4_2048 : treeBlock 2048 1024 c0Check = true := @treeBlock_merge 2048 512 512 c0Check c0Mrg_3_2048 c0Mrg_3_2560
theorem c0Mrg_4_3072 : treeBlock 3072 1024 c0Check = true := @treeBlock_merge 3072 512 512 c0Check c0Mrg_3_3072 c0Mrg_3_3584
theorem c0Mrg_5_0 : treeBlock 0 2048 c0Check = true := @treeBlock_merge 0 1024 1024 c0Check c0Mrg_4_0 c0Mrg_4_1024
theorem c0Mrg_5_2048 : treeBlock 2048 2048 c0Check = true := @treeBlock_merge 2048 1024 1024 c0Check c0Mrg_4_2048 c0Mrg_4_3072
theorem c0Mrg_6_0 : treeBlock 0 4096 c0Check = true := @treeBlock_merge 0 2048 2048 c0Check c0Mrg_5_0 c0Mrg_5_2048
theorem c0Mrg_7_0 : treeBlock 0 4099 c0Check = true := @treeBlock_merge 0 4096 3 c0Check c0Mrg_6_0 c0Blk_4096
theorem c0Roots : dagCheckRoots c0Mask c0Goal c0Chart (dagKnownCloses c0Goal c0Cuts) c0Witnesses (dagRef 4099 c0States c0Moves c0Links 0) c0Stock 10 = true := c0RootAll
theorem c0Known : Known c0Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d9Lower) d8Lower) d7Lower) d6Lower) d5Lower) d4Lower) d3Lower) d2Lower) d1Lower) d0Lower) e0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower c0Mask c0Stock c0Goal 11 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ c0Autos _ _ _ c0Known _ c0Roots c0Mrg_7_0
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def c0Fact : Bound := (c0Mask, c0Stock, 11, c0Goal)

def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xfffffffcffc0c0c0ffaa000000000000
def f7Stock : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Witnesses := unpackWitnesses f7Stock [25136, 298052, 560194, 815152, 1073697, 1335825, 1608710]
def f7Cuts : List Bound := [c0Fact]
def f7Chart : Option RowChart := some ⟨[49, 51, 53, 55, 56, 58, 60, 62, 70, 71, 78, 79, 96, 97, 52, 54, 74, 75, 76, 77, 82, 83, 84, 85], rfl⟩
def f7Sample : DagSample := (0x793c2e37138dc6c3e2593c9a4f1b0dc1c4e0a8d44a351a0f0944e2613868350391c2633118cc643a2191c8a47190cc0c46088c44231180e08446221186031, 28)
def f7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 1 3
def f7Data : Forest := fun i => decodeNode 1 2 0x0 i
def f7Tags := dagTraceTagged f7Mask 28 (dagTagBases f7Stock 0x8d1a34672e5cb972e5cb99d38408fffe346ff1bfc6eec7bb1 0xc183063264c9952a54a98d18000f7ee142fb13ec4ecc3b30 28) 11 f7Data
def f7States := dagTrace f7Mask f7Stock 11 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNodeFast f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 0 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 11 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 0 f7States f7Moves f7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel
theorem f7Blk_0 : treeBlock 0 0 f7Check = true := rfl
theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 0 f7States f7Moves f7Links 0) f7Stock 11 = true := f7RootAll
theorem f7Known : Known f7Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c0Lower
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 12 := by
  apply lowerDagFast (width := 128) _ _ _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Blk_0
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
    rcases h with rfl <;> decide +kernel
def raw7 : List (BitVec 128) := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000
]

def goal7 : BitVec 128 := 0xfffffffcffc0c0c0ffaa000000000000

def target7 : (Fin 7 → Bool) → Bool :=
  fun x : Fin 7 → Bool => (340282366683177514922688368733782540288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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
  ⟨.or, [0, 6]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.or, [8, 5]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [10, 3]⟩,
  ⟨.and, [3, 4]⟩,
  ⟨.and, [11, 6]⟩,
  ⟨.and, [4, 5]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.and, [9, 7]⟩,
  ⟨.or, [12, 16]⟩,
  ⟨.and, [15, 17]⟩
], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target7 12 := by
  have hfan : FanInTwo witness := by
    intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact ⟨witness, hfan, Nat.le_refl 12, hcsWitnessEval raw7 goal7 witness target7 hfan hRaw7 hGoal7 (by decide +kernel)⟩

end PEqualNP.Outside.V_meta_114155__k12_aux

open PEqualNP.Outside.V_meta_114155__k12_aux in
theorem PEqualNP.Outside.V_meta_114155__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177514922688368733782540288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683177514922688368733782540288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨upper, lower⟩
