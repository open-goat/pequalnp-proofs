import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77243__k11

def certificateNat (limbs : List Nat) : Nat := limbs.foldr (fun a b : Nat => a + 2^64 * b) 0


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

def full : ℕ := ([0xffffffffffffffff, 0xffffffffffffffff, 0xffff].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

def rowM : ℕ := ([0x1001001001001001, 0x100100100100100, 0x10].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

def selectCuts {α : Type} : Nat → List α → List α
  | _, [] => []
  | m, b :: bs => if m == 0 then [] else
    if m.testBit 0 then b :: selectCuts (m / 2) bs else selectCuts (m / 2) bs

theorem selectCuts_subset {α : Type} (bs : List α) (m : Nat) (b : α) (h : b ∈ selectCuts m bs) : b ∈ bs := by
  induction bs generalizing m with
  | nil => simp [selectCuts] at h
  | cons x xs ih =>
    by_cases zero : m == 0
    · simp [selectCuts, zero] at h
    · by_cases flag : m.testBit 0
      · simp only [selectCuts, zero, Bool.false_eq_true, if_false, flag, if_true, List.mem_cons] at h
        rcases h with rfl | tail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (m / 2) tail)
      · apply List.mem_cons_of_mem
        apply ih (m / 2)
        simpa [selectCuts, zero, flag] using h

def readStateWords (words : Nat → Nat) (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, row =>
    let code := row &&& ((1 <<< width) - 1)
    if code == 0 then [] else words (code - 1) :: readStateWords words width n (row >>> width)

def readStateRow (words rows : Nat → Nat) (width lanes : Nat)
    (history : Nat → List (Nat × Nat × Nat)) (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let row := rows i
  some (row &&& 15, readStateWords words width lanes (row >>> 4), history i)

theorem dagAllNodes {mask goal : Nat} {width count : Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {nodes : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      nodes moves links sample tags i) = true):
    ∀ cap i saved, i < count → nodes i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := nodes
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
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
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {nodes : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {chosen : Nat → List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count nodes moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (chosen i))
      count nodes moves links sample tags i) = true)
    (subset : ∀ i b, b ∈ chosen i → b ∈ bounds) :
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
    dagRef count nodes moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have selectedOpen (i : Nat) (s : (Nat × List Nat × List (Nat × Nat × Nat))) (v : WordViable mask goal s) :
      dagKnownCloses goal (chosen i) s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound (fun b hb => known b (subset i b hb)) (fun b hb => submasks b (subset i b hb)) v
  have finish := dagAllNodes maskBounds goalMask chartOK selectedOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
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

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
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

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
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

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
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

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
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

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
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


theorem treeBlock_of_each {start count : Nat} {check : Nat → Bool}
    (h : ∀ i, start ≤ i → i < start + count → check i = true) :
    treeBlock start count check = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true
    rw [h start (Nat.le_refl _) (by omega)]
    simp only [Bool.true_and]
    apply ih
    intro i lo hi
    exact h i (by omega) (by omega)

def noMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def noMoves := dagMoves noMoveCert
def triangleRows : Nat := ([0x5444443333222110, 0x7777666666655555, 0x9998888888887777, 0xaaaaaaaaa9999999, 0xccbbbbbbbbbbbbaa, 0xdddddccccccccccc, 0xeeeeeeeddddddddd, 0xffffffffeeeeeeee, 0xffffffff].foldr (fun a b : Nat => a + 2^64 * b) 0)
inductive Packed where
  | leaf : Nat → Packed
  | branch : Packed → Packed → Packed

def packedWord : Packed → Nat → Nat
  | .leaf value, _ => value
  | .branch left right, index =>
    if index % 2 == 0 then packedWord left (index / 2) else packedWord right (index / 2)

def packedAt (data : Packed) (width index : Nat) : Nat :=
  unpack (packedWord data (index / 16)) width (index % 16)

def expandToken (token : Nat) : Nat :=
  let pair := token / 12
  let b := unpack triangleRows 4 pair
  let a := pair - b * (b+1) / 2
  ((a*64+b)*3 + token / 4 % 3)*4 + token % 4

def extraDelta (data : Nat → Nat) (keyWidth count steps key : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := data mid
        let found := entry &&& ((1 <<< keyWidth)-1)
        if key == found then entry >>> keyWidth
        else if key < found then next lo mid else next (mid+1) hi
      else 0) steps) 0 count

def compactNode (data extra : Nat → Nat) (keyWidth extraCount steps index : Nat) : Nat × Nat :=
  let entry := data index
  let delta := entry &&& 255
  let delta := if delta == 255 then extraDelta extra keyWidth extraCount steps index else delta
  (index+1-delta, expandToken (entry >>> 8))


def directLinks (offsets entries : Nat → Nat) (width parent token : Nat) : Option (Nat × Nat) :=
  let a := token / 768
  let b := token / 12 % 64
  let key := if parent == 0 then token else ((b * (b + 1) / 2 + a) * 3 + token / 4 % 3) * 4 + token % 4
  let first := offsets parent
  let count := offsets (parent+1) - first
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := entries mid
        let k := entry &&& ((1 <<< width)-1)
        if k == key then some (entry >>> width, 0)
        else if key < k then next lo mid else next (mid+1) hi
      else none) (count.log2+1)) first (first+count)

def d14757395258967641292Mask : Nat := 0xcccccccccccccccc
def d14757395258967641292Goal : Nat := 0xc8c8c888c8c08080
def d14757395258967641292Stock : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def d14757395258967641292Witnesses : List (Nat × Nat × Nat) := [(0x8888888888888888, 7, 6), (0xc0c0c0c0c0c0c0c0, 7, 3), (0xcc00cc00cc00cc00, 46, 38), (0xcccc0000cccc0000, 22, 6), (0xcccccccc00000000, 35, 3)]
def d14757395258967641292Fact : (Nat × List Nat × Nat × Nat) := (d14757395258967641292Mask, d14757395258967641292Stock, 8, d14757395258967641292Goal)
def d14757395258967641292Cuts : List (Nat × List Nat × Nat × Nat) := []
def d14757395258967641292Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 22, 35, 46, 15, 23, 27, 30, 31, 39, 43, 47, 11, 14, 19, 38, 58, 2, 3, 6, 10, 18, 26, 34], rfl⟩
def d14757395258967641292Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.leaf (certificateNat [0x2002080108012b01, 0x907b00574044403, 0xb8037c024c010f08, 0xcc0390026001130c])) (.leaf (certificateNat [0x57239c0137213320, 0x5b27c40358021001, 0x442b8b2a87299001, 0x632f452eb0027401]))) (.branch (.leaf (certificateNat [0x4b13d8012b112710, 0x4c0228017b154f14, 0x201bcc017f197c03, 0x211fb00374024401])) (.leaf (certificateNat [0x940193326731d001, 0x7537b00174359734, 0xcc01a33a64019f38, 0xb13db03c])))) 16) (packedAt (.leaf 0x0) 1) 6 0 1
def d14757395258967641292States := dagTrace d14757395258967641292Mask d14757395258967641292Stock 7 d14757395258967641292Data
def d14757395258967641292Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0x244891224487c080, 0x54a93a74e9d2])) (.leaf (certificateNat [0xb870e1c356ad1a34, 0x7cf9f3972e5c]))) (.branch (.leaf (certificateNat [0x2e5cad5ab56a952a, 0x68d1a2f5eb97])) (.leaf (certificateNat [0xc58b020407efdfbe, 0x99323c78d1a2])))) 7)
def d14757395258967641292Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x13203c709042001f, 0xd12b409df216c80c, 0xd2ee45ad1213780c, 0x8d5d44f4])) (.leaf (certificateNat [0xb0b1d1d441480208, 0x6200823bcce5936, 0xdac2d74791]))) (.leaf (certificateNat [0x4c1ac05741110320, 0xe903580bb829f09, 0x1f174c58a12d83f3, 0x821acc6]))) (.branch (.leaf (certificateNat [0x75d5d3167bd8e75b, 0xea8ba61d97f55ef7, 0x2c3aa3e27f497ca4, 0x823db1f])) (.leaf (certificateNat [0x9c7ac1d747110320, 0x28909b1255890422, 0x6c2c747110420082, 0xce530d0b])))) 14)
def d14757395258967641292Links := directLinks d14757395258967641292Offsets d14757395258967641292Edges 8
def d14757395258967641292Sample : Nat × Nat := ((certificateNat [0x3c160f0301c0607, 0xc2617090580c1607, 0xc1e0d06c261b0586, 0x71108c06230d0781, 0x70b8542b058ac4c2, 0xcc2633150b84c2e0, 0x743b190d84c36190, 0x70581c04071d0f8, 0x183c4c070981c1c, 0x5804160503c0c0f, 0x84c160d058261607, 0x4170305c06171905, 0xb0906c141b0186c2, 0x9078141e03078741, 0x7c1c1f0587c741e0, 0x16230108c341f098, 0x231508c4c230988c, 0x1109c0c270189c64, 0xac442b050ac062b, 0x8442e050b80c2e1d, 0xc2f070bc162f1d0b, 0x3090cc0633150bc4, 0x90d80c361d0cc443, 0xdc26371d0d844360, 0x263b058ec6437130, 0x3e190ec543b0d0ec, 0x150f84c3e0d0f81c]), 96)
def d14757395258967641292Tags := dagTraceTags d14757395258967641292Mask 96 (dagTagBases d14757395258967641292Stock (certificateNat [0xfff87f03fd31f3cf, 0xfece4c7f0ff0ff0f, 0xf07f0ff0e07f87ff, 0x7ff803830f8f8c, 0x3f00ff0ff800fff, 0xfffff000007ffffc, 0xff80000003fff000, 0xffffffff]) (certificateNat [0x23280910a81091c5, 0x5046441a01901101, 0x5021061044108249, 0x95d502a1b0b8e8c, 0x23b00b60b6888baa, 0x2b5aa088126664b0, 0x9c0440c043ed6000, 0xcc6ccccc]) 96) 7 d14757395258967641292Data
def d14757395258967641292CutsFor (i : Nat) := d14757395258967641292Cuts
theorem d14757395258967641292CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d14757395258967641292CutsFor i) : x ∈ d14757395258967641292Cuts := by
  exact hx
def d14757395258967641292Check (i : Nat) := dagCheckNode d14757395258967641292Mask d14757395258967641292Goal d14757395258967641292Chart (dagKnownCloses d14757395258967641292Goal (d14757395258967641292CutsFor i)) 62 d14757395258967641292States noMoves d14757395258967641292Links d14757395258967641292Sample d14757395258967641292Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Autos : DagMovesOK d14757395258967641292Mask d14757395258967641292Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Roots : dagCheckRoots d14757395258967641292Mask d14757395258967641292Goal d14757395258967641292Chart (dagKnownCloses d14757395258967641292Goal d14757395258967641292Cuts) d14757395258967641292Witnesses (dagRef 62 d14757395258967641292States noMoves d14757395258967641292Links 0) d14757395258967641292Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block0 : treeBlock 0 13 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block13 : treeBlock 13 13 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block26 : treeBlock 26 13 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block39 : treeBlock 39 13 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block52 : treeBlock 52 10 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d14757395258967641292Blocks : treeBlock 0 62 d14757395258967641292Check = true := (@treeBlock_merge 0 26 36 d14757395258967641292Check (@treeBlock_merge 0 13 13 d14757395258967641292Check d14757395258967641292Block0 d14757395258967641292Block13) (@treeBlock_merge 26 13 23 d14757395258967641292Check d14757395258967641292Block26 (@treeBlock_merge 39 13 10 d14757395258967641292Check d14757395258967641292Block39 d14757395258967641292Block52)))
def d14757395258967641292Known : Known d14757395258967641292Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Bound : Lower d14757395258967641292Mask d14757395258967641292Stock d14757395258967641292Goal 8 := by
  apply lowerDag _ _ _ _ d14757395258967641292Autos _ _ _ d14757395258967641292Known _ d14757395258967641292Roots d14757395258967641292Blocks d14757395258967641292CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d14757395258967641292Stock; decide +kernel
  · decide +kernel
  · simp only [d14757395258967641292Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d18446744069414584320Mask : Nat := 0xffffffff00000000
def d18446744069414584320Goal : Nat := 0xeac8e88800000000
def d18446744069414584320Stock : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]
def d18446744069414584320Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaa00000000, 35, 34), (0xcccccccc00000000, 35, 33), (0xf0f0f0f000000000, 46, 42), (0xff00ff0000000000, 46, 38), (0xffff000000000000, 54, 38)]
def d18446744069414584320Fact : (Nat × List Nat × Nat × Nat) := (d18446744069414584320Mask, d18446744069414584320Stock, 8, d18446744069414584320Goal)
def d18446744069414584320Cuts : List (Nat × List Nat × Nat × Nat) := []
def d18446744069414584320Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[35, 46, 39, 43, 45, 47, 51, 54, 55, 57, 59, 61, 38, 41, 53, 58, 60, 32, 33, 34, 36, 37, 40, 42], rfl⟩
def d18446744069414584320Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.leaf (certificateNat [0x2002080108012b01, 0x907b00574044403, 0xb8037c024c010f08, 0xcc0390026001130c])) (.leaf (certificateNat [0xc401572237213320, 0xe403900278015b24, 0x442b8b2a88018728, 0x632f452eb0027401]))) (.branch (.leaf (certificateNat [0x54012b12b8012710, 0x4f174b16d8039c02, 0x201b7f1a4c017b18, 0x211fb00374024401])) (.leaf (certificateNat [0x9333e4016731d001, 0xb0017436d8019734, 0xcc01a33a9f397538, 0xb13db03c])))) 16) (packedAt (.leaf 0x0) 1) 6 0 1
def d18446744069414584320States := dagTrace d18446744069414584320Mask d18446744069414584320Stock 7 d18446744069414584320Data
def d18446744069414584320Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0x244891224487c080, 0x54a93a74e9d2])) (.leaf (certificateNat [0x3870e1ab568d1a34, 0x7cf9f3972e5c]))) (.branch (.leaf (certificateNat [0x2e5cb972e56ad52a, 0x68d1a2f5ebd7])) (.leaf (certificateNat [0x46830604080fdfbe, 0x99323c78d1a3])))) 7)
def d18446744069414584320Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x13203c709042001f, 0xd22b409df216c80c, 0x92ee45ad1213780c, 0x895d74f5])) (.leaf (certificateNat [0x74751052008235d8, 0x6200823bccdec2c, 0xdec2d74791]))) (.leaf (certificateNat [0x4c1ac05741110320, 0xe903580bb829f09, 0x76149c4d511b83f3, 0x82194c5]))) (.branch (.leaf (certificateNat [0x75d9d3167bd8e45b, 0xea8ba21da7f61ef8, 0x2c3aa3e67f497ce4, 0x823db1f])) (.leaf (certificateNat [0xc47ac1d747110320, 0x29889f9269095e23, 0x6c2c747110420082, 0xcb930d0b])))) 14)
def d18446744069414584320Links := directLinks d18446744069414584320Offsets d18446744069414584320Edges 8
def d18446744069414584320Sample : Nat × Nat := ((certificateNat [0x9c4a271108c4223, 0x44a2d150ac522b13, 0x42e130b8582d148b, 0x6190cc6233160b85, 0xa8dc6836190d84c3, 0xec7039188e452391, 0x743e1e0f46a3d1d0, 0x231288c40231e0f8, 0x1888c54231488c4c, 0x9c44271089c6423, 0xc442b108ac6a2712, 0x82d108b4742b140a, 0xe1e0b46a2d140b44, 0xd0b8502e120b8442, 0xbc4c2f128bc782e1, 0x4233160bc542f148, 0x331a8cc6033110cc, 0x180d84836110d874, 0x8dc78361d0d86a36, 0xc6437188dc4c3712, 0x39140e442391a0d, 0xb1e0e474391a8e46, 0x90ec623b150ec523, 0xf4523d128f4703b1, 0x703d1a0f4623d160, 0x3e160f8543e130f8, 0x1a8fc703e1a0f864]), 96)
def d18446744069414584320Tags := dagTraceTags d18446744069414584320Mask 96 (dagTagBases d18446744069414584320Stock (certificateNat [0x1ff83ffffcfe31ff, 0xff23fe3f81fffff8, 0xfe07c0ffffffc1ff, 0xe0fffe1e03c3cfcc, 0x3fc0ff0fff800ff, 0xffffff0000ffffe0, 0xff00000003fff000, 0xffffffff]) (certificateNat [0x9281232a84e10d5, 0x5120e62a80594929, 0x1602905232524145, 0x489cb4181ac34b4c, 0x63b40db0aaa8289d, 0x4d34f20610e72980, 0x9c06311183fbb000, 0xf1c73ce7]) 96) 7 d18446744069414584320Data
def d18446744069414584320CutsFor (i : Nat) := d18446744069414584320Cuts
theorem d18446744069414584320CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d18446744069414584320CutsFor i) : x ∈ d18446744069414584320Cuts := by
  exact hx
def d18446744069414584320Check (i : Nat) := dagCheckNode d18446744069414584320Mask d18446744069414584320Goal d18446744069414584320Chart (dagKnownCloses d18446744069414584320Goal (d18446744069414584320CutsFor i)) 62 d18446744069414584320States noMoves d18446744069414584320Links d18446744069414584320Sample d18446744069414584320Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Autos : DagMovesOK d18446744069414584320Mask d18446744069414584320Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Roots : dagCheckRoots d18446744069414584320Mask d18446744069414584320Goal d18446744069414584320Chart (dagKnownCloses d18446744069414584320Goal d18446744069414584320Cuts) d18446744069414584320Witnesses (dagRef 62 d18446744069414584320States noMoves d18446744069414584320Links 0) d18446744069414584320Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Block0 : treeBlock 0 13 d18446744069414584320Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Block13 : treeBlock 13 13 d18446744069414584320Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Block26 : treeBlock 26 13 d18446744069414584320Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Block39 : treeBlock 39 13 d18446744069414584320Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Block52 : treeBlock 52 10 d18446744069414584320Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d18446744069414584320Blocks : treeBlock 0 62 d18446744069414584320Check = true := (@treeBlock_merge 0 26 36 d18446744069414584320Check (@treeBlock_merge 0 13 13 d18446744069414584320Check d18446744069414584320Block0 d18446744069414584320Block13) (@treeBlock_merge 26 13 23 d18446744069414584320Check d18446744069414584320Block26 (@treeBlock_merge 39 13 10 d18446744069414584320Check d18446744069414584320Block39 d18446744069414584320Block52)))
def d18446744069414584320Known : Known d18446744069414584320Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18446744069414584320Bound : Lower d18446744069414584320Mask d18446744069414584320Stock d18446744069414584320Goal 8 := by
  apply lowerDag _ _ _ _ d18446744069414584320Autos _ _ _ d18446744069414584320Known _ d18446744069414584320Roots d18446744069414584320Blocks d18446744069414584320CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d18446744069414584320Stock; decide +kernel
  · decide +kernel
  · simp only [d18446744069414584320Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d18374966859414961920Mask : Nat := 0xff00ff00ff00ff00
def d18374966859414961920Goal : Nat := 0xea00e800ea00a000
def d18374966859414961920Stock : List Nat := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def d18374966859414961920Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00aa00aa00, 13, 12), (0xcc00cc00cc00cc00, 46, 44), (0xf000f000f000f000, 13, 9), (0xff000000ff000000, 25, 9), (0xff00ff0000000000, 46, 14)]
def d18374966859414961920Fact : (Nat × List Nat × Nat × Nat) := (d18374966859414961920Mask, d18374966859414961920Stock, 7, d18374966859414961920Goal)
def d18374966859414961920Cuts : List (Nat × List Nat × Nat × Nat) := []
def d18374966859414961920Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 25, 46, 15, 27, 29, 30, 31, 43, 45, 47, 57, 11, 14, 41, 58, 60, 8, 9, 10, 12, 24, 26, 28], rfl⟩
def d18374966859414961920Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x8503200208012b01, 0xa107740644058801, 0xb0098401])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def d18374966859414961920States := dagTrace d18374966859414961920Mask d18374966859414961920Stock 6 d18374966859414961920Data
def d18374966859414961920Offsets : Nat → Nat := (packedAt (.leaf 0xaaa999988810) 4)
def d18374966859414961920Edges : Nat → Nat := (packedAt (.leaf (certificateNat [0x567454422010801f, 0x8844889b07a138])) 12)
def d18374966859414961920Links := directLinks d18374966859414961920Offsets d18374966859414961920Edges 8
def d18374966859414961920Sample : Nat × Nat := ((certificateNat [0x3c160f06034120d, 0xc161b0c064121907, 0x41e07078381d0d06, 0xb148ac162b0e0783, 0x70b8582d148b4542, 0xe45239160b8542e0, 0x743e1e0f4743b1c0, 0xd05834100d1e0f8, 0x16034520d0e0341c, 0x64180f0503c120f, 0x438190d064161904, 0x41b0486c70191486, 0xd04874741b0c06c1, 0x5078781d0c074181, 0x78741e0c078181e0, 0x341f0707c161f1e0, 0x2b050ac122b0e07c, 0x60b4122d1d0ac50, 0xb8142e1e0b4502d, 0xc782e1d0b8502e06, 0x42f148bc1c2f058b, 0x90c0e41239160bc5, 0x58ec78391d0e4503, 0xec543b148ec343b0, 0x583d148f4383d1c0, 0x3e0d0f81c3e1c0f4, 0x1c0f8583e150f838]), 96)
def d18374966859414961920Tags := dagTraceTags d18374966859414961920Mask 96 (dagTagBases d18374966859414961920Stock (certificateNat [0xffc1fffffcf1f1ff, 0x34e7ecc03ffff83, 0xfc3e0ffc3ffe1e07, 0xc3ffe007ff8f8f0f, 0x3f00ff0ffc00fff, 0xfffff00003fffff8, 0xfc00000003fff000, 0xffffffff]) (certificateNat [0x444022914810b055, 0x194656cc008a1280, 0x2c1685a429d21432, 0x82a54044b28b0b0a, 0x23e00da05541094a, 0x9a65a06223399960, 0x30311180c3fde000, 0xe3b9ce73]) 96) 6 d18374966859414961920Data
def d18374966859414961920CutsFor (i : Nat) := d18374966859414961920Cuts
theorem d18374966859414961920CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d18374966859414961920CutsFor i) : x ∈ d18374966859414961920Cuts := by
  exact hx
def d18374966859414961920Check (i : Nat) := dagCheckNode d18374966859414961920Mask d18374966859414961920Goal d18374966859414961920Chart (dagKnownCloses d18374966859414961920Goal (d18374966859414961920CutsFor i)) 10 d18374966859414961920States noMoves d18374966859414961920Links d18374966859414961920Sample d18374966859414961920Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18374966859414961920Autos : DagMovesOK d18374966859414961920Mask d18374966859414961920Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18374966859414961920Roots : dagCheckRoots d18374966859414961920Mask d18374966859414961920Goal d18374966859414961920Chart (dagKnownCloses d18374966859414961920Goal d18374966859414961920Cuts) d18374966859414961920Witnesses (dagRef 10 d18374966859414961920States noMoves d18374966859414961920Links 0) d18374966859414961920Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18374966859414961920Block0 : treeBlock 0 10 d18374966859414961920Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d18374966859414961920Blocks : treeBlock 0 10 d18374966859414961920Check = true := d18374966859414961920Block0
def d18374966859414961920Known : Known d18374966859414961920Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18374966859414961920Bound : Lower d18374966859414961920Mask d18374966859414961920Stock d18374966859414961920Goal 7 := by
  apply lowerDag _ _ _ _ d18374966859414961920Autos _ _ _ d18374966859414961920Known _ d18374966859414961920Roots d18374966859414961920Blocks d18374966859414961920CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d18374966859414961920Stock; decide +kernel
  · decide +kernel
  · simp only [d18374966859414961920Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d281470681808895Mask : Nat := 0xffff0000ffff
def d281470681808895Goal : Nat := 0xe8880000a080
def d281470681808895Stock : List Nat := [0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000]
def d281470681808895Witnesses : List (Nat × Nat × Nat) := [(0xaaaa0000aaaa, 7, 6), (0xcccc0000cccc, 7, 5), (0xf0f00000f0f0, 7, 3), (0xff000000ff00, 13, 5), (0xffff00000000, 35, 3)]
def d281470681808895Fact : (Nat × List Nat × Nat × Nat) := (d281470681808895Mask, d281470681808895Stock, 7, d281470681808895Goal)
def d281470681808895Cuts : List (Nat × List Nat × Nat × Nat) := []
def d281470681808895Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 35, 46, 15, 39, 43, 45, 47, 7, 7, 7, 11, 14, 38, 41, 0, 1, 2, 3, 4, 5, 6, 8], rfl⟩
def d281470681808895Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x7c010f0208012b01, 0xb8012706cc038401, 0x850b200a9c036001, 0xb00f740e610d440c])) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def d281470681808895States := dagTrace d281470681808895Mask d281470681808895Stock 6 d281470681808895Data
def d281470681808895Offsets : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x294630735ac52820, 0xa4e7])) (.leaf 0x294)) 5)
def d281470681808895Edges : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x4627a2020f10801f, 0x7cfb0b85e74d61c4, 0x7b899c47c4845cc3])) (.leaf 0x94952587c860)) 12)
def d281470681808895Links := directLinks d281470681808895Offsets d281470681808895Edges 8
def d281470681808895Sample : Nat × Nat := ((certificateNat [0x8340c070281c0607, 0xc160f06034120d02, 0x4231088c06230703, 0xb058ac4c271289c4, 0x48b44a2d150ac522, 0xb84c2e070b8582d1, 0x4070081c582e150, 0x70701c16070201c, 0x2034020d1301c4a, 0x8341c0d05834100d, 0xc060f16034520d12, 0x40f0483c0c0f0283, 0x30108c02230603c1, 0x308c4a231008c162, 0x9c06271508c52231, 0x44271089c0c27028, 0x2b048ac062b1209c, 0x140ac442b108ac14, 0x8b4182d048b40a2d, 0x80c2e140b4482d10, 0x82e110b8182e050b, 0xf070bc162f140b84, 0x50bc522f130bc4a2, 0x1c12070001c582f1, 0x44071081c1807050, 0xd01834000d1201c, 0x12034420d050340c]), 96)
def d281470681808895Tags := dagTraceTags d281470681808895Mask 96 (dagTagBases d281470681808895Stock (certificateNat [0xffffffffff87ffff, 0x3ff8ffc7fffff03f, 0x3ffffc0ffffffc0, 0x3f00fffffff18ff, 0xc07fe0f8ffffffff, 0xfc07fffffc000fff, 0xfffff000007fff00, 0x7ffff]) (certificateNat [0x2cb552da54836b5b, 0x2d38b5c54891500b, 0x3922b2c0555a6546, 0x26309acba5d18ae, 0xc6ee0f09244e555, 0x207739a6980c4e37, 0xe38f80383077de00, 0xc387ce38]) 96) 6 d281470681808895Data
def d281470681808895CutsFor (i : Nat) := d281470681808895Cuts
theorem d281470681808895CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d281470681808895CutsFor i) : x ∈ d281470681808895Cuts := by
  exact hx
def d281470681808895Check (i : Nat) := dagCheckNode d281470681808895Mask d281470681808895Goal d281470681808895Chart (dagKnownCloses d281470681808895Goal (d281470681808895CutsFor i)) 16 d281470681808895States noMoves d281470681808895Links d281470681808895Sample d281470681808895Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d281470681808895Autos : DagMovesOK d281470681808895Mask d281470681808895Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d281470681808895Roots : dagCheckRoots d281470681808895Mask d281470681808895Goal d281470681808895Chart (dagKnownCloses d281470681808895Goal d281470681808895Cuts) d281470681808895Witnesses (dagRef 16 d281470681808895States noMoves d281470681808895Links 0) d281470681808895Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d281470681808895Block0 : treeBlock 0 13 d281470681808895Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d281470681808895Block13 : treeBlock 13 3 d281470681808895Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d281470681808895Blocks : treeBlock 0 16 d281470681808895Check = true := (@treeBlock_merge 0 13 3 d281470681808895Check d281470681808895Block0 d281470681808895Block13)
def d281470681808895Known : Known d281470681808895Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d281470681808895Bound : Lower d281470681808895Mask d281470681808895Stock d281470681808895Goal 7 := by
  apply lowerDag _ _ _ _ d281470681808895Autos _ _ _ d281470681808895Known _ d281470681808895Roots d281470681808895Blocks d281470681808895CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d281470681808895Stock; decide +kernel
  · decide +kernel
  · simp only [d281470681808895Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d16782920098433788136Mask : Nat := 0xe8e8e8e8e8e8e8e8
def d16782920098433788136Goal : Nat := 0xe8c8e888e8c0a080
def d16782920098433788136Stock : List Nat := [0xa8a8a8a8a8a8a8a8, 0xc8c8c8c8c8c8c8c8, 0xe0e0e0e0e0e0e0e0, 0xe800e800e800e800, 0xe8e80000e8e80000, 0xe8e8e8e800000000]
def d16782920098433788136Witnesses : List (Nat × Nat × Nat) := [(0xa8a8a8a8a8a8a8a8, 7, 6), (0xc8c8c8c8c8c8c8c8, 7, 5), (0xe0e0e0e0e0e0e0e0, 7, 3), (0xe800e800e800e800, 13, 5), (0xe8e80000e8e80000, 22, 6), (0xe8e8e8e800000000, 35, 3)]
def d16782920098433788136Fact : (Nat × List Nat × Nat × Nat) := (d16782920098433788136Mask, d16782920098433788136Stock, 8, d16782920098433788136Goal)
def d16782920098433788136Cuts : List (Nat × List Nat × Nat × Nat) := []
def d16782920098433788136Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 22, 35, 46, 15, 23, 27, 29, 30, 31, 39, 11, 14, 19, 38, 53, 3, 5, 6, 21, 37, 11, 11], rfl⟩
def d16782920098433788136Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.leaf (certificateNat [0x30010d020801b701, 0xb801250630010e04, 0x7e0b30027c012608, 0x5a0f320e310d200c])) (.leaf (certificateNat [0xd2134412c1118510, 0xf816b0157414]))) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def d16782920098433788136States := dagTrace d16782920098433788136Mask d16782920098433788136Stock 7 d16782920098433788136Data
def d16782920098433788136Offsets : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x8c62d6a527394820, 0xce31])) (.leaf 0x1ad6b5ad6b5a)) 5)
def d16782920098433788136Edges : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xc20207083421003f, 0x488e32698a098c4a, 0x6c210ab7ea3a3d6a, 0x8e0d])) (.leaf (certificateNat [0x3302980cc2df13d2, 0x4485244be28c0f70, 0x1]))) 13)
def d16782920098433788136Links := directLinks d16782920098433788136Offsets d16782920098433788136Edges 8
def d16782920098433788136Sample : Nat × Nat := ((certificateNat [0x8340c070281c0607, 0xc0c160703c160f02, 0x61b0586c2a170985, 0x70188c1c1e0a8742, 0x28b4162b1309c4a2, 0xd82633130b81c2e1, 0x16071a8f46a37130, 0x70a81c26070701c, 0x7034160d1301c4a, 0x83c060f128342a0d, 0x82616070580c0f02, 0xa170185c4c160a85, 0xd0186c6a170305c0, 0x587c0c1e1a8740a1, 0x8c2a1f0987c1c1f0, 0x4c231288c2623058, 0x270309c0a270189c, 0x1a8b40a2d018ac6a, 0x8bc1c2f058bc0c2e, 0x86a33018cc4c2f12, 0xa37098dc6a36030d, 0xb058ec4c37128dc2, 0x70f84a3d0a8f4263, 0x346a071a8fc4c3e0, 0x260f1a8340c0d018, 0x161303c4a0f0a83c, 0x585c6a160285806]), 96)
def d16782920098433788136Tags := dagTraceTags d16782920098433788136Mask 96 (dagTagBases d16782920098433788136Stock (certificateNat [0xfffefe1fffd3efbf, 0x3f7df7f78ff9fe7e, 0xff1e7fff3fff3ffc, 0xde1fdfffffeed9ff, 0xc08f1e38ffff9f9f, 0xfefe01fe01fe01f, 0x1fffe000f01fc0, 0xffe000f00fffe0, 0xfffffffe00000]) (certificateNat [0xf6faf6cf5dd36f9b, 0xe73db6f5f7b9ef6a, 0x996672b72b6f2b74, 0xdd95ddbbbaeed96e, 0xc30512306edf9ddd, 0x8002200600260020, 0x905890c10cd00d80, 0x30eac0004398c740, 0x4c9d195891809102]) 96) 7 d16782920098433788136Data
def d16782920098433788136CutsFor (i : Nat) := d16782920098433788136Cuts
theorem d16782920098433788136CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d16782920098433788136CutsFor i) : x ∈ d16782920098433788136Cuts := by
  exact hx
def d16782920098433788136Check (i : Nat) := dagCheckNode d16782920098433788136Mask d16782920098433788136Goal d16782920098433788136Chart (dagKnownCloses d16782920098433788136Goal (d16782920098433788136CutsFor i)) 23 d16782920098433788136States noMoves d16782920098433788136Links d16782920098433788136Sample d16782920098433788136Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d16782920098433788136Autos : DagMovesOK d16782920098433788136Mask d16782920098433788136Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d16782920098433788136Roots : dagCheckRoots d16782920098433788136Mask d16782920098433788136Goal d16782920098433788136Chart (dagKnownCloses d16782920098433788136Goal d16782920098433788136Cuts) d16782920098433788136Witnesses (dagRef 23 d16782920098433788136States noMoves d16782920098433788136Links 0) d16782920098433788136Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d16782920098433788136Block0 : treeBlock 0 13 d16782920098433788136Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d16782920098433788136Block13 : treeBlock 13 10 d16782920098433788136Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d16782920098433788136Blocks : treeBlock 0 23 d16782920098433788136Check = true := (@treeBlock_merge 0 13 10 d16782920098433788136Check d16782920098433788136Block0 d16782920098433788136Block13)
def d16782920098433788136Known : Known d16782920098433788136Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d16782920098433788136Bound : Lower d16782920098433788136Mask d16782920098433788136Stock d16782920098433788136Goal 8 := by
  apply lowerDag _ _ _ _ d16782920098433788136Autos _ _ _ d16782920098433788136Known _ d16782920098433788136Roots d16782920098433788136Blocks d16782920098433788136CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d16782920098433788136Stock; decide +kernel
  · decide +kernel
  · simp only [d16782920098433788136Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d6872316419617283935Mask : Nat := 0x5f5f5f5f5f5f5f5f
def d6872316419617283935Goal : Nat := 0x4a4848084a400000
def d6872316419617283935Stock : List Nat := [0xa0a0a0a0a0a0a0a, 0x4c4c4c4c4c4c4c4c, 0x5050505050505050, 0x5f005f005f005f00, 0x5f5f00005f5f0000, 0x5f5f5f5f00000000]
def d6872316419617283935Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0a0a0a0a0a, 25, 24), (0x4c4c4c4c4c4c4c4c, 22, 20), (0x5050505050505050, 22, 18), (0x5f005f005f005f00, 25, 17), (0x5f5f00005f5f0000, 22, 6), (0x5f5f5f5f00000000, 35, 3)]
def d6872316419617283935Fact : (Nat × List Nat × Nat × Nat) := (d6872316419617283935Mask, d6872316419617283935Stock, 9, d6872316419617283935Goal)
def d6872316419617283935Cuts : List (Nat × List Nat × Nat × Nat) := []
def d6872316419617283935Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 25, 35, 46, 27, 30, 43, 51, 54, 57, 59, 62, 11, 14, 19, 38, 41, 58, 60, 0, 1, 2, 3, 4], rfl⟩
def d6872316419617283935Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x681020041002b701, 0x3080156a08c0010, 0x5be0256010740722, 0x83c3848022801048, 0x2600])) (.leaf (certificateNat [0xc023600d9804b401, 0x19d0084002c1849, 0xb1e298712f80458, 0x9d0086402448c8a0, 0x5801]))) (.leaf (certificateNat [0xa008ad09f01eb00e, 0xa3c8011b0069c022, 0x5cb0049e924c0125, 0xadd38fe9a4c013da, 0x2600]))) (.branch (.branch (.leaf (certificateNat [0x6008c421600a7404, 0x1a4008c002320a6, 0x98440881ec10e66, 0xb3451b00291124e0, 0x3a0a])) (.leaf (certificateNat [0xc012c004e9430801, 0xd3c90053f4a75a47, 0xb7ea9b752cc0151, 0xac6b9f002b0ac7e0, 0x73d7]))) (.leaf (certificateNat [0x6008480d98021101, 0xb301d980220056, 0x63342d6006740222, 0xbe03d601c740d670, 0x19b7])))) (.branch (.branch (.branch (.leaf (certificateNat [0x40084c48c0063001, 0x298011980460018, 0x8a46a280ecc0648, 0xa140840023002100, 0x2201])) (.leaf (certificateNat [0x40098e488b22f804, 0xa4e59c80267941, 0xdb00063006940214, 0x8a0059f3ad8014bc, 0x69cf]))) (.leaf (certificateNat [0x29c800576a23001, 0x21100d8a0435011, 0x88569f00cb0053a, 0xc5010c0070c022c0, 0x18af]))) (.branch (.branch (.leaf (certificateNat [0x4008a8c9f02eb016, 0x82a4008c00226020, 0x98420880e20065a, 0xb3431b002910a6c0, 0x3a06])) (.leaf (certificateNat [0xa01c2009f802ebb0, 0xdb89805f16b20048, 0x7c]))) (.leaf (certificateNat [0x6009900d80021001, 0xbbc80046eeb14056, 0x1a4008f0025b782b, 0xc50050efb2c04720, 0x45bf]))))) 17) (packedAt (.leaf 0x0) 1) 8 0 1
def d6872316419617283935WireWords : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x4c4c4c4c, 0x5f5f5f5f, 0x5f5f00005f5f, 0x5f005f005f005f, 0x505050505050505, 0x808080808080808, 0xa000a000a000a00, 0xa080a080a080a08, 0xa0a00000a0a0000, 0xa0a08080a0a0808, 0xa0a0a0a00000000, 0xa0a0a0a0a000a00, 0xa0a0a0a0a0a0000, 0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf0f0f0f0f0f0f0f])) (.leaf (certificateNat [0x5f005f000a000a00, 0x5f005f005f000000, 0x5f005f005f005f00, 0x5f0a5f0a00000000, 0x5f0a5f0a5f0a5f0a, 0x5f4c00005f4c0000, 0x5f4c5f4c00000000, 0x5f4c5f4c5f4c5f4c, 0x5f5000005f500000, 0x5f505f005f505f00, 0x5f505f505f505f50, 0x5f5f000000000000, 0x5f5f00005f5f0000, 0x5f5f0a0a5f5f0a0a, 0x5f5f4c4c00000000, 0x5f5f4c4c5f5f4c4c]))) (.leaf (certificateNat [0x4e004e004e004e00, 0x4e4e00004e4e0000, 0x4e4e4e4e00000000, 0x4e4e4e4e4e4e4e4e, 0x5000500050005000, 0x5040504050405040, 0x5050000050500000, 0x5050404050504040, 0x5050500050505000, 0x5050505000000000, 0x5050505040404040, 0x5050505050500000, 0x5050505050505050, 0x5353535353535353, 0x5555555555555555, 0x5858585858585858]))) (.branch (.branch (.leaf (certificateNat [0x1313131313131313, 0x131313135f5f5f5f, 0x1717171717171717, 0x1f1f1f1f1f1f1f1f, 0x4040404040404040, 0x4848484800000000, 0x4848484840404040, 0x4848484848484848, 0x4a4a4a4a4a4a4a4a, 0x4c004c004c004c00, 0x4c4c00004c4c0000, 0x4c4c4c4c00000000, 0x4c4c4c4c40400000, 0x4c4c4c4c40404040, 0x4c4c4c4c4c4c0000, 0x4c4c4c4c4c4c4c4c])) (.leaf (certificateNat [0x5f5f50505f5f5050, 0x5f5f5f005f5f5f00, 0x5f5f5f5f00000000, 0x5f5f5f5f0a0a0a0a, 0x5f5f5f5f13131313, 0x5f5f5f5f4c4c4c4c, 0x5f5f5f5f50500000, 0x5f5f5f5f50505050, 0x5f5f5f5f5f000000, 0x5f5f5f5f5f005f00, 0x5f5f5f5f5f5f0000]))) (.leaf (certificateNat [0x5a005a005a005a00, 0x5a0a5a0a5a0a5a0a, 0x5a505a505a505a50, 0x5a5a00005a5a0000, 0x5a5a0a0a5a5a0a0a, 0x5a5a50505a5a5050, 0x5a5a5a5a00000000, 0x5a5a5a5a0a0a0a0a, 0x5a5a5a5a50505050, 0x5a5a5a5a5a5a5a5a, 0x5c5c5c5c00000000, 0x5c5c5c5c5c5c5c5c, 0x5f0000005f000000, 0x5f004c005f004c00, 0x5f0050005f005000, 0x5f005f0000000000])))) 64)
def d6872316419617283935StateRows : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x40e029cd86b500e8, 0xf5a4580539b0d7ad, 0xc35e80ab00a7361a, 0x4d86bce155014e6, 0x804d86bd6a038c00, 0x7300a7361af4041, 0xb50046014e6c35a8, 0x6bd6a006c029cd5e, 0x9b0d7ad400980538, 0x6a7361af5a807380, 0xf30a029cd86e97a0, 0xa01c19c000a7361a, 0x6c3608073539b0d6, 0x14e])) (.leaf (certificateNat [0x1cc029cd86b500a6, 0xd403980539b0d420, 0xc35a807300a735f2, 0x6c35a80e0e7013e6, 0x804d86b50121cc02, 0x823009b0d01c2039, 0x70703601356a0383, 0x6b501c1ce021ad40, 0xa7361ad4039e9cd8, 0x7014e6c356807356, 0xf1cc029cd868080e, 0x101c1180539b0d00, 0x1a020381b00a7350, 0x14e]))) (.leaf (certificateNat [0x4c029c374b50036, 0xd4039c04d86e96a0, 0xc35a6073539b0dd2, 0x9cd62b500e6014e6, 0x805386d16a01cc02, 0x83b809b0dbad4039, 0xcd00e6a7361ad403, 0xb0d6a01ce029cd86, 0x9b121ad4039a9cd8, 0x6a7361ad40384b80, 0x1ce029cd86d900e, 0xa01c2de9ce9b0d6a, 0x6c3728073539b0d6, 0x14e]))) (.branch (.branch (.leaf (certificateNat [0x4a0005386607035, 0x303980009b0cc0e, 0xc338607280a7361a, 0x9cd86e8c0e600026, 0x4000a7358981ca02, 0x7280014e1b43039, 0x80e0e600026c36e6, 0xb0d00e0ac026c374, 0xa735d31403980539, 0x600029b462807280, 0x1ca029c374d100e, 0x374039800086dda2, 0x6ba403823009b0dd, 0x14e])) (.leaf (certificateNat [0x8e029cd86b4f0e6, 0xe080d80539ab500e, 0xa01c101300a6b500, 0x6c35a80704701356, 0xa9cd86f56a01cf4e, 0x7380b3361ad4039, 0xa500e6a74a6c35a8, 0x7016a01ce029cd86, 0xa7361ad4039e9cd8, 0x7014e6c35a80635a, 0x304c029c35a80703, 0xa01c0dc0435a8070, 0x6435a8073d39b0d6, 0xa736]))) (.leaf (certificateNat [0x1ca029cd8680c8e6, 0x325580009b0ce19, 0xc33864aa80a7361a, 0x9cd8680a0e600026, 0x80009b0ce141ca02, 0x87280013619c2a39, 0x54704500026c32a4, 0x670a8e06a0004d38, 0x9b0d01c2a3980008, 0x6014e6c338547300, 0xe06c029cd4054704, 0x151c0980538680a8, 0x1ad405473809b0d0, 0xa736])))) (.branch (.branch (.branch (.leaf (certificateNat [0xcc000539b0cc0e5, 0x44039c0539b0ca8e, 0xad487073539b0d6a, 0x4d8670a8e501361, 0x800086b511c1ca00, 0x7300a7361a02a39, 0x8900e6014e6ad428, 0x6b51a01cc029c35a, 0xa7361ba4039c04d8, 0x6014e6c374447300, 0x31ca000539b0cc0e, 0x982c394000a73619, 0x9cd3038228001361, 0x2])) (.leaf (certificateNat [0x1ce026c340407026, 0x54039e9cd86b5010, 0xc364b503539b0d6a, 0x6cb86b500e7014e6, 0xc053930d6a01cd4e, 0x503539b0d6a74039, 0xb500e6014e6c36ab, 0xb0d6a01cc029cd94, 0x1361ad3a3940579, 0x6a7466c35a807380, 0x1ce029cd7eb500e, 0xb85a81a9cd86b552, 0x6c35a807380a7361, 0xb14e]))) (.leaf (certificateNat [0x1ce000539b0cb8e5, 0xd4039aa539b0d6a0, 0xc35a447380a7360a, 0x9cd86b888e6014e6, 0x80559b0d6911cc02, 0x82300a7361912039, 0x447036014e6ad223, 0x6b488e04c029c35a, 0x9b0d6a02239c04d8, 0x6014e6c35c807353, 0x11cc02acd86b500e, 0x9c223980539b0ca9, 0x6c3405473809b0d6, 0x14e]))) (.branch (.branch (.leaf (certificateNat [0x4c029c374807036, 0xa5a81c04d86e900e, 0xc374b48b00a7361b, 0x9cd86e96986014e6, 0x4000a7358ad30a02, 0xe300014e1b45a61, 0xe9010601361ba5a8, 0xb0d6a00ac029cd86, 0xa735d315a8180539, 0x600026b762b50280, 0xd40a029c374d16a0, 0x375a81800086dda2, 0x6ba5a8023009b0dd, 0x14e])) (.leaf (certificateNat [0x1ad6e9cd86b500e7, 0xd3e3980539b0d6a0, 0xc358807300a7361a, 0x9cd84b500e6014e6, 0x804d86b500e04e02, 0x813809b0d6a01c05, 0xa7361ad403]))) (.leaf (certificateNat [0x32a029cd86b50196, 0xc2a3980009b0d69c, 0xc376547280a7361b, 0x6c35a70a8e600026, 0xa9cd86f16a01ce02, 0x873809b0ddad4039, 0xb500e7a7361ad406, 0xb0d6a010d4e6c886, 0xa7361a6403980539, 0x6014e3435a807300, 0xb1ce026c786b500e, 0x9c3639a9cd86b501, 0x6c35a8073809b0d6, 0xa742]))))) 53)
def d6872316419617283935States (i : Nat) := readStateRow d6872316419617283935WireWords d6872316419617283935StateRows 7 7 (fun _ => match dagTrace d6872316419617283935Mask d6872316419617283935Stock 8 d6872316419617283935Data i with | none => [] | some s => s.2.2) i
def d6872316419617283935Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xdc6e361b0b80200, 0x872381c0e070381c, 0x1d0e])) (.leaf (certificateNat [0xb317ebf5fafd7ebb, 0x5a2d16833d9ccd66, 0x6cb6]))) (.leaf (certificateNat [0x20100803e1f0f87c, 0xd068241205028040, 0x41a0]))) (.branch (.branch (.leaf (certificateNat [0x178b65b2d168b45a, 0xc2612f97cbc5e2f, 0x3219])) (.leaf (certificateNat [0x3b5daed76b8dc6e2, 0x9e0f077bbddeee77, 0x7d3e]))) (.leaf (certificateNat [0x29146a3512894094, 0x156ab55aad56ab52, 0x56ab])))) (.branch (.branch (.branch (.leaf (certificateNat [0x9148a431f0f47a3c, 0x8a8542391c8c4622, 0x2d16])) (.leaf (certificateNat [0x371b6db6d365b2d9, 0x5c2e07037dbedf6e, 0x7138]))) (.leaf (certificateNat [0x2412086432150a84, 0x1289448241209048, 0x4a25]))) (.branch (.branch (.leaf (certificateNat [0x1d8e874349a0ce66, 0x8f0783b1d8ec763b, 0x3d1e])) (.leaf (certificateNat [0x3f9fcfe7f3f9f4fa, 0x2110884]))) (.leaf (certificateNat [0xacd64b258ac560ad, 0x974ba5d2e96cb65a, 0x5dae]))))) 9)
def d6872316419617283935Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xe07858240410003f, 0x14ad0854c4024130, 0x9af8c50856642a1a, 0xc89163088ea376f1, 0x4725])) (.leaf (certificateNat [0x12d1896564896c26, 0x7c51ac240e8dc614, 0xad]))) (.leaf (certificateNat [0xf26261312a58904c, 0x10010214a40a0304, 0x22a0d4cc54362907, 0x2ab156160ae74562, 0x597c]))) (.branch (.leaf (certificateNat [0x4300cc504e1030cc, 0x40ab0051982acc1, 0x9110c4706036200c, 0x979d0a8c25244241, 0x2c48])) (.leaf (certificateNat [0x826af1104c530a20, 0x313518598c06e4e2, 0xc3f33a1d610c7474, 0x34a71a138ce60887, 0x6b30])))) (.branch (.branch (.leaf (certificateNat [0x460a8aed396f5cb1, 0x69ceb3e298f12c38, 0x5d7b9ea9bf52db9f, 0x81022ddf36af8b07, 0x306])) (.leaf (certificateNat [0x56631b3185982030, 0x1031849842208086, 0xc34ac1a0e8ce4465, 0x39191c020d2d8686, 0x748a]))) (.branch (.leaf (certificateNat [0xd6c15a7098a8569c, 0x300f980b5b04e542, 0x31c080cc10426020, 0x9f9d0e8c27244341, 0x3c48])) (.leaf (certificateNat [0x70450422785138d8, 0x2d179655c8810200, 0x6d12c238e8d8613f, 0x543329a4946f8876, 0xab7e]))))) (.branch (.branch (.branch (.leaf (certificateNat [0x231bc16ddcae924f, 0x3dd21d684e928679, 0x9bfa2df50e9a7f4b, 0x53a8e953f3697964, 0xac58])) (.leaf (certificateNat [0xe8a2e43174c0b658, 0x1031049802206085, 0x8361d17488222564, 0x35b39a99acccc6d5, 0x6e7c]))) (.branch (.leaf (certificateNat [0x17c17334a18260b0, 0x3a0f91074401a083, 0x11b3085603c8520, 0x119809d984c90253, 0x252a])) (.leaf (certificateNat [0xd190388018111714, 0x66c7ac238e8ac448, 0x2498a0e09920f886, 0x4cc6261292e28957, 0x9a60])))) (.branch (.branch (.leaf (certificateNat [0x958041d01c880c20, 0x180230029f00ab50, 0x79303448182804, 0xb18040502030113, 0x1748])) (.leaf (certificateNat [0x21838841cd98e2c0, 0x483c9e1cc60ed207, 0xa3f451f258f6e47a, 0x41ce209b102cc805, 0x504]))) (.branch (.leaf (certificateNat [0x17c1f334dd6a80b0, 0x6c1a920d9206a604, 0xc1da70f5b06c483b, 0x22b61113886543d6, 0x4690])) (.leaf (certificateNat [0x2cac11024400e08, 0x58479d1b4c2805a3, 0x458bf2b5f110cda2, 0x3822d2416714b28, 0xa10])))))) 17)
def d6872316419617283935Links := directLinks d6872316419617283935Offsets d6872316419617283935Edges 9
def d6872316419617283935Sample : Nat × Nat := ((certificateNat [0x8642816090580c16, 0xc161b0c064221904, 0x41e07078341b0986, 0x31088c06230e0783, 0x50ac522b058ac442, 0xb8542e130b81c2e1, 0x6433188cc2633160, 0x391a0d86436130d8, 0x1d0ec7039188e452, 0x5804161e0f8743e, 0x82616080581c1602, 0x4161305838160d05, 0x90406402191a0586, 0xd064261908064161, 0x6462191486438190, 0x141b0486c061b1c0, 0x1b0c06c241b0886c, 0x6078141e0307874, 0x78301e0a078241e, 0xc04230088c781e1d, 0xc231008c26230588, 0x31888c54231488c4, 0x50ac122b018ac642, 0xac502b110ac422b0, 0x182e050b80c2e1d0, 0x2e140b8482e110b8, 0x88cc06331e0b874]), 96)
def d6872316419617283935Tags := dagTraceTags d6872316419617283935Mask 96 (dagTagBases d6872316419617283935Stock (certificateNat [0x1ffff000f1c3f1f8, 0x8fffffc7c03fffe0, 0xffffffffffc00fff, 0xe0000fff0e3c0e07, 0xf03f8ff83fc0001f, 0x3fff801ffffff003, 0xffffffffffc00fff, 0xfffff000c000001f, 0xffffffe000000003]) (certificateNat [0x2d9504030c1b0d8, 0x875ed7c3c005a9a0, 0x52ead5c9754346d5, 0xa0040b1a0a2c0a05, 0xd0378f6825400412, 0x39b3189cd9ae6193, 0x1e378de3edc00db6, 0xffbb6000b020611f, 0x3e3c7e1810380e03]) 96) 8 d6872316419617283935Data
def d6872316419617283935CutsFor (i : Nat) := d6872316419617283935Cuts
theorem d6872316419617283935CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d6872316419617283935CutsFor i) : x ∈ d6872316419617283935Cuts := by
  exact hx
def d6872316419617283935Check (i : Nat) := dagCheckNode d6872316419617283935Mask d6872316419617283935Goal d6872316419617283935Chart (dagKnownCloses d6872316419617283935Goal (d6872316419617283935CutsFor i)) 184 d6872316419617283935States noMoves d6872316419617283935Links d6872316419617283935Sample d6872316419617283935Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Autos : DagMovesOK d6872316419617283935Mask d6872316419617283935Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Roots : dagCheckRoots d6872316419617283935Mask d6872316419617283935Goal d6872316419617283935Chart (dagKnownCloses d6872316419617283935Goal d6872316419617283935Cuts) d6872316419617283935Witnesses (dagRef 184 d6872316419617283935States noMoves d6872316419617283935Links 0) d6872316419617283935Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block0 : treeBlock 0 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block13 : treeBlock 13 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block26 : treeBlock 26 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block39 : treeBlock 39 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block52 : treeBlock 52 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block65 : treeBlock 65 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block78 : treeBlock 78 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block91 : treeBlock 91 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block104 : treeBlock 104 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block117 : treeBlock 117 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block130 : treeBlock 130 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block143 : treeBlock 143 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block156 : treeBlock 156 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block169 : treeBlock 169 13 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block182 : treeBlock 182 2 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d6872316419617283935Blocks : treeBlock 0 184 d6872316419617283935Check = true := (@treeBlock_merge 0 91 93 d6872316419617283935Check (@treeBlock_merge 0 39 52 d6872316419617283935Check (@treeBlock_merge 0 13 26 d6872316419617283935Check d6872316419617283935Block0 (@treeBlock_merge 13 13 13 d6872316419617283935Check d6872316419617283935Block13 d6872316419617283935Block26)) (@treeBlock_merge 39 26 26 d6872316419617283935Check (@treeBlock_merge 39 13 13 d6872316419617283935Check d6872316419617283935Block39 d6872316419617283935Block52) (@treeBlock_merge 65 13 13 d6872316419617283935Check d6872316419617283935Block65 d6872316419617283935Block78))) (@treeBlock_merge 91 39 54 d6872316419617283935Check (@treeBlock_merge 91 13 26 d6872316419617283935Check d6872316419617283935Block91 (@treeBlock_merge 104 13 13 d6872316419617283935Check d6872316419617283935Block104 d6872316419617283935Block117)) (@treeBlock_merge 130 26 28 d6872316419617283935Check (@treeBlock_merge 130 13 13 d6872316419617283935Check d6872316419617283935Block130 d6872316419617283935Block143) (@treeBlock_merge 156 13 15 d6872316419617283935Check d6872316419617283935Block156 (@treeBlock_merge 169 13 2 d6872316419617283935Check d6872316419617283935Block169 d6872316419617283935Block182)))))
def d6872316419617283935Known : Known d6872316419617283935Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Bound : Lower d6872316419617283935Mask d6872316419617283935Stock d6872316419617283935Goal 9 := by
  apply lowerDag _ _ _ _ d6872316419617283935Autos _ _ _ d6872316419617283935Known _ d6872316419617283935Roots d6872316419617283935Blocks d6872316419617283935CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d6872316419617283935Stock; decide +kernel
  · decide +kernel
  · simp only [d6872316419617283935Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d18229657326799601856Mask : Nat := 0xfcfcc0c0fcfcc0c0
def d18229657326799601856Goal : Nat := 0xe8c8c080e8c08080
def d18229657326799601856Stock : List Nat := [0xa8a88080a8a88080, 0xccccc0c0ccccc0c0, 0xf0f0c0c0f0f0c0c0, 0xfc00c000fc00c000, 0xfcfc0000fcfc0000, 0xfcfcc0c000000000]
def d18229657326799601856Witnesses : List (Nat × Nat × Nat) := [(0xa8a88080a8a88080, 7, 6), (0xccccc0c0ccccc0c0, 22, 20), (0xf0f0c0c0f0f0c0c0, 22, 18), (0xfc00c000fc00c000, 46, 38), (0xfcfc0000fcfc0000, 22, 6), (0xfcfcc0c000000000, 46, 14)]
def d18229657326799601856Fact : (Nat × List Nat × Nat × Nat) := (d18229657326799601856Mask, d18229657326799601856Stock, 9, d18229657326799601856Goal)
def d18229657326799601856Cuts : List (Nat × List Nat × Nat × Nat) := []
def d18229657326799601856Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 22, 46, 15, 23, 27, 29, 30, 31, 39, 47, 51, 14, 19, 38, 53, 58, 60, 6, 18, 20, 21, 26, 28], rfl⟩
def d18229657326799601856Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc81020041002b701, 0x124004620820033, 0x5214252002320766, 0x1103582189001430, 0x4887])) (.leaf (certificateNat [0x8021d00d2a044401, 0x8b3841241e910e5, 0x8ce29f026b0123a, 0xc501198061001600, 0x6c00]))) (.branch (.leaf (certificateNat [0x9fd09f022b010, 0x930056e8acc026, 0x5c80057692b80318, 0x2440c8804b901102, 0x4902])) (.leaf (certificateNat [0x1e1b60048b82f803, 0xe3b9009080267c43, 0x21100c6404290148, 0xbe01d600cc001688, 0x4967])))) (.branch (.branch (.leaf (certificateNat [0xa008ac88c0050001, 0x93c8011b0069c022, 0x22e00c9804280125, 0x9ecba58024f2c800, 0x6200])) (.leaf (certificateNat [0x2020c40d20022001, 0x1a5408880290052, 0x62482d2214b0043a, 0xa1eb9f01cb00d3a0, 0x8a00]))) (.branch (.leaf (certificateNat [0x4009982998028608, 0xa4039b0069c022, 0xa44496006740222, 0x11005982a92146c0, 0x3a01])) (.leaf (certificateNat [0x200a7f88ebc2f802, 0x1b30098002a3e49, 0x5b7fa9b802dbe89c, 0xac7b9f0041201587, 0x73f7]))))) (.branch (.branch (.branch (.leaf (certificateNat [0xc092c044e820920f, 0x8bb1009680209147, 0x84c68c004b80107, 0xc501198069002300, 0x138f])) (.leaf (certificateNat [0xc0096e48af22d806, 0xcbcb011c80690023, 0x21540c4004110142, 0xbe01d600c7405668, 0x434f]))) (.branch (.leaf (certificateNat [0xa9be01d600c7405, 0x23300cc00500011, 0x124004400231588a, 0xa100420028504660, 0x6c01])) (.leaf (certificateNat [0xb440c88043201, 0xebbe01d600c74056, 0xdb3f698003180149, 0x9d37a5805080169e, 0x5800])))) (.branch (.branch (.leaf (certificateNat [0x8008c40840027d30, 0x83a4004640acc024, 0x5a40050c12cc0142, 0xa4839221a440c608, 0x3a07])) (.leaf (certificateNat [0xb06c9b006d801, 0x2b6811b20674021, 0xb1ee98772f80658, 0x1d004897b2c028a0, 0x5801]))) (.branch (.leaf (certificateNat [0xa0db38699a32b003, 0x8c9d9f03ab01c3, 0x2840050a06900110, 0xa7004cc0e4406430, 0x4804])) (.leaf (certificateNat [0x1c500a1002ebf0, 0x3e7d84c02f8f49])))))) 17) (packedAt (.leaf 0x0) 1) 8 0 1
def d18229657326799601856WireWords : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xccccc0c0, 0xfcfcc0c0, 0x404000004040, 0xc0c00000c0c0, 0xfc00c000fc00c0, 0xc0c00000c0c0000, 0xc0cc0c00c0cc0c0, 0x3030000030300000, 0x30300000fcfcc0c0, 0x3030c0c03030c0c0, 0x3c3c00003c3c0000, 0x5454000054540000, 0x5454404054544040, 0x8888808088888080, 0xa0a08080a0a08080, 0xa8008000a8008000])) (.leaf (certificateNat [0xfca8c08000000000, 0xfca8c080fca8c080, 0xfccc0000fccc0000, 0xfcccc0c000000000, 0xfcccc0c0fcccc0c0, 0xfcf00000fcf00000, 0xfcf0c0c0fcf0c0c0, 0xfcfc000000000000, 0xfcfc0000cccc0000, 0xfcfc0000f0f00000, 0xfcfc0000fcfc0000, 0xfcfc8000fcfc8000, 0xfcfc8080fcfc0000, 0xfcfc8080fcfc8080, 0xfcfcc00000000000, 0xfcfcc000fcfc0000]))) (.leaf (certificateNat [0xccccc0c0c0c0c0c0, 0xccccc0c0cccc0000, 0xccccc0c0ccccc0c0, 0xe0e0c0c0e0e0c0c0, 0xe8e88080e8e88080, 0xec00c000ec00c000, 0xecccc0c0ecccc0c0, 0xecec0000ecec0000, 0xecec8080ecec8080, 0xececc0c000000000, 0xececc0c0ececc0c0, 0xf000c000f000c000, 0xf0c0c0c0f0c0c0c0, 0xf0f00000f0f00000, 0xf0f08080f0f08080, 0xf0f0c000f0f0c000]))) (.branch (.branch (.leaf (certificateNat [0xa8888080a8888080, 0xa8a80000a8a80000, 0xa8a8808000000000, 0xa8a88080a8a88080, 0xa8a8c0c0a8a8c0c0, 0xc0c00000c0c00000, 0xc0c0c0c0c0c0c0c0, 0xc8c8c0c0c0c0c0c0, 0xc8c8c0c0c8c8c0c0, 0xcc00c000cc00c000, 0xccc0c0c0ccc0c0c0, 0xcccc0000cccc0000, 0xcccc8080cccc8080, 0xccccc000ccccc000, 0xccccc0c000000000, 0xccccc0c0c0c00000])) (.leaf (certificateNat [0xfcfcc000fcfcc000, 0xfcfcc0c000000000, 0xfcfcc0c030300000, 0xfcfcc0c0a0a08080, 0xfcfcc0c0a8008000, 0xfcfcc0c0a8a88080, 0xfcfcc0c0ccccc0c0, 0xfcfcc0c0f0f00000, 0xfcfcc0c0f0f0c0c0, 0xfcfcc0c0fc000000, 0xfcfcc0c0fc00c000, 0xfcfcc0c0fcfc0000]))) (.leaf (certificateNat [0xf0f0c0c000000000, 0xf0f0c0c0c0c0c0c0, 0xf0f0c0c0f0f00000, 0xf0f0c0c0f0f0c0c0, 0xf800c000f800c000, 0xf8f0c0c0f8f0c0c0, 0xf8f80000f8f80000, 0xf8f88080f8f88080, 0xf8f8c0c000000000, 0xf8f8c0c0f0f0c0c0, 0xf8f8c0c0f8f8c0c0, 0xfc000000fc000000, 0xfc00c00000000000, 0xfc00c000a8008000, 0xfc00c000fc000000, 0xfc00c000fc00c000])))) 64)
def d18229657326799601856StateRows : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1ae0294b80d11948, 0x4465180529701a23, 0x3446346300a52e03, 0x94b80d06886014a0, 0x405297011971ac02, 0xc6a80014a01c2e35, 0xd0b8d600025c03e5, 0x5017171aa0294b80, 0xa501a2338358000a, 0x5014a5c068706b00, 0xf1ac0005280b8e0d, 0x231a19804b80d119, 0x345c8c6b00a52e0, 0x14a])) (.leaf (certificateNat [0x28a00052805ca075, 0x728154000b101717, 0x2e2e501280014971, 0x94068b8b94600020, 0x8052970171728c02, 0x2b00a52e0312e51, 0x5ca046014a5b42e5, 0xd0b9404c0294068, 0x9701a232e51c04b8, 0x5014a0344658a352, 0x728c0005280d12a3, 0x1f2e51805280d0e1, 0x2e3e5ca2809701a, 0x2]))) (.branch (.leaf (certificateNat [0x4c02940688ca036, 0x44651c04e80d1194, 0xc06874a3529d2e03, 0x94b80bd1946014a5, 0xa94b80d119426e02, 0xa280a52e03a4651, 0xd11946000294b806, 0x701a2328e0294d80, 0xa52df344651ab529, 0x6014a5c068504380, 0x80cc029cb80d0a08, 0x2e282180529700a0, 0x5c05c504300a501a, 0x14a])) (.leaf (certificateNat [0xce025c046503026, 0x32819a94b80d1194, 0x34588ca380a50172, 0x5c780d11947a52e0, 0x80529701a1b28d4a, 0xca380a51a0344651, 0xd11946014a0345c8, 0xd171628c0294070, 0xa501a23281d80528, 0x501620345c8ca300, 0x40ac0004068b9014, 0x232809805268b919, 0x5c05c8ca38080d17, 0x14a])))) (.branch (.branch (.leaf (certificateNat [0x1ec02a4b80d11946, 0x44651c0529700b94, 0xc06864a3529701db, 0x94b6ad11946014a5, 0x805280dda2328c02, 0x83809701cb44651, 0xd13946a52e034465, 0x701b2328c0294b80, 0xa532034465180529, 0x701565c0688ca300, 0x328d4a5c280d1194, 0x232849c04b8301a2, 0x740688c93529701a, 0x14a])) (.leaf (certificateNat [0x14a0294b80d0a0a6, 0xc2c518000a501714, 0xc038503300a52e01, 0x5280b8e146014a5, 0x4000a500e140ea00, 0x2a80016202e3851, 0x70a025000292e385, 0xd171c28c000405c, 0xa52e02e385180528, 0x6014a5b438502b00, 0x404c029406870a04, 0x233851c04b80d0e1, 0x343e70a3529701a, 0x12e]))) (.branch (.leaf (certificateNat [0x28a0294b808cb146, 0x2e5180009700f96, 0x4b805c8a80a52e2c, 0x528700b94500029, 0x8000971201728a00, 0x5280014a01c2e51, 0x5ca05500029402e5, 0x70b9404a0005238, 0xa50119c2e5180008, 0x6000201f385ca280, 0x728c0294b8070b94, 0x17282540009700f9, 0x59f2e502a80012e0, 0x2])) (.leaf (certificateNat [0xae025b446502826, 0x44651e94b80d1194, 0xc0688ca3529701e3, 0x8cb80d11947016a5, 0x80529701a1e28d4a, 0xca300a52e0304651, 0xd11947013e5c0688, 0x101a2328d4a5c07a, 0xa52e0344651c052a, 0x6014a034465023db, 0x404c02940688ca94, 0x232811c040688ca0, 0x440688ca3d29701a, 0xa52e]))))) (.branch (.branch (.branch (.leaf (certificateNat [0xac0294b80b918d6, 0x31a11805296d118d, 0x3446341300a501a2, 0x5c0688ca0d7012e0, 0x805280d119418d4a, 0x7380a53a0344635, 0xd11946a52e034465, 0x700b941cc0294e80, 0x9701a2b4651c0529, 0x6014a5c0488ca352, 0x328c0294b6899194, 0x2a4651805280d142, 0x3446507b809701a, 0xa52e])) (.leaf (certificateNat [0x28e029405c8cb946, 0x44651e94b80d119a, 0xc0688c8b52971603, 0x94b80b51946014a5, 0x80528701a2328c02, 0xa38097120344651, 0xa51946014a034467, 0xd119414c0294068, 0xa50119c2c5180528, 0x60101a233e70a300, 0x40ac029404670a06, 0x9c28098052688ce1, 0x5c06870a38080d11, 0x14a]))) (.branch (.leaf (certificateNat [0x8c0294b68504056, 0x41009805280d0a08, 0x34465043809701a1, 0x9cb80d11946a52e0, 0x80529700b9410c02, 0x4300a501a1c2821, 0x8cb947012e0343e5, 0x70119416c0294b80, 0x14a01c282d40529, 0x600025c03e505a80, 0x32ea02940465cb14, 0x253e5d0000a5012a, 0x1f2e58a28000020, 0x2])) (.leaf (certificateNat [0xec0294b80b8b146, 0xe465180529701194, 0xc05c80a280b12e02, 0x94b5c8ca05600025, 0x805280b919408c02, 0xca38097017232809, 0xd11946a52e0345c8, 0x701a2028a02c4b80, 0x9701a314651c0009, 0x6b34a5c0688ca3d2, 0x328c0294b80d1094, 0x232815c0529501a2, 0xa2328142300a52da, 0x149])))) (.branch (.branch (.leaf (certificateNat [0x10c0294e80d11947, 0x32e5180529d01a14, 0x403a5ca280a53a02, 0x4e807cb94500029, 0x40529d01a1728c00, 0x4a300014a02f2e51, 0x7ce945014a034467, 0xd01a1d28c0004068, 0x14a02f3a5140529, 0x6013a034467ca300, 0x328c0294e808ca06, 0x2f4651805280d17a, 0x73446502b00a53a0, 0x14a])) (.leaf (certificateNat [0x28c000405c7ce145, 0x33e51c05280b919c, 0x3446504b009701a2, 0x5c0467ca066012e0, 0x804068b919f28c02, 0x2b0097017233e51, 0x7ca046012da233e5, 0xd119f28e0203446, 0xa52e0344651e94b8, 0x6014a5c0648ca357, 0x40ce0294980d1194, 0x940c158052970119, 0x2328182300a52d1, 0x14a]))) (.branch (.leaf (certificateNat [0x28c000403e5ca045, 0xf2e51804b808cf97, 0xa32e502b00a52e01, 0x940465ca046014a5, 0xc04b808cb9404c02, 0x5b00a52e0342e51, 0xb8a0b5014a5c0685, 0xd0b9628c0005280, 0x14a0344a5d40528, 0x6014a5c06858a300, 0x728c0294b805ca06, 0x402e514052971e01, 0x9405c5ca300014a3, 0x2])) (.leaf (certificateNat [0x28d7294b80d11947, 0x3465180529701a22, 0xbf688ca300a52e03, 0x5c0688ca027014a5, 0xc04b80d119402c02, 0x529701a232809])))))) 53)
def d18229657326799601856States (i : Nat) := readStateRow d18229657326799601856WireWords d18229657326799601856StateRows 7 7 (fun _ => match dagTrace d18229657326799601856Mask d18229657326799601856Stock 8 d18229657326799601856Data i with | none => [] | some s => s.2.2) i
def d18229657326799601856Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xf87c3e1f0c00200, 0xc864220904804020, 0x2210])) (.leaf (certificateNat [0xb359acd66b359ac7, 0x1a8d367b399ccd66, 0x6a35]))) (.branch (.leaf (certificateNat [0x9d4ea75391c8e472, 0xd06793c9e0f0783b, 0x41a0])) (.leaf (certificateNat [0x4c25b2d96cae572b, 0xa85409fcfe7f3198, 0xa1d0])))) (.branch (.branch (.leaf (certificateNat [0x954aa5528944a24e, 0x8b2592c964b2552a, 0x2d16])) (.leaf (certificateNat [0xc05f6fb7dbedf4ef, 0xa050180c06030180, 0x81c0]))) (.branch (.leaf (certificateNat [0x28944a24fa7d3c9d, 0x150a853a9d4ea751, 0x582a])) (.leaf (certificateNat [0x5c2db6db65b2d96c, 0xef771b8dc6e170b8, 0xbdde]))))) (.branch (.branch (.branch (.leaf (certificateNat [0x1208c46231188a44, 0x89c4e25128944824, 0x2713])) (.leaf (certificateNat [0xb71b8db6b359aad5, 0x5daec763add6de6e, 0x773b]))) (.branch (.leaf (certificateNat [0xa1d0e8341a0d0683, 0x1349a4d2610e8743, 0x4ea7])) (.leaf (certificateNat [0xd56a954a9546a344, 0xabd5cadd6eb556aa, 0xaf57])))) (.branch (.branch (.leaf (certificateNat [0x9a8d46a341a0b65b, 0xe06e371b4da6b35, 0x389c])) (.leaf (certificateNat [0x4663318854261307, 0x643218fc7a3b1c8d, 0x95c8]))) (.branch (.leaf (certificateNat [0xad166b158ac160b0, 0x98cc6633158ac45a, 0x63b1])) (.leaf (certificateNat [0x63b0180c0602fb7d, 0x18ec7])))))) 9)
def d18229657326799601856Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x7078a0240410003f, 0x13a98852c4034131, 0x9bb0c96062442b1f, 0x9392f048b7a448a1, 0x2c27])) (.leaf (certificateNat [0x2a543629d3950b0, 0x2a57c52c5b0d8606, 0x6822c19960d861, 0x38985b4c0ae44b31, 0x8e31]))) (.branch (.leaf (certificateNat [0x530293e13172a2b0, 0x42bc515200accc5, 0x32a910644ab22005, 0x2e214c8fae674623, 0x6043])) (.leaf (certificateNat [0x2227a8984c400408, 0x58601d224c4ea615, 0xcd6b3a799a82c5e0, 0x3b5f1acdace6])))) (.branch (.branch (.leaf (certificateNat [0x7300624018c01290, 0x620aad0310812540, 0x80d9806170326016, 0x109807a283acc1c4, 0x185c])) (.leaf (certificateNat [0x3484124331810254, 0x19300c53c4020088, 0x2d221350e9a244d0, 0xdb30755615486b14, 0xd268]))) (.leaf (certificateNat [0x97c4333a21610a92, 0x43f271e820f0908, 0xac11d20088f02009, 0x41b62093906b0814, 0x8b60])))) (.branch (.branch (.branch (.leaf (certificateNat [0x55bf72c7ad61c8a3, 0x63dcb0ec98292bb4, 0xff436f6da7b4cfba, 0xfa3e3c1d7dee7ea6, 0xf67c])) (.leaf (certificateNat [0xd22070800811792c, 0x494e244f1137c744, 0x603e2d19b7eb0a3, 0x62a11f46184d87c3, 0xc672]))) (.leaf (certificateNat [0xa100302195b0c89c, 0x6c34ac1a0e8ce445, 0xa371116c400e086b, 0x30a197d0a687d6f3, 0x7058]))) (.branch (.branch (.leaf (certificateNat [0xd489ca18dd0a7e74, 0x7c1db0501607c923, 0x1b240d198669041, 0x1a180e92070cc333, 0x3866])) (.leaf (certificateNat [0xe3a43989ccc2a044, 0x4ed5a4a75227e89b, 0xc5bb377d61a89ecd, 0x733339581c724e07, 0xe79c]))) (.leaf (certificateNat [0xb2b4d15558893220, 0x3a46989a8c2cc608, 0x4f3e26d9b3ab09c, 0x34a71a138d69c673, 0xb04]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x433e198e48b72257, 0x3e971ef84ebbc74c, 0x3cfa1a5d0a847f30, 0xeba4f3d258e91ae4, 0xe24f])) (.leaf (certificateNat [0xb669dae6dd616874, 0x7c5b36ad5b35ece9, 0x6309823d20dc60b8, 0x39181c138de9cb06, 0xbb8a]))) (.leaf (certificateNat [0x45836249a922cc90, 0x7c39339c59adacc7, 0xc2e8416d98b49075, 0x30b317820bc845f6, 0x6324]))) (.branch (.branch (.leaf (certificateNat [0x56c122708ca84100, 0x5c14930a0504d202, 0x417b10b65857002a, 0x1a8c8c8626220160, 0x3c22])) (.leaf (certificateNat [0x360532129521acf8, 0x2a3d8c2a1994e90d, 0xa6cb03623152c085, 0x10237659b908862, 0x1110]))) (.leaf (certificateNat [0xc084745241b11acc, 0x3c310c23d991ed88, 0x84b4b255c9289093, 0x850219460c830631, 0x9808])))) (.branch (.branch (.branch (.leaf (certificateNat [0x819028c410400408, 0x42819e444e81c440, 0x8082483d2216860a, 0x32404df01ac1125, 0x766])) (.leaf (certificateNat [0x814a70803c10fc30, 0x2a6511324651631c, 0x8611d210ad20557f, 0x673e32da36ac1cd5, 0x8030]))) (.leaf (certificateNat [0x6c37b61a138d6d8, 0x12bb8802010d2d87, 0xec39d1f4ccf84421, 0xbfa41ed0cf285353, 0x8448]))) (.branch (.branch (.leaf (certificateNat [0x360179e0e9086c54, 0x18242e1189888cc4, 0x2020800810952047, 0x27244c512a0744d2, 0x4f49])) (.leaf (certificateNat [0x210760480811d2dc, 0x3a44189d0c2a2441, 0x676be2e19bbeb0bf, 0x79453c611aad8ac6, 0xf390]))) (.leaf (certificateNat [0x3223d8ca88634020, 0x4954a4691215674a, 0x450a42b5f158b0aa, 0xd39d2948942200c0, 0xa64a])))))) 17)
def d18229657326799601856Links := directLinks d18229657326799601856Offsets d18229657326799601856Edges 9
def d18229657326799601856Sample : Nat × Nat := ((certificateNat [0x580c160703c0c07, 0xc2a170985c281609, 0x81d0a874341b0986, 0x70e078341e070783, 0x98cc4c2e070b84c2, 0xd86436130d864330, 0x6a3d1d0ec6a371a0, 0x71e0f8743e1e0f4, 0x1301c2a070981c1c, 0x8582616070580c0f, 0x84c160e05834160a, 0x4170305c68161905, 0xb0906c6a170a05c2, 0xe0746a1d0a074741, 0x78281e090780c1e1, 0x261f0707c781e1d0, 0x270e07c341f0a87c, 0x1d0b80c2e1a89c0c, 0xcc4c2f070bc782e, 0x80c361d0cc6a3309, 0x4361a8d82836090d, 0x70a8dc26371e0d87, 0x98ec6837190dc4c3, 0xf42a3d190ec343b0, 0x343e070f8683d0e0, 0x3e190f84c3e0e0f8, 0x1e0fc743f1a8fc68]), 96)
def d18229657326799601856Tags := dagTraceTags d18229657326799601856Mask 96 (dagTagBases d18229657326799601856Stock (certificateNat [0x3f83fe01f3c647e3, 0xfcfff9ffe07ff03e, 0xff8ffffffffc7fff, 0xffff9fffff79fe7f, 0xf81bf82fff1ffc7, 0xfffe0007cfffe001, 0xffffffe0ffe3ffc, 0xfffc000fffffff8, 0xfffffffff0000000]) (certificateNat [0x2301100c614202e0, 0xb49fd9af20123210, 0x4d8ed4eed5ac66d7, 0x7ad79b6bdb69ee57, 0x1e80bd02b6f16b57, 0xc3a40c238ce24032, 0xaf7bfdbc6ff637f8, 0x8ffd4000fb7fbfb9, 0xfc49ce35a06351c0]) 96) 8 d18229657326799601856Data
def d18229657326799601856CutsFor (i : Nat) := d18229657326799601856Cuts
theorem d18229657326799601856CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d18229657326799601856CutsFor i) : x ∈ d18229657326799601856Cuts := by
  exact hx
def d18229657326799601856Check (i : Nat) := dagCheckNode d18229657326799601856Mask d18229657326799601856Goal d18229657326799601856Chart (dagKnownCloses d18229657326799601856Goal (d18229657326799601856CutsFor i)) 247 d18229657326799601856States noMoves d18229657326799601856Links d18229657326799601856Sample d18229657326799601856Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Autos : DagMovesOK d18229657326799601856Mask d18229657326799601856Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Roots : dagCheckRoots d18229657326799601856Mask d18229657326799601856Goal d18229657326799601856Chart (dagKnownCloses d18229657326799601856Goal d18229657326799601856Cuts) d18229657326799601856Witnesses (dagRef 247 d18229657326799601856States noMoves d18229657326799601856Links 0) d18229657326799601856Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block0 : treeBlock 0 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block13 : treeBlock 13 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block26 : treeBlock 26 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block39 : treeBlock 39 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block52 : treeBlock 52 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block65 : treeBlock 65 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block78 : treeBlock 78 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block91 : treeBlock 91 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block104 : treeBlock 104 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block117 : treeBlock 117 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block130 : treeBlock 130 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block143 : treeBlock 143 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block156 : treeBlock 156 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block169 : treeBlock 169 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block182 : treeBlock 182 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block195 : treeBlock 195 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block208 : treeBlock 208 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block221 : treeBlock 221 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Block234 : treeBlock 234 13 d18229657326799601856Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d18229657326799601856Blocks : treeBlock 0 247 d18229657326799601856Check = true := (@treeBlock_merge 0 117 130 d18229657326799601856Check (@treeBlock_merge 0 52 65 d18229657326799601856Check (@treeBlock_merge 0 26 26 d18229657326799601856Check (@treeBlock_merge 0 13 13 d18229657326799601856Check d18229657326799601856Block0 d18229657326799601856Block13) (@treeBlock_merge 26 13 13 d18229657326799601856Check d18229657326799601856Block26 d18229657326799601856Block39)) (@treeBlock_merge 52 26 39 d18229657326799601856Check (@treeBlock_merge 52 13 13 d18229657326799601856Check d18229657326799601856Block52 d18229657326799601856Block65) (@treeBlock_merge 78 13 26 d18229657326799601856Check d18229657326799601856Block78 (@treeBlock_merge 91 13 13 d18229657326799601856Check d18229657326799601856Block91 d18229657326799601856Block104)))) (@treeBlock_merge 117 65 65 d18229657326799601856Check (@treeBlock_merge 117 26 39 d18229657326799601856Check (@treeBlock_merge 117 13 13 d18229657326799601856Check d18229657326799601856Block117 d18229657326799601856Block130) (@treeBlock_merge 143 13 26 d18229657326799601856Check d18229657326799601856Block143 (@treeBlock_merge 156 13 13 d18229657326799601856Check d18229657326799601856Block156 d18229657326799601856Block169))) (@treeBlock_merge 182 26 39 d18229657326799601856Check (@treeBlock_merge 182 13 13 d18229657326799601856Check d18229657326799601856Block182 d18229657326799601856Block195) (@treeBlock_merge 208 13 26 d18229657326799601856Check d18229657326799601856Block208 (@treeBlock_merge 221 13 13 d18229657326799601856Check d18229657326799601856Block221 d18229657326799601856Block234)))))
def d18229657326799601856Known : Known d18229657326799601856Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18229657326799601856Bound : Lower d18229657326799601856Mask d18229657326799601856Stock d18229657326799601856Goal 9 := by
  apply lowerDag _ _ _ _ d18229657326799601856Autos _ _ _ d18229657326799601856Known _ d18229657326799601856Roots d18229657326799601856Blocks d18229657326799601856CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d18229657326799601856Stock; decide +kernel
  · decide +kernel
  · simp only [d18229657326799601856Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d18422818335611355050Mask : Nat := 0xffaaffaaffaaffaa
def d18422818335611355050Goal : Nat := 0xea88e888ea80a080
def d18422818335611355050Stock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0a0f0a0f0a0f0a0, 0xff00ff00ff00ff00, 0xffaa0000ffaa0000, 0xffaaffaa00000000]
def d18422818335611355050Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 13, 12), (0xcc88cc88cc88cc88, 7, 5), (0xf0a0f0a0f0a0f0a0, 7, 3), (0xff00ff00ff00ff00, 13, 5), (0xffaa0000ffaa0000, 25, 9), (0xffaaffaa00000000, 35, 3)]
def d18422818335611355050Fact : (Nat × List Nat × Nat × Nat) := (d18422818335611355050Mask, d18422818335611355050Stock, 9, d18422818335611355050Goal)
def d18422818335611355050Cuts : List (Nat × List Nat × Nat × Nat) := []
def d18422818335611355050Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 25, 35, 46, 15, 23, 27, 29, 30, 31, 39, 11, 14, 19, 41, 53, 58, 60, 1, 3, 5, 8, 9], rfl⟩
def d18422818335611355050Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1020041002b701, 0x831d0148808c1031, 0x82429f010b0074e, 0x84c3908020f0c420, 0x3000])) (.leaf (certificateNat [0xfc1b6e096802a380, 0xac21a5804fc016, 0x5b9e296312f8023d, 0x3e6384c02f88c75c]))) (.leaf (certificateNat [0xa012200466831402, 0xa395d1a400237448, 0xa400d380278012d, 0xcb01dc80cd8054e0, 0x43a7]))) (.branch (.leaf (certificateNat [0x8029d0119a064402, 0x102004944af8065, 0x3110158208550310, 0xbe02560109d073a0, 0x2597])) (.leaf (certificateNat [0x801a7408e8024460, 0x98d988acaf8045, 0x5b9008f002676872, 0xb60052edb180149b, 0x67b7])))) (.branch (.branch (.leaf (certificateNat [0x389c501198069002, 0x824000d3802b8011, 0x1150045633150530, 0x9247a4008d8034e0, 0x400])) (.leaf (certificateNat [0xb054a70028b50, 0x2b1411880289021, 0x4a2005ca0eb0063a, 0xb10091002c35c7c0, 0x63af]))) (.branch (.leaf (certificateNat [0xc009fcc8f662e401, 0x1bc8005766ab7346, 0x21d00c8804b90110, 0x884f9f00cb0054e8, 0x8000])) (.leaf (certificateNat [0xa39c2005a6e2d001, 0xbbbe00d60047d013, 0xa75e9c804b8013a, 0xa7df9f006dd023a0, 0x9200]))))) 17) (packedAt (.leaf 0x0) 1) 8 0 1
def d18422818335611355050WireWords : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xcc88cc88, 0xffaaffaa, 0xff000000ff00, 0xffaa0000ffaa, 0xaa00aa00aa00aa, 0xaaffaa00aaffaa, 0xf0a0f0a0f0a0f0a, 0x3322332233223322, 0x33223322ffaaffaa, 0x5500550055005500, 0x55aa55aa55aa55aa, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaa88aa88aa88aa88, 0xaaa0aaa0aaa0aaa0])) (.leaf (certificateNat [0xffaaaaaaffaaaaaa, 0xffaacc8800000000, 0xffaacc88ffaa0000, 0xffaacc88ffaacc88, 0xffaaf0a0ffaa0000, 0xffaaf0a0ffaaf0a0, 0xffaaff00ffaaff00, 0xffaaffaa00000000, 0xffaaffaa33223322, 0xffaaffaaa0a0a0a0, 0xffaaffaaaaaaaaaa, 0xffaaffaacc88cc88, 0xffaaffaaf0a00000, 0xffaaffaaf0a0f0a0, 0xffaaffaaff000000, 0xffaaffaaff00ff00]))) (.leaf (certificateNat [0xeeaaeeaaeeaaeeaa, 0xf000f000f000f000, 0xf080f080f080f080, 0xf0a00000f0a00000, 0xf0a0f0a000000000, 0xf0a0f0a0f0a0f0a0, 0xfa00fa00fa00fa00, 0xfaaa0000faaa0000, 0xfaaafaaa00000000, 0xfaaafaaafaaafaaa, 0xfca8fca800000000, 0xfca8fca8fca8fca8, 0xff000000ff000000, 0xff00a000ff00a000, 0xff00aa00ff00aa00, 0xff00f000ff00f000]))) (.branch (.branch (.leaf (certificateNat [0xaaaa0000aaaa0000, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa00000000, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaaaaaa, 0xc080c080c080c080, 0xc888c888c888c888, 0xcc00cc00cc00cc00, 0xcc880000cc880000, 0xcc88cc8800000000, 0xcc88cc88c080c080, 0xcc88cc88cc88cc88, 0xe0a0e0a0e0a0e0a0, 0xee00ee00ee00ee00, 0xeeaa0000eeaa0000, 0xeeaaeeaa00000000])) (.leaf 0xffaaffaaffaa0000)) (.leaf (certificateNat [0xff00ff0000000000, 0xff00ff00aa00aa00, 0xff00ff00ff00ff00, 0xff80ff80ff80ff80, 0xff880000ff880000, 0xff88cc88ff000000, 0xff88ff8800000000, 0xff88ff88ff00ff00, 0xff88ff88ff88ff88, 0xffa00000ffa00000, 0xffa0ffa0ffa0ffa0, 0xffaa000000000000, 0xffaa0000ff000000, 0xffaa0000ffaa0000, 0xffaa00aaffaa00aa, 0xffaaa0a0ffaaa0a0])))) 64)
def d18422818335611355050StateRows : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x14e0243e6698e158, 0x6385580487ccd31c, 0x334c28430090f99a, 0xf334c70d0a60121f, 0x80487ccce0a0ec01, 0x530090f931c1415, 0x70504601219ad4c7, 0x698e0a04c024334c, 0x7ccd31c2a29c03e6, 0x70121f2638385348, 0xe18d21f334c70a8c, 0x213855c0487c98e0, 0xf333a70ab487ccd3, 0x121])) (.leaf (certificateNat [0x24d223be6698e157, 0x63855c0487ccd31c, 0x334c70abc87ccd8a, 0x43e6698e146a121f, 0xc0487acd31c2ac02, 0x41b0090cd31c2a11, 0x54202601219a6385, 0x698e1508e019a638, 0x7cf19a63855e43e6, 0x7a321f334c70abc8, 0x502c01f334c70a82, 0x1c2a09c03e6698e1, 0x487ccd3]))) (.leaf (certificateNat [0x2ae01f334c68a886, 0x63855a43e6698e16, 0xa63458ab0090f9a2, 0xf335898e15700f99, 0xc03e66ad31c2ad21, 0xabc87ccd31c3055, 0x98e0f690f9cb34c7, 0xb531c1ea0243e66, 0x90f99a3385580009, 0x6000242d4670aa80, 0xc2ac024395a98e15, 0xa6385580486acd31, 0x9a63864ab807cdd9, 0x90f9]))) (.branch (.leaf (certificateNat [0x1cc0243e4c547086, 0x51c1d803e4c70d15, 0x1c2a38230090f8e1, 0xf263854702601213, 0x80487ccd31c1ce01, 0x8430090f99a6382d, 0x70c0e60121f334c3, 0x698e1a1cc0243e4c, 0x90f999c1c1d803e6, 0x60121f2638382b00, 0xe08c024335a98e0e, 0x1c1c0980486698e0, 0x9a6385473807ccd3, 0x90f9])) (.leaf (certificateNat [0xac0243e6670a877, 0xc2a1d80487c70a87, 0x9c2a1c230090cd69, 0xf333854382601219, 0xe43e6698e150ee01, 0xab487ccd3223855, 0x98e15701216a6447, 0xccd31c20d21f3b66, 0x90e99a6385580487, 0x690f99a64870ab80, 0xc2ae026be6698e15, 0x263855a4467ccd31, 0x9a64a70ab8090f98, 0x90f9])))) (.branch (.branch (.leaf (certificateNat [0x2ac0243e4c78e156, 0x385580486698f9c, 0xa638546b807ccd32, 0x4406698e15690f99, 0x800090b931c2aa02, 0x46b0094f99a63855, 0x68a8d690f999c2c5, 0x6a931c2aef99a638, 0x90f99a62e55a43e6, 0x60121f274c70ab00, 0xc2ac024335098e15, 0x1c2a39c03e66a531, 0xf2638545b0090f93, 0x121])) (.leaf (certificateNat [0x2ad2223e6698e157, 0xc3455c0427ccd31c, 0xa638544b007ccd31, 0xf384c70d15600f99, 0x800086e131c2aa01, 0x43b0086cd31c3455, 0x68a85600f999c345, 0xa98e1a2ac01f2638, 0xd99a6385540335, 0x700cd31c34542300, 0xc2ad21f334c70d15, 0xa6385580487ce131, 0xf334c70ab80910d9, 0x9921]))) (.branch (.leaf (certificateNat [0x22e0242d4c70a8e6, 0x63855e43e6698e15, 0x2f4c70ab4882f99a, 0xf334c70a9370121f, 0xa5c87ccd31c2af21, 0x4438090f99263855, 0x98a8860121f334c5, 0xccca880ec024be66, 0x90f9315101580487, 0x601219ad4c544300, 0x804c024334c54404, 0x1c2a21c03e6698a8, 0xf334c70ab487ccd3, 0x125])) (.leaf (certificateNat [0x2ae024456698e156, 0x63655a7487ccd31c, 0x2638542b8090f99a, 0x43f4c70a8560121f, 0x80484c70a8508c02, 0x42b807c98e150a09, 0x98e15690f99a6385, 0xa98e150ac0243f66, 0x90cd6a63855c0485, 0x601219a638543300, 0x504c027b35a98e15, 0xa63855c0335a98e1, 0xf334c70ab487ccd6, 0x13d]))))) 53)
def d18422818335611355050States (i : Nat) := readStateRow d18422818335611355050WireWords d18422818335611355050StateRows 7 7 (fun _ => match dagTrace d18422818335611355050Mask d18422818335611355050Stock 8 d18422818335611355050Data i with | none => [] | some s => s.2.2) i
def d18422818335611355050Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x36363636362e0100, 0x3838373736363636])) (.leaf (certificateNat [0xb2b2b2b0b0b0afaf, 0xc6c6bcbcbcbcbcbc]))) (.leaf (certificateNat [0x6969686868656565, 0x7373717170706f6a]))) (.branch (.leaf (certificateNat [0x564d4d4d4d4d4d4d, 0x5656565656565656])) (.leaf (certificateNat [0x9090909090908686, 0x9594949393939191])))) (.branch (.branch (.branch (.leaf (certificateNat [0x4141403c3c3c3c3c, 0x4545454545414141])) (.leaf 0xc6)) (.leaf (certificateNat [0x8282818174747373, 0x8686848484838383]))) (.branch (.leaf (certificateNat [0x5958585857575756, 0x6363636363636359])) (.leaf (certificateNat [0x9f9f9f9797969695, 0xaeaeaeaea2a2a29f]))))) 8)
def d18422818335611355050Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc07850240410003f, 0x139f084dc401c130, 0x2220dd0466322b13, 0x929287892ca45602, 0x2f25])) (.leaf (certificateNat [0xa442aa215588b6f8, 0x10010217988ba885, 0xa1515888aa724405, 0x2bb358d60c49d613, 0x647c]))) (.branch (.leaf (certificateNat [0xc6c0da7068a82a9c, 0x19058807c103b201, 0x691ac088e840440d, 0x13880981048f8216, 0x2a22])) (.leaf (certificateNat [0x65817218910ac874, 0x221f0fae57])))) (.branch (.branch (.leaf (certificateNat [0x2609aaecd16f12b1, 0x69b7b3d7d8eb8c35, 0x5c539e0dbf04db71, 0x102239f318f88b7, 0x310])) (.leaf (certificateNat [0xb1003821e5c8f0b8, 0x3d181e5ece8c4443, 0xbcac19d2298892c, 0x3fc91f5f0f8dd596, 0x815a]))) (.leaf (certificateNat [0xf801ebe0e17278b0, 0x8a212205c9281143, 0x8241e0a0f08b2043, 0x274b135c898d84a4, 0x494e])))) (.branch (.branch (.branch (.leaf (certificateNat [0x833b318d1cb68c57, 0x3f989eddceae6746, 0xbb5a4d41169e8732, 0x4028df93ef49d6d4, 0x8658])) (.leaf (certificateNat [0xc8c35391a4f0cee4, 0x439421c1a0dcd86, 0xeb09d0e8880c2002, 0x3b3e1619aeab0743, 0x2b42]))) (.leaf (certificateNat [0xd5816274ace85055, 0x6c18390b9f052c12, 0x20188008106d2033, 0x9d1d09cac4055392, 0x3b4e]))) (.branch (.branch (.leaf (certificateNat [0x85803a7418e80a44, 0x4205a1025f008c10, 0xa08b3041201e600d, 0x8b40051702e61128, 0x188a])) (.leaf (certificateNat [0x81001022165908fc, 0x42c39e98ce878440, 0xc2db35d5605a8623, 0x4689824400408887, 0x3d22]))) (.leaf (certificateNat [0x19c25a4124f0969c, 0x25a01114c4008085, 0xd109e55ce8866218, 0xab3156160a889293, 0x5972]))))) 17)
def d18422818335611355050Links := directLinks d18422818335611355050Offsets d18422818335611355050Edges 9
def d18422818335611355050Sample : Nat × Nat := ((certificateNat [0x8340a0d0281c0607, 0xc1c0f0583c180d04, 0x219048642a170985, 0xb0986c161b0c0642, 0x7078381d0a874341, 0x8c06230e078341e0, 0x522b058ac4a27108, 0x2d148b44a2d150ac, 0x160b8542e070b858, 0x8e46a37188cc2633, 0x4743b1c0e4623914, 0x83e1d0f8783d1a8f, 0x70701c16070081c7, 0x8344a070a81c260, 0x341c0d05834100d0, 0x520d12834380d0a8, 0xf0283c060f16034, 0x185c180f0503c12, 0x8646a170885c0a17, 0x4261905864101900, 0x2190e06434190a86, 0xb0186c7019188645, 0xc06c221b0506c121, 0x74121d02874741b0, 0x6a1d0c074221d060, 0x1e06078141e1e074, 0x587c781e1d07830]), 96)
def d18422818335611355050Tags := dagTraceTags d18422818335611355050Mask 96 (dagTagBases d18422818335611355050Stock (certificateNat [0xfffff9ff1ff1ffff, 0xe3fe71e383ffffff, 0xfc07e007fc01fe47, 0xffffff84fc4f81ff, 0xff8ffe7cfff80007, 0xfffffff87ffe07f8, 0x800007ff000fff80, 0xfff00000ffffffff, 0x7ff]) (certificateNat [0x9dabd89f0df0b7af, 0x629670e181596cef, 0xa404a160a4187241, 0x4af1a584b44b8156, 0xfb8f5a784b280285, 0xfeb6d730735c3768, 0x60c7f7000ded80, 0xdf60000073c71bc6, 0x63041c04038107fe]) 96) 8 d18422818335611355050Data
def d18422818335611355050CutsFor (i : Nat) := d18422818335611355050Cuts
theorem d18422818335611355050CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ d18422818335611355050CutsFor i) : x ∈ d18422818335611355050Cuts := by
  exact hx
def d18422818335611355050Check (i : Nat) := dagCheckNode d18422818335611355050Mask d18422818335611355050Goal d18422818335611355050Chart (dagKnownCloses d18422818335611355050Goal (d18422818335611355050CutsFor i)) 143 d18422818335611355050States noMoves d18422818335611355050Links d18422818335611355050Sample d18422818335611355050Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Autos : DagMovesOK d18422818335611355050Mask d18422818335611355050Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Roots : dagCheckRoots d18422818335611355050Mask d18422818335611355050Goal d18422818335611355050Chart (dagKnownCloses d18422818335611355050Goal d18422818335611355050Cuts) d18422818335611355050Witnesses (dagRef 143 d18422818335611355050States noMoves d18422818335611355050Links 0) d18422818335611355050Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block0 : treeBlock 0 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block13 : treeBlock 13 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block26 : treeBlock 26 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block39 : treeBlock 39 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block52 : treeBlock 52 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block65 : treeBlock 65 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block78 : treeBlock 78 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block91 : treeBlock 91 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block104 : treeBlock 104 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block117 : treeBlock 117 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Block130 : treeBlock 130 13 d18422818335611355050Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d18422818335611355050Blocks : treeBlock 0 143 d18422818335611355050Check = true := (@treeBlock_merge 0 65 78 d18422818335611355050Check (@treeBlock_merge 0 26 39 d18422818335611355050Check (@treeBlock_merge 0 13 13 d18422818335611355050Check d18422818335611355050Block0 d18422818335611355050Block13) (@treeBlock_merge 26 13 26 d18422818335611355050Check d18422818335611355050Block26 (@treeBlock_merge 39 13 13 d18422818335611355050Check d18422818335611355050Block39 d18422818335611355050Block52))) (@treeBlock_merge 65 39 39 d18422818335611355050Check (@treeBlock_merge 65 13 26 d18422818335611355050Check d18422818335611355050Block65 (@treeBlock_merge 78 13 13 d18422818335611355050Check d18422818335611355050Block78 d18422818335611355050Block91)) (@treeBlock_merge 104 13 26 d18422818335611355050Check d18422818335611355050Block104 (@treeBlock_merge 117 13 13 d18422818335611355050Check d18422818335611355050Block117 d18422818335611355050Block130))))
def d18422818335611355050Known : Known d18422818335611355050Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d18422818335611355050Bound : Lower d18422818335611355050Mask d18422818335611355050Stock d18422818335611355050Goal 9 := by
  apply lowerDag _ _ _ _ d18422818335611355050Autos _ _ _ d18422818335611355050Known _ d18422818335611355050Roots d18422818335611355050Blocks d18422818335611355050CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d18422818335611355050Stock; decide +kernel
  · decide +kernel
  · simp only [d18422818335611355050Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def rootMask : Nat := 0xffffffffffffffff
def rootGoal : Nat := 0xeac8e888eac0a080
def rootStock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rootWitnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 7, 6), (0xcccccccccccccccc, 7, 5), (0xf0f0f0f0f0f0f0f0, 7, 3), (0xff00ff00ff00ff00, 13, 5), (0xffff0000ffff0000, 22, 6), (0xffffffff00000000, 35, 3)]
def rootFact : (Nat × List Nat × Nat × Nat) := (rootMask, rootStock, 11, rootGoal)
def rootCuts : List (Nat × List Nat × Nat × Nat) := [d14757395258967641292Fact, d18446744069414584320Fact, d18374966859414961920Fact, d281470681808895Fact, d16782920098433788136Fact, d6872316419617283935Fact, d18229657326799601856Fact, d18422818335611355050Fact]
def rootChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 22, 25, 35, 46, 15, 23, 27, 29, 30, 31, 11, 14, 19, 38, 41, 53, 58, 60, 0, 1, 2, 3], rfl⟩
def rootDataPart0 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xd00824041002b701, 0x29d0118c0686025, 0x1128041e10f80658, 0x3f81574087a03270, 0x4303])) (.leaf (certificateNat [0x8024800452042501, 0x9d536980cf8055, 0x927d462802280212, 0x1600646a858016da, 0x582b]))) (.branch (.leaf (certificateNat [0x8ffd300d6802f801, 0xbaffd2802e7ff5, 0x9e005f1ff2fff90, 0xbe7fe980879037c0, 0x3c00])) (.leaf (certificateNat [0x7009d058ce2af804, 0x2928104c0612020, 0xf9d479f00eba0627, 0x2d405bc4330016d8, 0x6081])))) (.branch (.branch (.leaf (certificateNat [0x40098eee9808f803, 0x10a005277d74021, 0x10a0059f8514011a, 0x8a8084c0315c51a0, 0x1901])) (.leaf (certificateNat [0x5010200496314c05, 0x32c0151208fe031, 0x1244049e414c077c, 0x3e00960032c036d0, 0x9703]))) (.leaf (certificateNat [0x682988108806c102, 0x85ac021b20e74066, 0x79583a280508012a, 0xc544924224410848, 0x3a09])))) (.branch (.branch (.branch (.leaf (certificateNat [0x702be005c8068502, 0xffd30216802f8069, 0xd300d6004290149, 0x910085202cfff260, 0x6901])) (.leaf (certificateNat [0x98103c04e9894c0a, 0x830ac15700227030, 0x52dc2598027f073d, 0x2c435f002b00b5d8, 0x7387]))) (.leaf (certificateNat [0xa02c54124002cd02, 0xbe021600ed9063, 0x54300616514c0a08, 0x5300d60047401221, 0x3197]))) (.branch (.branch (.leaf (certificateNat [0x601b90092002ff12, 0x91004402f80049, 0xa70164006d8024e, 0x27825f006b0023a0, 0x6c05])) (.leaf (certificateNat [0xcbd294002e748, 0xa7d30089202f84c5, 0x9b400676a248017c, 0x2004f20267ffa62, 0x5d01]))) (.leaf (certificateNat [0x6073e03560189e0b, 0xd5d00890022117a, 0x20800e2802110143, 0x3100820030a05630, 0x3a04])))))
def rootDataPart1 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa00880082202337f, 0xc501a140a86048, 0x2a7810e806650222, 0x9d03a2c1af806580, 0x4f07])) (.leaf (certificateNat [0x78292c10c0021302, 0x84cb00dc80490012, 0x6adc3198027f0a3d, 0x2c004e81f14015d8, 0x7c01]))) (.leaf (certificateNat [0x9b85302df014b009, 0xba0a0059ee434014, 0x240008f80226018a, 0xa5c1c880cd801150, 0x6000]))) (.branch (.branch (.leaf (certificateNat [0x2010c80498067801, 0x336414e808cd032, 0x6ae008f8024d0a58, 0x9f44228045401270, 0x5c00])) (.leaf (certificateNat [0xc043981d600cdc01, 0xba0053e5f4c097, 0x1a44090a02a23272, 0xbe01a5c0af801720, 0x5a00]))) (.leaf (certificateNat [0xa04adc20fe0e7b06, 0x869d431f004b0013, 0xac041b61ea30e4f, 0x3e051ce26b1127c0, 0x228b])))) (.branch (.branch (.branch (.leaf (certificateNat [0xd062c02db2147409, 0x2031005767d4c0d9, 0x24240d74044a017f, 0x2c01ce80d1505220, 0x7c04])) (.leaf (certificateNat [0x849d021740e7a06, 0x86be0325a16b00a9, 0x2a5004ae4621229c, 0x4b409700249012d1, 0x2202]))) (.leaf (certificateNat [0xc809114b300ad802, 0x829d0117206b5023, 0x4be021600ed9064e, 0x3f0048abb4c0a9d0, 0x8001]))) (.branch (.branch (.leaf (certificateNat [0x3073e0096002e40b, 0x93e045f0032c0f7, 0x1160061736b401a6, 0x9128300092c03720, 0x4e00])) (.leaf (certificateNat [0xf8753019f00b2e04, 0x23640d9a04c1013, 0xb5301e740cf80558, 0x1ec0c96042701580, 0x5b82]))) (.leaf (certificateNat [0x8044841cc8029e05, 0x863e02cfa032d095, 0x112404e938dc019c, 0x53015f008b0033d0, 0x3ad1])))))
def rootDataPart2 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2064882dc8026109, 0xbe03e5c1cf8017, 0x113804f6914c115a, 0xa0062a084403628, 0x3a03])) (.leaf (certificateNat [0x80084404f806b401, 0x3310050c0820034, 0x52c024e810620763, 0xc000970027d0e7c0, 0x3f08]))) (.branch (.leaf (certificateNat [0x683110161208c103, 0x5364253a1074076, 0xc530367418f80b58, 0x938081002fe395d9, 0x5d01])) (.leaf (certificateNat [0x900bf84698070801, 0x80b9ffe982884010, 0x23640d9a04c1013e, 0xb04096a0295067c0, 0x6c81])))) (.branch (.branch (.leaf (certificateNat [0xc7e22008f8032ff9, 0xffd300c4a040d017, 0x12e00677fe0c017c, 0x820041fff4cff620, 0x1280])) (.leaf (certificateNat [0xa01964089a02db57, 0x80ac175f00ade043, 0x2adc10f6064b0213, 0x928084c02b1637c0, 0x3d01]))) (.leaf (certificateNat [0xc03ac01a340a4404, 0x8103404e8bb4c087, 0x1be0165a08b00308, 0xe000c20040c013ab, 0x4fb3])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3ffd3019fc0a7a04, 0xffbe3fd2a047d017, 0x19e8089402260104, 0xa1818620afe045d0, 0x3a03])) (.leaf (certificateNat [0xd82b6004fe062b02, 0xffbe421f00f20015, 0x224004fc042a0158, 0x34006740d1401810, 0xa604]))) (.leaf (certificateNat [0x1a7809a2036804, 0x85c80293c136a089, 0x142004ae32a00172, 0x450167004cc01860, 0x9603]))) (.branch (.branch (.leaf (certificateNat [0x790a4c81c8047801, 0x92be009600274226, 0x4a8ca0c8029f263a, 0xac4b1f002b02a6d9, 0x7396])) (.leaf (certificateNat [0xa808a4059ffe3101, 0x11d005380674022, 0x4ac0213c0e9d0658, 0xcc35c8022b0b7c0, 0x2207]))) (.leaf (certificateNat [0x11e0048a1ef805, 0x1ae004920265125, 0xcbe019600a9e043a, 0x8d0085202931a338, 0x4a01])))))
def rootDataPart3 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc103ac7d1002e71d, 0x1044058788f9217, 0x31d0158c085a0310, 0x3e0265a10b007908, 0x9c85])) (.leaf (certificateNat [0xdc353035f018b00b, 0xb380a000279012, 0x4430082202c2058c, 0x2482e40051401870, 0x3a06]))) (.leaf (certificateNat [0x85813006475c5802, 0xda5300df004ba015, 0x133405d56c880173, 0x530167408b0036c8, 0x975e]))) (.branch (.branch (.leaf (certificateNat [0x6809d1d69814f809, 0x2be011600611020, 0xf040081802757ba6, 0xa8e0640024c014fb, 0x5a00])) (.leaf (certificateNat [0xc052c02644112107, 0x87e0004561b4c0b7, 0x1898082402441019, 0xa8419fc0aba043c8, 0x3c00]))) (.leaf (certificateNat [0x383ac419f002b004, 0x113804ea98f8087, 0x33e0165c08e6035d, 0x99408b2029f53a60, 0xa601])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc00be09160472222, 0x124004b6fd4c263, 0xa1a0f00092c0372, 0x910121406c6022d0, 0x4882])) (.leaf (certificateNat [0xc01b30098002a35a, 0xb096005b6bf8c049, 0x21d00dc8024d0190, 0xac1a2980cf805930, 0x1480]))) (.leaf (certificateNat [0x601be008ca029d90, 0x1b6009f802a394a, 0x19d008ca02d9989c, 0xd3019f00b2e04910, 0x6dcf]))) (.branch (.branch (.leaf (certificateNat [0xa84be00960027406, 0x86a8c30c8029f0a3, 0x8ac441f002b00e6d, 0x934053dbef812738, 0x9000])) (.leaf (certificateNat [0x283d30165c08b003, 0x22780d0a0479013, 0xcbc3a980d2e0558, 0x95404f8034c10980, 0x51ff]))) (.leaf (certificateNat [0xc022c00ce8044401, 0x59d02a2c1315087, 0x84c46981af80c58, 0x848081c022013ba0, 0x2501])))))
def rootDataPart4 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa824500462042001, 0x41101e120d14012, 0x63e02d601522094f, 0xae8089c024b2ba60, 0x7f01])) (.leaf (certificateNat [0xf831d0162c089203, 0x809d02a9810b0074, 0x9d43a9806b00214, 0xc9008b0029f10140, 0x5189]))) (.branch (.leaf (certificateNat [0xc07cb839d41a9d0c, 0xa09c4c12254c107, 0x245004aa04200127, 0x2481d220c4405848, 0x3a04])) (.leaf (certificateNat [0x585d301584091402, 0x24500998022a012, 0x8a804f6234c0561, 0x8a8056e2b4c038a0, 0x6600])))) (.branch (.branch (.leaf (certificateNat [0xaee53015f008b003, 0x9600898029fdd3, 0x1b00096802a3e190, 0x160089802dbe59c0, 0x91f4])) (.leaf (certificateNat [0xc024b40d60042a01, 0x818ac082602743b7, 0x3ac419f002b0043f, 0x4804ea88f808738, 0x5d01]))) (.leaf (certificateNat [0x2024240d82042001, 0x842741ce80ccd052, 0x1aed09f014b0096c, 0x2c00e42047401222, 0x9682])))) (.branch (.branch (.branch (.leaf (certificateNat [0xfffd301df00d2e05, 0xd300cca044d014, 0x1b04096a02a3ff3e, 0xd301a740ab004668, 0x6dff])) (.leaf (certificateNat [0x200934053fc94c0c, 0x8349814e80859034, 0xce825f011380174, 0x2d40547e14c0b620, 0x6081]))) (.leaf (certificateNat [0x600a7d042002753f, 0x23130064688a3432, 0xac5269804110158, 0x4c008f8032f4b080, 0xa627]))) (.branch (.branch (.leaf (certificateNat [0x950d3000d2c05, 0x21d00c8804b9011, 0x4c5004420ef80558, 0xcb009c8025b0a2b8, 0x4386])) (.leaf (certificateNat [0xa81be0056802f814, 0x8dad005f2334c045, 0x8a40527ff4c1c9d, 0xa7810e80661022a8, 0x9102]))) (.leaf (certificateNat [0x800b0cd67012e401, 0x2c5005880708010, 0x1a400422030a3bba, 0xac018e80ac604100, 0x7c03])))))
def rootDataPart5 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xd15301160067402, 0x8800c26040f016, 0x40841df006b0023a, 0x430050e145b092b8, 0x4586])) (.leaf (certificateNat [0xd021500424040e01, 0x43900920027e053, 0x62482e280302095b, 0x3483e3002ce0d4b0, 0x8b08]))) (.leaf (certificateNat [0x6809d23f180d8c03, 0x2cb004fa0611020, 0x4be0225c0eea0658, 0x8400818027599a60, 0x7201]))) (.branch (.branch (.leaf (certificateNat [0x20096d560006b802, 0xa196700072c027, 0x29d0113802620210, 0xb3005d40eb0064e8, 0x9704])) (.leaf (certificateNat [0xc019f4082202b04a, 0xa884005629f4c047, 0xbad5140047c0173, 0x1f0065eaf20027e0, 0x5001]))) (.leaf (certificateNat [0x200a841da0031605, 0x63e02dcc14b0097, 0xb90090a02672fa6, 0xad005f00b2e047c0, 0xa603])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa02c800db0049c01, 0x21100d820420012, 0x95431f00cb0053a, 0x39006121f1402840, 0x9601])) (.leaf (certificateNat [0xa80b18f23006c401, 0x2b3411220644025, 0x4b6421c802a1063a, 0xe30058e8ef80a580, 0x3a24]))) (.leaf (certificateNat [0xb03300063002d103, 0x548826100319078, 0x73e0352802e50b58, 0xc5df99efa4c01a60, 0x6800]))) (.branch (.branch (.leaf (certificateNat [0x1cb009c80245b2, 0x1cb009c80293b6c, 0x1c8005680297bac0, 0xc8019b00ae4014e0, 0xba03])) (.leaf (certificateNat [0x6033e01644085503, 0x81b04096a02ba08a, 0x7d301a740ab00466, 0xd300d42048901730, 0x5c00]))) (.leaf (certificateNat [0xe010a00563694c04, 0xdd280091002e7b73, 0xcbef64005080175, 0xbe306640688023e8, 0x1280])))))
def rootDataPart6 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xd01138056ec14c0c, 0x31d0162a0844035, 0x9100440d0f80758, 0x11415f006b0023a0, 0x3183])) (.leaf (certificateNat [0x912910906c46d801, 0x14c60085002ce264, 0xbe0b02002b02a8d, 0x8800426614c2e080, 0x6c00]))) (.leaf (certificateNat [0x702ba81160069d02, 0x98d4e980ef8069, 0x2310050a03080114, 0xb30225c0d2c01850, 0xba04]))) (.branch (.branch (.leaf (certificateNat [0xf022e80c9c040801, 0x41d01d70044c017, 0x9ec769814f80958, 0xcb00508027f1f620, 0xc601])) (.leaf (certificateNat [0xc01ac0093c02260a, 0x9e8404e1f4c047, 0x2ac0113a0674027f, 0x31004f62f4c067c0, 0x7201]))) (.leaf (certificateNat [0x880ac1ea980ef806, 0x10400562faf8020, 0xbae08f802e780c6, 0x224065b0b98027e0, 0x4501])))) (.branch (.branch (.branch (.leaf (certificateNat [0x78e53031f016b00a, 0x1ae80894027a1d2, 0x3a1418640ab8017f, 0xac028e8131508220, 0x7c05])) (.leaf (certificateNat [0x30103805f3feb704, 0x80b0ffd6c087a031, 0x24000d70047c0107, 0x98808880211061a0, 0x4801]))) (.leaf (certificateNat [0x199d3049f022e510, 0x8108006126b68016, 0x34e0058a0980012d, 0x4b00a40030d07848, 0x3a05]))) (.branch (.branch (.leaf (certificateNat [0x28111006281ece0e, 0xabe015600874033, 0xcac060e82e64018b, 0x390050eff4c1a7c0, 0x9601])) (.leaf (certificateNat [0x200a8410e806c102, 0x933e021600ed9067, 0x53e0089a02b02769, 0x25005ce584c01589, 0x7597]))) (.leaf (certificateNat [0xf019d008ca029e2e, 0x3a5005cc0ab0046, 0xcce005466e9f367c, 0x1f405607664016d9, 0x7c01])))))
def rootDataPart7 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x889be0056022db10, 0x91795f02ae7145, 0x2a7811fc067a0213, 0xc8821b40ee401510, 0x5804])) (.leaf (certificateNat [0x607be039601ad10c, 0xc38096a028ba7a, 0x3b64193a0a740496, 0xa28082202c3afa60, 0x6201]))) (.leaf (certificateNat [0xc8093804f7ff4ccd, 0x22700d3802cc015, 0x8c421380220066c, 0x9543138069c018a0, 0x8a00]))) (.branch (.branch (.leaf (certificateNat [0xa01c2009f802eb93, 0x80be264f8032f978, 0xf03005f3394c0206, 0x8affe9940b8019dc, 0x3d80])) (.leaf (certificateNat [0x200b4caa98153a09, 0x1910085203162c7, 0x3b44196004740168, 0xc5cd9f012b008690, 0x8c00]))) (.leaf (certificateNat [0x8b53e0156e087b03, 0x21e80c940426015, 0x122405cee14c057f, 0x84c0467fef8734a8, 0xb400])))) (.branch (.branch (.branch (.leaf (certificateNat [0x34e4600587354c07, 0x8245005820420016, 0x41d01d9a0c440584, 0x4e82d6014d9094e8, 0xa606])) (.leaf (certificateNat [0xcbebf4084a02f87a, 0x80ce602a00424017, 0x8240489fedd025c, 0x3e01160069e023d0, 0x783]))) (.leaf (certificateNat [0x880ceac9f3634c06, 0x5bceed9f006c0016, 0x898041002b7ffa6, 0x2e814f4084e038a0, 0x7e83]))) (.branch (.branch (.leaf (certificateNat [0xc0095c0dc8024f01, 0x9d01d080267052, 0x61d42df006b00213, 0x19005b61ca30d4f8, 0x6f88])) (.leaf (certificateNat [0x603be019a40a4404, 0xc5300a7402b015a, 0xe3e00da204b9019d, 0xa20049602dbffa60, 0x2681]))) (.leaf (certificateNat [0x19516ca69810f807, 0x12d4058c5918016, 0x327414e808cd0322, 0x530267410f807580, 0x639b])))))
def rootDataPart8 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x6053e02560107407, 0x19e80810022713a, 0x3c5418880afe045d, 0x53029f012b0083a0, 0x158f])) (.leaf (certificateNat [0x7ad39d669804f801, 0xaf530084a02f85b9, 0x13100676c024017c, 0x11004220287ffa63, 0x3101]))) (.branch (.leaf (certificateNat [0x5ffd33fda0033bff, 0x1c50044c0208012, 0x3ae818f40a790427, 0xc5429221244087f0, 0x3a05])) (.leaf (certificateNat [0xf93be0156008cd03, 0xbe4a8f202f8286, 0x1158041e02b0ff3c, 0x8a8044e0b4c03430, 0x6600])))) (.branch (.branch (.leaf (certificateNat [0xb03c300d88048801, 0x5ac0288812d8011, 0x10a0062fa54c0c7c, 0x9404e9ac90011a0, 0x1481])) (.leaf (certificateNat [0x5009eca69810f807, 0x809fcb69806b0021, 0x2b64113a06740266, 0x53022740ef806580, 0x5b9b]))) (.leaf (certificateNat [0xc0bcb459602a9e14, 0x97dd00920024f2c7, 0x9e0004fe62c4013d, 0xc300d70027c015b9, 0x5d1b])))) (.branch (.branch (.branch (.leaf (certificateNat [0x9809d3fdf00ab004, 0xac010fe064f020, 0xfbe021ce0eb1067c, 0x2e80c9c0412013af, 0x7302])) (.leaf (certificateNat [0xc893e045d6209401, 0x189808240275d77, 0xba819cc0ab60415, 0xa50065c1338026c0, 0x7c05]))) (.leaf (certificateNat [0x400a4cc6e8042801, 0x191008540315331, 0xd0a0062e70f80458, 0x2c00d720411013a1, 0xa602]))) (.branch (.branch (.leaf (certificateNat [0xa00c8035f004b001, 0x948845f006b0023, 0x6d3054f002f81358, 0x4b009c8036801199, 0x7202])) (.leaf (certificateNat [0xa141a9808f803, 0x85b3c2a9806f8021, 0x7be005c81b38018b, 0x3a80d60047d01970, 0x7c02]))) (.leaf (certificateNat [0x3935302df014b009, 0x23400ed00211014, 0x1dd0056a028b2bba, 0xce00dc8029c01b40, 0x4e03])))))
def rootDataPart9 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xbc953049f022b010, 0x21680c400411012, 0x41d01d88030a0563, 0xa1e769814f809580, 0x880])) (.leaf (certificateNat [0x600a8c513e267512, 0xc93005b62f38026, 0xb9c716236f80158, 0x3e481f03eeb1e3e0, 0x10b1]))) (.leaf (certificateNat [0xc00c5011a002cc01, 0x882c03e3002cd0d8, 0x45304e7c24f81172, 0xa10052c0428018bc, 0x9600]))) (.branch (.branch (.leaf (certificateNat [0x8019d0088802b812, 0xc98861742eb9165, 0xac072423610013a, 0xbfd45f03f2d1e080, 0x3e00])) (.leaf (certificateNat [0xd1ece00546774c08, 0xd300d600459016, 0x964064486db423e, 0xbe0156008de034e0, 0x91a4]))) (.leaf (certificateNat [0xf023f80cf4042a01, 0x43681dc802a2054, 0x15302df014b00991, 0x1100e40023501319, 0x6902])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3008c92ed002ff49, 0x1160061406c6024, 0x4ac020e80e620662, 0x9695c66ad4c0a7c0, 0x1000])) (.leaf (certificateNat [0x8042781ce80d1505, 0x96cc1f0152d095, 0x1a200618028732ba, 0xb0ce300028b36680, 0x6200]))) (.leaf (certificateNat [0xa0134004c6c32003, 0x34e009800318038, 0x5cb025c810e40190, 0x910059adb2c0133b, 0x7e00]))) (.branch (.branch (.leaf (certificateNat [0xf02be00d60047401, 0x4be0096002d8064, 0x6be00d6004740190, 0x9e005f01eb00e910, 0xa608])) (.leaf (certificateNat [0x501098056238f805, 0x9153015fc087a032, 0x32840d12047d0173, 0x924049c0275ff7c1, 0x5c00]))) (.leaf (certificateNat [0x801b7808e8029ea3, 0xd553019f00ae6045, 0x736eb67002a3ab4f, 0x9f4085202b0af91d, 0x7c01])))))
def rootDataPart10 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x800d30242002b007, 0x81a140840027f530, 0x3a4418880b090460, 0xbe0296012d9083a0, 0x9d05])) (.leaf (certificateNat [0x3010800570265401, 0xae461f00874036, 0x19d0084003001a80, 0xc0882023ef804580, 0x1a90]))) (.branch (.leaf (certificateNat [0x8039d01a2a0a4404, 0xa230d0dfe84f8085, 0x44840e58029d0163, 0x9112da0038c0185a, 0x3a00])) (.leaf 0x1f1fef804))) (.branch (.branch (.leaf (certificateNat [0xf02b600574067a02, 0x49d020c40e86067, 0x7024369816f80a58, 0x6000d20046001278, 0x3d09])) (.leaf (certificateNat [0xe80b9da6980afe04, 0x80917fdf0d889023, 0x1a18086402120207, 0xd3019f00ab004850, 0x984]))) (.leaf (certificateNat [0x1b5c9006e8044c01, 0x24e00d8004b4015, 0xc85c89802db70c6, 0x9d010b406e4012c8, 0x9302])))) (.branch (.branch (.branch (.leaf (certificateNat [0x38653029f012b008, 0x9383c961c60011, 0x954122802310210, 0xa7820880f09068a0, 0x9104])) (.leaf (certificateNat [0x800a2008fa02e7ff, 0xffb3005420a89045, 0x24840e1204fd0175, 0x89c081e02f8ff7c0, 0x3d81]))) (.leaf (certificateNat [0x501c50044002c120, 0x8111006280ac4018, 0x32c014e808d10333, 0x9d03a2c1af807728, 0x5807]))) (.branch (.branch (.leaf (certificateNat [0x95591f05e9401, 0xc20110c0714011, 0x2ac010e806590210, 0x960061417090a7c0, 0x4906])) (.leaf (certificateNat [0xd021e80c4c041201, 0x8b3e01d600cfd055, 0xd3700a3002931722, 0xb48764802cf1b4b8, 0x5a80]))) (.leaf (certificateNat [0xe012d4052e3f1804, 0x10d0059e46d8034, 0x9d0a1a64ed0034a, 0xbe01160067a02270, 0x3a96])))))
def rootDataPart11 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x38183c08120244cf, 0x83cb0049e0a4b041, 0x9d0296e127f083d, 0xa7c38ea1af802580, 0x5187])) (.leaf (certificateNat [0x6083e03dcc1cb00d, 0x8800822028797a, 0x122406180a8a0424, 0xc3429f008b0033a0, 0x8705]))) (.leaf (certificateNat [0x5022c00d14048901, 0x62220065f84f8057, 0x45300d6a040d017c, 0xcef2d68040c017ce, 0x5c00]))) (.branch (.branch (.leaf (certificateNat [0xdc34e0119806c002, 0x451300647104c016, 0x23e00c5204110158, 0xb9e442002b18fa60, 0x3e00])) (.leaf (certificateNat [0x605be029cc12e402, 0xfc90059e3a451ca, 0x22440d8204b50169, 0x2c01db40c9d053a0, 0x7c04]))) (.leaf (certificateNat [0x6813040546b07c01, 0xaf530167408b0036, 0x21d00cca0459016d, 0x9c0560c8f8056f0, 0x2581])))) (.branch (.branch (.branch (.leaf (certificateNat [0x804a7420e80f1506, 0x6be0325c16ea0a5, 0x9680585248791a6, 0x1d0162a0844034e0, 0x5803])) (.leaf (certificateNat [0x400ac5b27206f802, 0xb8a2005cedf8c021, 0xcb5d33005080175, 0xcc8116006a1023e8, 0xa602]))) (.leaf (certificateNat [0x60130006480323a0, 0x103805614b98046, 0xbe2aa98093a033d, 0xae410f4064a02130, 0x7f02]))) (.branch (.branch (.leaf (certificateNat [0x80348815bc087403, 0x54b825d410e6075, 0xac005b1d74c0b7c, 0xbe015ce08b1037c0, 0x9078])) (.leaf (certificateNat [0xc01938081002b501, 0x84405820d4c047, 0x33e0144009140230, 0x150045202cd0da60, 0x9001]))) (.leaf (certificateNat [0xa03bf819740a4e04, 0x8f084769812f8083, 0x112404b44094012b, 0x48814e8089203220, 0x5803])))))
def rootDataPart12 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa03c5418880ab801, 0x9b53029f012b0083, 0x21540dc802200127, 0x9101e70030905428, 0x7200])) (.leaf (certificateNat [0x80bc9008b0032314, 0x8dd300d720429015, 0xcbc7a0004280158, 0x83c0583ff4c20440, 0x400]))) (.branch (.leaf (certificateNat [0xc062c02e4414d909, 0x93c8e981c78017, 0x9f0056e4d2c026c, 0x1e40574550c035c0, 0x1001])) (.leaf (certificateNat [0x6008380563fef818, 0x12100424022603a, 0x8480494114c0484, 0x9e83698090802420, 0x900])))) (.branch (.branch (.leaf (certificateNat [0x87627004b0044c01, 0x23e00c520411015, 0xb9fcc2002b1f1a6, 0x3f005d7ec88023e0, 0x8401])) (.leaf (certificateNat [0x6033e0165c08e603, 0x1964089a029f4ba, 0x12d40546a07c01a6, 0x4e8156008cd03608, 0xa603]))) (.leaf (certificateNat [0x4010a004c692f805, 0x8a005269b7403b, 0xb3d4a300368038a, 0xb60046a031554140, 0x1b01])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf021d00cca044d01, 0x8103c0561fef8056, 0x32dc14f6084b0313, 0x898081c02b1ff7c0, 0x2501])) (.leaf (certificateNat [0xc033e0084002cc03, 0x80b6fe5f8034c079, 0x11d004b006900126, 0xac3fdf00e5906580, 0x980]))) (.leaf (certificateNat [0x20088009fe027fff, 0x82a7410e806cd022, 0x4ce821f00eb0066c, 0xc50061002330ca60, 0x8a01]))) (.branch (.branch (.leaf (certificateNat [0xc8108005821e1001, 0x8abe015600874032, 0x11d004882e580161, 0x98c708a36f803580, 0x338e])) (.leaf (certificateNat [0x200c8c26980eb006, 0x1ae4089a02b00b9, 0x11300562207c01a6, 0xd305528032f13800, 0x2600]))) (.leaf (certificateNat [0x380c5116e8030b43, 0x82c000d70047c011, 0x48dc21b0049c0115, 0x2780ce8044901220, 0x5802])))))
def rootDataPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa0831c3d8802c30d, 0x8a1d44df004b0013, 0xc4e0099802a3154f, 0x3e005603458016d8, 0x588e])) (.leaf (certificateNat [0xc0a2c04e3424d001, 0x84404aef14c157, 0xb0814900220036c, 0x254261c110c02080, 0x4b05]))) (.leaf (certificateNat [0xd01cb004b2029d9d, 0xc8819bc0a74042, 0x5be029b806580226, 0xb6eacb0029fa9a60, 0x2600]))) (.branch (.branch (.leaf (certificateNat [0xf00a1d969816f80a, 0x3542da58ed0c3674, 0x8d80e28022a0131, 0x2781ce80c4405480, 0x5804])) (.leaf (certificateNat [0xcaed3008f202f85a, 0x30b700970033b5e7, 0x115404520263ffa6, 0xac008e80320033a0, 0x7c01]))) (.leaf (certificateNat [0x601ac0086a029337, 0x8d4059e784c01a, 0x32c015a40844034e, 0x93c08560274437c0, 0x3f81])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1b600938024412, 0x1ac008e8029c169, 0x12c005b0369e1a7c, 0xac008e803201e7c0, 0x7c01])) (.leaf (certificateNat [0x8023f40c52042501, 0xa8ce41df00d2d055, 0x25400c500424013a, 0xdd008b0029f56c00, 0x9200]))) (.leaf (certificateNat [0xc02b600980031802, 0x1ae408fa027484c, 0x5d301a740af80458, 0x3900e0004b8013ac, 0x9602]))) (.branch (.branch (.leaf (certificateNat [0x200b3f1270133801, 0xc5f21280380027, 0xa733300072c0272, 0x99c10ae072c01278, 0x7200])) (.leaf (certificateNat [0x501a840912032e14, 0x12d405f032f8047, 0xfae006763af91ca6, 0x214049a029fffa60, 0x4881]))) (.leaf (certificateNat [0x200be71698067902, 0x131006779078021, 0x83c04afff4ccb6e, 0x98808880211031a0, 0x8a01])))))
def rootDataPart14 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x78524c25c8026707, 0x873e0096002740b6, 0x936c4546209f0f3a, 0x39c556228f801580, 0x7c0b])) (.leaf (certificateNat [0xa033300920028a03, 0x11d005b0109e073, 0x736835b218f80358, 0x881069820f80f580, 0x780]))) (.leaf (certificateNat [0xb06b900e4802d901, 0xb263841c81f8c01b, 0x20d80e4002350148, 0xa0062c0cd205220, 0x6801]))) (.branch (.branch (.leaf (certificateNat [0xc80ae8961802b723, 0x829d0119a0644023, 0x4be021600ed9064e, 0xbf8c576614c0a9d0, 0x400])) (.leaf (certificateNat [0xd8eadc7318027f1a, 0x81ac00a4202fe1e5, 0x2e0005fe46f80496, 0x3780e400259014f1, 0x9102]))) (.leaf (certificateNat [0xc45d30166408b003, 0xbe639fa040d017, 0x9100441ff500206, 0x93c1096062b02138, 0x9600])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf9633004f6554c0c, 0x18430056e5d38013, 0x20800cfa0408015d, 0x1101e120cc105428, 0x4884])) (.leaf (certificateNat [0x883ac00ce8044401, 0x5ac028e81292084, 0x88051b00213127c, 0x9381094061202070, 0x4e00]))) (.leaf (certificateNat [0x874e00b00029f0b, 0xb9445602058019, 0xb3e0565a28a10244, 0xc300988030b4ca60, 0x6600]))) (.branch (.branch (.leaf (certificateNat [0x2010400587078003, 0x88006130f80037, 0x964165806e4023c, 0x39004e81085074e0, 0x9601])) (.leaf (certificateNat [0xc9912405f0611401, 0x84c04e9fe48017, 0x2be0122c06920231, 0xb10050a024f07a60, 0x4881]))) (.leaf (certificateNat [0xa00b9d00f802b13e, 0x22c8005d686a0024, 0x71e005f28e79017c, 0x1980cca0444018b4, 0x3a02])))))
def rootDataPart15 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x48098fc69816f80a, 0xc5811a40644021, 0x4ac021c802a10668, 0x99ff69816f80a730, 0x3c80])) (.leaf (certificateNat [0x803c6418e804c501, 0x80b1ee45002f8085, 0x2c8411b20674027e, 0xcb4227002e906580, 0x7c04]))) (.leaf (certificateNat [0xe0091041c803090e, 0xa7050e82696124, 0xca78613a2ef8023a, 0xb14769836b01a910, 0x2200]))) (.branch (.branch (.leaf (certificateNat [0x24b00dc8049001, 0x1b90092002b706c, 0x1b3004a802bb0ac0, 0xa701a40049c018a0, 0xba03])) (.leaf (certificateNat [0xc00b9008f202a138, 0x80b6cfa980af8047, 0x1138056083234026, 0x28405cc8b4c037c0, 0xa601]))) (.leaf (certificateNat [0x2b60124004d801, 0x109404401174069, 0x1110062808fe033d, 0x3e01560089e03328, 0x8b05])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa00968061554c7a9, 0x3454148808c6032, 0x54b425601121073a, 0x1d004896d0bb57c0, 0x5801])) (.leaf (certificateNat [0x6023e00d60045601, 0x1a4808c402130ba, 0x953019f00ab0048b, 0x2c00d0c042a01138, 0x7c02]))) (.leaf (certificateNat [0x851d0262a104407, 0x87be0365a18b00b9, 0x1ae008f802271004, 0x9500840024e14800, 0x1000]))) (.branch (.branch (.leaf (certificateNat [0x38a2c44df002b011, 0x8c3e05dd62ca0017, 0x1b7808e80322ff7c, 0xce419f00b2d04580, 0x587f])) (.leaf (certificateNat [0x8023400522048501, 0x8593c29f00d2d055, 0x146004c61b0c012b, 0xa1408f2026510500, 0x5801]))) (.leaf (certificateNat [0xd018800822030a37, 0x19d0088802c4042, 0x59d0298c12c50858, 0x430061688f80c580, 0x3a23])))))
def rootData : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch rootDataPart0 rootDataPart1) (.branch rootDataPart2 rootDataPart3)) (.branch (.branch rootDataPart4 rootDataPart5) (.branch rootDataPart6 rootDataPart7))) (.branch (.branch (.branch rootDataPart8 rootDataPart9) (.branch rootDataPart10 rootDataPart11)) (.branch (.branch rootDataPart12 rootDataPart13) (.branch rootDataPart14 rootDataPart15)))) 17) (packedAt (.branch (.branch (.leaf (certificateNat [0x111210b10c106107, 0x2812212311a11b11, 0x13413512e12f1271, 0x514614214313b13c, 0x4910024714714714, 0x24d24d10524c1022])) (.leaf (certificateNat [0xc81c7b97b96ed6ed, 0x4710193e83d83d81, 0x11a95711395010a9, 0x696612496111f95c, 0xb8a56a569e99e996, 0xb29b29b0cb0cab8a]))) (.branch (.leaf (certificateNat [0x13ff10a3f82ee2ee, 0x611640411540311, 0x11b40911a4081184, 0x441212241012040e, 0x304e14e141341312, 0x6796795e85e85305])) (.leaf (certificateNat [0xcb9cb75b75b41b41, 0xecbcfbcfbbcbbcb9, 0xc31c31c18c18becb, 0xc51c51c46c46])))) 24) 12 58 6
def rootWireWordsPart0 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xffffffff, 0xff0000ffff, 0xffffffffff, 0xf0f0000ffff, 0xf0f0f0f0f0f, 0xfff00000fff, 0xfff0000ffff, 0x33330000ffff, 0x33ff000033ff, 0x33ff0000ffff, 0x444400004444, 0x505000005050, 0x550000005500, 0x555500000000, 0x555500005555, 0x55550000ffff])) (.leaf (certificateNat [0xfff0fff0ff00ff00, 0xfff0fff0fff0fff0, 0xfffafafaff000000, 0xfffafffaaaaaaaaa, 0xfffafffaff00ff00, 0xffff000000000000, 0xffff0000ffff0000, 0xffff00ff00000000, 0xffff00ff00ff00ff, 0xffff00ffffff00ff, 0xffff00ffffffffff, 0xffff0f0f00000000, 0xffff0f0f0f0f0f0f, 0xffff0f0fffff0f0f, 0xffff0f0fffffffff, 0xffff0fffffff0fff]))) (.leaf (certificateNat [0xcc44cc44cc44cc44, 0xcc888888cc888888, 0xcc88cc8800000000, 0xcc88cc8888888888, 0xccc0c0c0ccc0c0c0, 0xccc0ccc000000000, 0xccc0ccc0c0c0c0c0, 0xccc0ccc0ccc0ccc0, 0xcccc000000000000, 0xcccc0000cccc0000, 0xcccc0000cccccccc, 0xcccc00cccccc00cc, 0xcccc0c0ccccc0c0c, 0xcccc4444cccc4444, 0xcccc8800cccc8800, 0xcccc888800000000]))) (.branch (.leaf (certificateNat [0x44cc44cc44cc44cc, 0x5000500050005000, 0x5050505000000000, 0x5050505050505050, 0x5500550000000000, 0x5500550055005500, 0x55005500ff00ff00, 0x5550555055505550, 0x5555000055550000, 0x55550000ffffffff, 0x5555550055555500, 0x5555555500000000, 0x5555555555555555, 0x55555555ffffffff, 0x555555ff555555ff, 0x555f555f555f555f])) (.leaf (certificateNat [0xf5f5f5f5ffffffff, 0xf5fff5fff5fff5ff, 0xf888f88800000000, 0xf888f888f888f888, 0xf8f0f8f0f0f0f0f0, 0xf8f0f8f0f8f0f8f0, 0xf8f88888f8f88888, 0xf8f8f8f800000000, 0xf8f8f8f888888888, 0xf8f8f8f8f0f0f0f0, 0xf8f8f8f8f8f8f8f8, 0xfa000000fa000000, 0xfa00aa00fa00aa00, 0xfa00f000fa00f000, 0xfa00fa0000000000, 0xfa00fa00aa00aa00]))))
def rootWireWordsPart1 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x555055505550555, 0x5550555ffffffff, 0x5ff05ff05ff05ff, 0x5ff05ff55ff55ff, 0x5ff0fff05ff0fff, 0x70707070f0f0f0f, 0x808080808080808, 0xa000a000a000a00, 0xa0a0a0a00000000, 0xa0a0a0a0a0a0a0a, 0xc000c000c000c00, 0xc0c0c0c00000000, 0xc0c0c0c0c0c0c0c, 0xc0c0c0ccccccccc, 0xccc0ccc0ccc0ccc, 0xf000f0000000000])) (.leaf (certificateNat [0xfffff000fffff000, 0xfffff0a0ffffa0a0, 0xfffff0f0f0f0f0f0, 0xfffff0f0ffff0000, 0xfffffa00fffffa00, 0xfffffaaa00000000, 0xfffffaaafffffaaa, 0xfffffafaf0f0f0f0, 0xfffffafaffff0000, 0xfffffafaffffaaaa, 0xffffff0000000000, 0xffffff00ffff0000, 0xffffff00ffffff00, 0xffffffaaaaaaaaaa, 0xffffffaaffffaaaa, 0xfffffff0f0f0f0f0]))) (.leaf (certificateNat [0xee00ee00aa00aa00, 0xeeaacc00eeaacc00, 0xeeaaeeaa00000000, 0xeeaaeeaaaaaaaaaa, 0xeeaaeeaacc00cc00, 0xeeaaeeaaeeaaeeaa, 0xeeccaa00eeccaa00, 0xeecceeccaa00aa00, 0xeeeeaaaa00000000, 0xeeeeaaaaaaaaaaaa, 0xeeeeaaaacccc0000, 0xeeeeaaaaeeeeaaaa, 0xeeeeccccaaaa0000, 0xeeeeeeaa00000000, 0xeeeeeeaaeeeeeeaa, 0xeeeeeeeeaaaaaaaa]))) (.branch (.leaf (certificateNat [0xaaaaa0a0aaaa0000, 0xaaaaaa0000000000, 0xaaaaaa00aaaa0000, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xaaaaeeee00000000, 0xaaaaeeeeaaaaeeee, 0xaaaafafa00000000, 0xaaaafafaaaaafafa, 0xaaaaffaa00000000, 0xaaaaffaaaaaaffaa, 0xaaaaffffaaaaaaaa, 0xaaff00ffaaff00ff, 0xaaffaaff00000000, 0xaaffaaff00ff00ff])) (.leaf (certificateNat [0xff000000ff000000, 0xff000000ffffffff, 0xff000f00ff000f00, 0xff005500ff005500, 0xff007700ff007700, 0xff008800ff008800, 0xff00aa0000000000, 0xff00aa00aa00aa00, 0xff00aa00ff000000, 0xff00aa00ff00aa00, 0xff00cc00ff000000, 0xff00ee00ff00aa00, 0xff00f000f000f000, 0xff00f000ff000000, 0xff00f000ff00f000, 0xff00fa00ff00aa00]))))
def rootWireWordsPart2 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xfaf00000faf0, 0xfafa0000fafa, 0xff0000000000, 0xff000000ff00, 0xff550000ff55, 0xfff00000fff0, 0xffff00000000, 0xffff0000ffff, 0xf000f0f0f0f0f, 0xf000fffffffff, 0xf0f0f000f0f0f, 0x33333300ffffff, 0x55005555555555, 0x55555500555555, 0xaa00aaaaaaaaaa, 0xcc00cccccccccc])) (.leaf (certificateNat [0xffff888888888888, 0xffff8888ffff0000, 0xffff8888ffff8888, 0xffffa0a0ffffa0a0, 0xffffa0aaffffa0aa, 0xffffa8a8ffffa0a0, 0xffffaa0000000000, 0xffffaa00aa00aa00, 0xffffaa00ffff0000, 0xffffaa00ffffaa00, 0xffffaaa0ffffaaa0, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa, 0xffffaaaaffff0000, 0xffffaaaaffffaaaa, 0xffffaaffffffaaff]))) (.leaf (certificateNat [0xcccccccccccccccc, 0xccff00ff00ff00ff, 0xccff00ffccff00ff, 0xccffccff00ff00ff, 0xcf0fcf0f00000000, 0xcf0fcf0fcf0fcf0f, 0xcfcf0f0fcfcf0f0f, 0xcfcfcfcf0f0f0f0f, 0xd5d5d5d5d5d5d5d5, 0xdd55dd55dd55dd55, 0xdddd5555dddd5555, 0xddddcccc55550000, 0xdddddddd55555555, 0xe0a0e0a0e0a0e0a0, 0xe0e0a0a0e0e0a0a0, 0xe0e0e0a0e0e0e0a0]))) (.branch (.leaf (certificateNat [0x8888888888888888, 0x88888888cccccccc, 0x88cc88cc88cc88cc, 0x88ff88ff00ff00ff, 0x88ff88ff88ff88ff, 0x8c8c8c8c8c8c8c8c, 0x8f8f8f8f0f0f0f0f, 0x8f8f8f8f8f8f8f8f, 0xa0aaa0aaa0aaa0aa, 0xa0f0a0f0a0f0a0f0, 0xa8a0a8a0a8a0a8a0, 0xa8a8a8a8a0a0a0a0, 0xaa000000aa000000, 0xaa00aa0000000000, 0xaa00aa00aa00aa00, 0xaa00ee00aa00ee00])) (.leaf (certificateNat [0xfafaa0a0fafaa0a0, 0xfafaaaaa00000000, 0xfafaaaaaf0f00000, 0xfafaaaaafafaaaaa, 0xfafaf0f000000000, 0xfafaf0f0aaaa0000, 0xfafaf0f0f0f0f0f0, 0xfafaf0f0fafaf0f0, 0xfafafa00fafafa00, 0xfafafaaa00000000, 0xfafafaaafafafaaa, 0xfafafaf0fafafaf0, 0xfafafafa00000000, 0xfafafafaaaaaaaaa, 0xfafafafaf0f00000, 0xfafafafaf0f0f0f0]))))
def rootWireWordsPart3 : Packed := (.branch (.branch (.leaf (certificateNat [0x1111555511115555, 0x1155115511551155, 0x11551155ffffffff, 0x11ff11ff55ff55ff, 0x22222222aaaaaaaa, 0x22aa22aa22aa22aa, 0x30303030f0f0f0f0, 0x30f030f030f030f0, 0x32323232fafafafa, 0x33003300ff00ff00, 0x33330000ffff0000, 0x3333333333333333, 0x33333333ffffffff, 0x333333ff333333ff, 0x3333777733337777, 0x333f333f333f333f])) (.leaf (certificateNat [0xf0f0a0a0f0f0a0a0, 0xf0f0a0a0ffffffff, 0xf0f0c000f0f0c000, 0xf0f0c0c0f0f00000, 0xf0f0e0a0f0f0e0a0, 0xf0f0e0e0f0f0a0a0, 0xf0f0f00000000000, 0xf0f0f000f0f00000, 0xf0f0f000f0f0f000, 0xf0f0f0a0f0f0a0a0, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xf0ff00fff0ff00ff, 0xf0fff0ff00000000, 0xf0fff0ff00ff00ff, 0xf0fff0fff0fff0ff]))) (.branch (.leaf (certificateNat [0xc000c00000000000, 0xc000c000c000c000, 0xc0c00000c0c00000, 0xc0c00000cccccccc, 0xc0c08080c0c08080, 0xc0c0c000c0c0c000, 0xc0c0c0c000000000, 0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0cccccccc, 0xc0ccc0ccc0ccc0cc, 0xc0ffc0ffc0ffc0ff, 0xc4c4c4c4c4c4c4c4, 0xc800c800c800c800, 0xc888c88800000000, 0xc888c888c888c888, 0xc8c0c8c0c8c0c8c0])) (.leaf (certificateNat [0xff88ff8888888888, 0xff88ff88ff00ff00, 0xff88ff88ff88ff88, 0xffaaaaaa00000000, 0xffaaaaaaff000000, 0xffaaaaaaffaaaaaa, 0xffaaff00aaaa0000, 0xffaaffaa00000000, 0xffaaffaaaaaaaaaa, 0xffaaffaaff00ff00, 0xffc00000ffc00000, 0xffc0c0c0ffc0c0c0, 0xffc0ff00ffc0ff00, 0xffc0ffc0c0c0c0c0, 0xffc0ffc0ffc0ffc0, 0xffc80000ffc80000]))))
def rootWireWordsPart4 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x555555555555, 0x5555ffffffff, 0x55ff000055ff, 0x777700007777, 0x77770000ffff, 0x888800008888, 0xaa000000aa00, 0xaaaa00000000, 0xaaaa0000aaaa, 0xc0c00000c0c0, 0xcc000000cc00, 0xcccc00000000, 0xcccc0000cccc, 0xf0000000f000, 0xf0f000000000, 0xf0f00000f0f0])) (.leaf (certificateNat [0xffff3333ffffffff, 0xffff33ffffff33ff, 0xffff4444ffff4444, 0xffff5050ffff5050, 0xffff5500ffff0000, 0xffff5500ffff5500, 0xffff555500000000, 0xffff555555555555, 0xffff5555ffff0000, 0xffff5555ffff5555, 0xffff5555ffffffff, 0xffff55ffffff55ff, 0xffff7777ffff7777, 0xffff8800ffff0000, 0xffff8800ffff8800, 0xffff888800000000]))) (.leaf (certificateNat [0xcccc888888888888, 0xcccc8888cccc0000, 0xcccc8888cccc8888, 0xccccc000ccccc000, 0xccccc0c0c0c0c0c0, 0xccccc0c0cccc0000, 0xccccc888ccccc888, 0xccccc8c8c0c0c0c0, 0xccccc8c8cccc8888, 0xcccccc0000000000, 0xcccccc00cccc0000, 0xcccccc00cccccc00, 0xcccccc88cccc8888, 0xcccccccc00000000, 0xccccccccc0c08080, 0xccccccccc0c0c0c0]))) (.branch (.leaf (certificateNat [0x55ff00ff55ff00ff, 0x55ff55ff00000000, 0x55ff55ff55ff55ff, 0x55ff55ffffffffff, 0x7700770077007700, 0x77007700ff00ff00, 0x7777777700000000, 0x7777777777777777, 0x77777777ffffffff, 0x77ff77ff77ff77ff, 0x8800880000000000, 0x8800880088008800, 0x8880888088808880, 0x8888000088880000, 0x8888880088888800, 0x8888888800000000])) (.leaf (certificateNat [0xfa00fa00f000f000, 0xfa00fa00fa00fa00, 0xfaaaf000faaaf000, 0xfaaafaaa00000000, 0xfaaafaaaaaaaaaaa, 0xfaaafaaaf000f000, 0xfaaafaaafaaafaaa, 0xfaf00000faf00000, 0xfaf0aa00faf0aa00, 0xfaf0f0f0faf0f0f0, 0xfaf0faf000000000, 0xfaf0faf0aa00aa00, 0xfaf0faf0f0f0f0f0, 0xfaf0faf0faf0faf0, 0xfafa000000000000, 0xfafa0000fafa0000]))))
def rootWireWordsPart5 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xf000f000f000f00, 0xf000f00ff00ff00, 0xf0f00000f0f0000, 0xf0f0a0a0f0f0a0a, 0xf0f0f000f0f0f00, 0xf0f0f0f00000000, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0xf0f0fff0f0f0fff, 0xf0f5f5f00000000, 0xf0f5f5f0f0f5f5f, 0xff00ff00ff00ff0, 0xfff0fff00000000, 0xfff0fff0fff0fff, 0xfff0fffffffffff, 0x1111111155555555])) (.leaf (certificateNat [0xfffffff0ffff0000, 0xffffffff00000000, 0xffffffff37373737, 0xfffffffff0f0a0a0]))) (.leaf (certificateNat [0xf0000000f0000000, 0xf000a000f000a000, 0xf000f00000000000, 0xf000f000f000f000, 0xf0a0a0a0f0a0a0a0, 0xf0a0f0a0a0a0a0a0, 0xf0c0f0c0f000f000, 0xf0f0000000000000, 0xf0f00000f0f00000, 0xf0f00000ffffffff, 0xf0f000f0f0f000f0, 0xf0f08080f0f08080, 0xf0f0a000f0f0a000, 0xf0f0a0a000000000, 0xf0f0a0a0a0a0a0a0, 0xf0f0a0a0f0f00000]))) (.branch (.leaf (certificateNat [0xaaffaaffaaffaaff, 0xaaffaaffffffffff, 0xaeaeaeaeaeaeaeae, 0xaf00af00af00af00, 0xaf0faf0faf0faf0f, 0xafaaafaaafaaafaa, 0xafaf0f0fafaf0f0f, 0xafafaaaaafafaaaa, 0xafafafaf00000000, 0xafafafaf0f0f0f0f, 0xafafafafaaaaaaaa, 0xafafafafafafafaf, 0xafafafafffffffff, 0xafffafffafffafff, 0xbbbbbbbbffffffff, 0xbbffbbffbbffbbff])) (.leaf (certificateNat [0xff00ff0000000000, 0xff00ff00ff00ff00, 0xff0cff0cff00ff00, 0xff0f0f0fff0f0f0f, 0xff0fff0f00000000, 0xff0fff0f0f0f0f0f, 0xff0fff0fff0fff0f, 0xff333333ffffffff, 0xff33ff33ffffffff, 0xff550000ff550000, 0xff555555ff555555, 0xff55ff5500000000, 0xff55ff5555555555, 0xff55ff55ff55ff55, 0xff888888ff888888, 0xff88ff8800000000]))))
def rootWireWordsPart6 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xf000f0f0f0f0f0, 0xf000f0ffffffff, 0xff00ff00ff00ff, 0xff00ffffffffff, 0xff55ff00ff55ff, 0x30303030f0f0f0f, 0x30333330f0fffff, 0x30f030f030f030f, 0x4040404cccccccc, 0x505050505050505, 0x50505050f0f0f0f, 0x505050555555555, 0x5050505ffffffff, 0x5050f0f05050f0f, 0x505555505055555, 0x50f050f050f050f])) (.leaf (certificateNat [0xffffafafffffafaf, 0xffffc000ffff0000, 0xffffc000ffffc000, 0xffffc0c0c0c0c0c0, 0xffffc0c0ffff0000, 0xffffcc0000000000, 0xffffcc00cc00cc00, 0xffffcc00ffff0000, 0xffffcc00ffffcc00, 0xffffccccffff0000, 0xffffeeaa00000000, 0xffffeeaaffffeeaa, 0xffffeeeeffffaaaa, 0xfffff00000000000, 0xfffff000f000f000, 0xfffff000ffff0000]))) (.leaf (certificateNat [0xe0e0e0e0a0a0a0a0, 0xea00ea00aa00aa00, 0xea00ea00ea00ea00, 0xeaaaeaaa00000000, 0xeaaaeaaaaaaaaaaa, 0xeaaaeaaaeaaaeaaa, 0xeac0eac0eac0eac0, 0xeaea0000eaea0000, 0xeaeaaaaaeaeaaaaa, 0xeaeac0c0eaeac0c0, 0xeaeaeaea00000000, 0xeaeaeaeaaaaaaaaa, 0xeaeaeaeac0c0c0c0, 0xeaeaeaeaeaeaeaea, 0xececececa0a0a0a0, 0xee00aa00ee00aa00]))) (.branch (.leaf (certificateNat [0xaa00fa00aa00fa00, 0xaa00ff00aa00aa00, 0xaa80aa80aa80aa80, 0xaa88aa88aa00aa00, 0xaaa0a0a0aaa0a0a0, 0xaaa0aaa000000000, 0xaaa0aaa0a0a0a0a0, 0xaaa0aaa0aaa0aaa0, 0xaaaa000000000000, 0xaaaa0000aaaa0000, 0xaaaa00aaaaaa00aa, 0xaaaa5555aaaa5555, 0xaaaa8800aaaa8800, 0xaaaa8888aaaa0000, 0xaaaaa000aaaaa000, 0xaaaaa0a0a0a0a0a0])) (.leaf (certificateNat [0xfafafafafafafafa, 0xfc00fc00f000f000, 0xfcccf000fcccf000, 0xfcccfcccf000f000, 0xfcf0cc00fcf0cc00, 0xfcf0fcf000000000, 0xfcf0fcf0cc00cc00, 0xfcf0fcf0f0f0f0f0, 0xfcf0fcf0fcf0fcf0, 0xfcfca8a8f0f0a0a0, 0xfcfcccccf0f00000, 0xfcfcececf0f0a0a0, 0xfcfcf0f0cccc0000, 0xfcfcf0f0f0f0f0f0, 0xfcfcfcfcf0f0f0f0, 0xff00000000000000]))))
def rootWireWordsPart7 : Packed := (.branch (.branch (.leaf (certificateNat [0x33ff33ff00000000, 0x33ff33ff33ff33ff, 0x33ff33ffffffffff, 0x3737373737373737, 0x373737373f3f3f3f, 0x37373737ffffffff, 0x3f003f003f003f00, 0x3f3f3f3f00000000, 0x3f3f3f3f3f3f3f3f, 0x3f3f3f3fffffffff, 0x3fff3fff3fff3fff, 0x4040404040404040, 0x4400440044004400, 0x4444444400000000, 0x4444444444444444, 0x44444444cccccccc])) (.leaf (certificateNat [0xf0fff0ffffffffff, 0xf300f300ff00ff00, 0xf3f30000ffff0000, 0xf3f33333ffffffff, 0xf3f3f3f3ffffffff, 0xf3fff3fff3fff3ff, 0xf4f4f4f4f4f4f4f4, 0xf500f500f500f500, 0xf555f555f555f555, 0xf5f0f5f0f5f0f5f0, 0xf5f55555f5f55555, 0xf5f5f0f0f5f5f0f0, 0xf5f5f5f500000000, 0xf5f5f5f555555555, 0xf5f5f5f5f0f0f0f0, 0xf5f5f5f5f5f5f5f5]))) (.branch (.leaf (certificateNat [0xc8c80000c8c80000, 0xc8c88888c8c88888, 0xc8c8c0c0c8c8c0c0, 0xc8c8c888c8c8c888, 0xc8c8c8c800000000, 0xc8c8c8c888888888, 0xc8c8c8c8c0c0c0c0, 0xc8c8c8c8c8c8c8c8, 0xcc000000cc000000, 0xcc000000cccccccc, 0xcc008800cc008800, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcc00cc00cccccccc, 0xcc0ccc0c00000000, 0xcc0ccc0ccc0ccc0c])) (.leaf (certificateNat [0xffc8ffc800000000, 0xffc8ffc8ffc8ffc8, 0xffccccccff000000, 0xffccff00cccc0000, 0xffccff00ff00ff00, 0xffccffccff00ff00, 0xfff00000fff00000, 0xfff0a0a0fff0a0a0, 0xfff0aaa0fff0aaa0, 0xfff0f0f000000000, 0xfff0f0f0ff000000, 0xfff0f0f0fff0f0f0, 0xfff0faf0fff0faf0, 0xfff0ff00f0f00000, 0xfff0fff000000000, 0xfff0fff0f0f0f0f0]))))
def rootWireWords : Nat → Nat := (packedAt (.branch (.branch (.branch rootWireWordsPart0 rootWireWordsPart1) (.branch rootWireWordsPart2 rootWireWordsPart3)) (.branch (.branch rootWireWordsPart4 rootWireWordsPart5) (.branch rootWireWordsPart6 rootWireWordsPart7))) 64)
def rootStateRowsPart0 : Packed := (.branch (.branch (.leaf (certificateNat [0x94a077496c484c6a, 0x5b1213188d800000, 0x2bc8d70025281dd2, 0x70025281dd25b121, 0x281dd2484c623457, 0xc484c62342870025, 0x12347c7002527496, 0xd70025281dd25b12, 0x5281dd25b1212347, 0xd25b1212347e7002, 0x8d1fc5770025281d, 0x2870025281dd2484, 0x2527496c4848d1fc, 0xdd25b12123484800, 0x1212348270025281, 0x48370025281dd25b, 0x25281dd25b12123, 0x496c4851e2348470, 0x848d210337002077, 0x100170025281d6c4, 0x2077496c4848d2])) (.leaf (certificateNat [0x81dd2484c615c4b7, 0x4952131857600252, 0x15c2870000081dd2, 0x800252749213f4c6, 0x77496c484fd31857, 0x25b126484c6794a0, 0x13f4c680025281dd, 0x6794a077496c5512, 0x5281dd26d56c484c, 0xd26dd6c484c67002, 0xc60cc2870025281d, 0xc68002525b1213f4, 0xa07749c15b1213f4, 0x96c484fd31828894, 0x4c60a00170025274, 0x81b7001d25b1213f, 0x25281dd25b12131, 0xde077496c484c670, 0xb121428c69002528, 0x186170025281dd25, 0x25281dd25b1213]))) (.branch (.leaf (certificateNat [0x6c56c484c60cc287, 0x484c60cc01700252, 0x484c68002076c56c, 0x894a07749c16c56c, 0xd81dd26c56c484c6, 0x16c56c484c6894a4, 0x131822794a07749d, 0x2700000949d25b12, 0x527496c484c60a02, 0xb15b121318288002, 0x6c484c6894a07749, 0x1894a07819d26c5, 0x207749b15b121318, 0xdd25b12131893800, 0x11e3188160025281, 0xc8670000081dd25b, 0x25281d6c484c624, 0x72077496c484c670, 0xb0c624c6c7002528, 0x189370025281dd25, 0x2077496c4851e3])) (.leaf (certificateNat [0x801d25b121318287, 0x5b12131834800252, 0x348c670025281dd2, 0x70025281dd25b121, 0x281dd25b12131831, 0x77496c484c670025, 0x13183480025282e0, 0x6794a07749d15b12, 0x52931d27016c484c, 0xd25b121318c37002, 0x68484c670025281d, 0x270025281dd25b1, 0x25281dd25b121318, 0x9d15b12131828800, 0x1213182880025274, 0x828994a07749d15b, 0x949d25b12131, 0x496c484c60741970, 0x1828064017002527, 0x18287001d25b1213, 0x2527496c484c83]))))
def rootStateRowsPart1 : Packed := (.branch (.branch (.leaf (certificateNat [0x7496c3188d1b0287, 0x484e83188d800252, 0x3188d794a077496c, 0x7002077496c478e8, 0x281dd25b12a484c6, 0x25b1434848d60025, 0xb484c670000081dd, 0xd80025281dd25b12, 0x77496c4851e3188, 0x6c4b521478c67002, 0x214788d600207749, 0x8d60000081dd2629, 0x889d25b121478, 0xd6c505214788d600, 0x8c62345770000081, 0x4287002077492147, 0x1d25b121478c623, 0x1dd25b12d484c670, 0xb1414848d6002528, 0x5c4a70000094a075, 0x25281dd24848d1])) (.leaf (certificateNat [0x7492131857134017, 0x5c12131857700207, 0x15c5070025281dd2, 0x70025281dd2484c6, 0x281d213185714433, 0x1318571440170025, 0x318577002077492, 0x770025281dd24850, 0x81dd5749213185, 0xd2484c615c286000, 0xc615c28700000755, 0x5380025275dd2484, 0x25281dd2484c615c, 0xd213185714c33700, 0x9213185780025281, 0xc3370025283a0774, 0x25283a07484c615, 0x1dd270d213185770, 0x84c615c207002528, 0x5c0170025281dd24, 0x20e81dd2484c61]))) (.leaf (certificateNat [0x81dd25b0f73d4c66, 0x749543dcc6600000, 0x3183360000094a07, 0x60000094a075b0f7, 0x949d25b0f731828, 0x25b1213d4c660000, 0xc3dcc670000081dd, 0x770025281dd26c16, 0x5281dd26c1213185, 0xb05b16b484c67002, 0x6c484c6700207749, 0xc670025281dd2645, 0x207749d16c16c484, 0x9b05b121318c5800, 0xd21318c5794a0774, 0x8ae700207749b05a, 0x25281dea5b12131, 0xa9d15b121318c570, 0x9d21318c57002077, 0x18b970025281dd26, 0x2528b9d25b1213])))
def rootStateRowsPart2 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b1214208d7, 0x5b12123401600252, 0x234287000007ddd2, 0x700252809d25b121, 0x7809d25b12123401, 0x25ed6c4848d70020, 0x12340170025281dd, 0xd8002077496c5652, 0x5281dd25b16b4848, 0xd25b121234587002, 0x212343370025281d, 0x3380025281d6c5ad, 0x94a075b121234, 0xd705b12123433700, 0x48d0cc2870025281, 0xc287000009496c48, 0x25281d6c4848d0c, 0x1d6c4848d0cc0170, 0xb12124c8d7000008, 0x848d70025281dd25, 0x25282a077496c4])) (.leaf (certificateNat [0x7496c4851e318087, 0x478c615c4a700207, 0x15c4c70020774921, 0x70020774921478c6, 0x7749284851e31857, 0x24851e3185770020, 0x615c5370020775dd, 0x370020774921478c, 0x81d21478c615c3, 0x21478c615c337000, 0x2131857600207749, 0x2870000081df3749, 0x74921478c615c, 0x96c4851e31857800, 0x51e3184c70020774, 0x8517002077496c48, 0x2077496c4851e31, 0x9d24851e3185770, 0x851e318576002078, 0x18576000007ddd24, 0x81dd26ed213]))) (.leaf (certificateNat [0x7496c48513318ba7, 0x4851e318ba700252, 0x318ba70022f7496c, 0x7002527496c58521, 0x27496c484c62e80f, 0xc484c62e80170025, 0x1318ba70022f7496, 0x77002528b9d25b12, 0x5281dd2318ba1b05, 0x6c318ba1b0017002, 0x3a484c6700207749, 0xba80025281dd25b1, 0xa077496c484fd318, 0x96c4851e318ba894, 0x4c62e86d70020774, 0x8337002077496c48, 0x2075b121478c62e, 0x1dd25b14d484c670, 0x84d7318577002528, 0x5c3370025281dd24, 0x25281d21318ba1])))
def rootStateRowsPart3 : Packed := (.branch (.branch (.leaf (certificateNat [0x749b15b121318c58, 0x5b121318c5794a07, 0x318c570025281d92, 0x700207749ad5b121, 0x281dd26c4c61b057, 0x2680c61b05760025, 0xc3186c700000949d, 0x860000094a076496, 0x949925b0c61b02, 0xd26496c3186c7000, 0xc61b03360025281d, 0x6c700000949a05b0, 0x81dd26b56c318, 0xdad5b0c61b033600, 0x56c3186c70000081, 0x2870025281dd26b, 0x252749b15b0c61b, 0x49b15b0c61b00170, 0xb11e3a0c67002077, 0xa0c6600207749b15, 0x749a05b11e3])) (.leaf (certificateNat [0x749c15b154484c68, 0x5b154484c6894a07, 0x31828894a07749d1, 0x7002527496c55121, 0x25b154484c60a001, 0x25b1213181e7001d, 0xc484c670025281dd, 0x69002528fe077496, 0x5281e027496c484c, 0xd25b121318907002, 0xc62e02870025281d, 0xc68002527496c484, 0x25281dd25b121420, 0x96c4850831828700, 0x159484c680025274, 0x4c6794a07809d25b, 0x2527ddd25b16b48, 0xddd25b1213180170, 0x496c484c67000007, 0x84c670025281e047, 0x252946077496c4]))) (.leaf (certificateNat [0x81dd255121318797, 0x484c61e428700252, 0x318798002527496c, 0x794a077496c484e8, 0x77496c478e831879, 0x25b136484c670020, 0x13187b70025281dd, 0x670025281dd25b12, 0x5281dd25b121384c, 0x327496c484c66002, 0xe23183370000094a, 0x170025281d6c484, 0x2077496c484e2318, 0x96c4d9213a0c6700, 0x121388c6794a0774, 0xc680025281def5b, 0x4a077bdd25b1213a, 0x496c478e8318b369, 0x511e3a0c66002077, 0xa0c660000081def5, 0x7add25b11e3])))
def rootStateRowsPart4 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b1213a08d8, 0x5b12123479700252, 0x3888d70025281dd2, 0x70025281dd25b121, 0x81dd25b11e3a08d, 0x26fd1e3a08d60000, 0xe3a08d60000081dd, 0x860000081dd25511, 0x7496c478e82342, 0xd2484e8234577000, 0xe82343370025281d, 0x170025281d6c484, 0x2077496c484e8234, 0xdd25b12a4848d700, 0x56c4848d70025281, 0x8d70025281dd26e, 0x25281dd25b1213f, 0x1dd2484fd2345770, 0x84fd234287002528, 0x288d8002527496c4, 0x25281dd25b1214])) (.leaf (certificateNat [0x7496c484df3186d7, 0x484c61b467700207, 0x3186d6002077496c, 0x60000081dd25b0e9, 0x749735b1213186d, 0x25b1213186d70000, 0x61b46b700207765d, 0xd6002077496c484c, 0x81dd25b10b3186, 0x213186d15c336000, 0xc61b45770000081d, 0x6d7002077496c484, 0x207809d25b121318, 0xdd25b1213186d600, 0x16c484c66000007d, 0xc2860000081dd25d, 0x5b1213186d0c, 0x49c15b1213186d70, 0xb1213186d7002077, 0xb42870024d81dd25, 0x2077496c484c61]))) (.leaf (certificateNat [0x81d213f4c62bc577, 0x3f4c62bc01700252, 0x484af7002075b121, 0x70025281dd25b146, 0x281dd25b147484c6, 0xc4851e3189b70025, 0x1478c66002077496, 0x6600000879d25b12, 0x81d6c50521478c, 0x6c4851e318af7000, 0xfc2bcac581dd26fd, 0xaf60000081d6c484, 0x2076fd6c484fc318, 0x121478fc318af700, 0x8c62bc577002075b, 0xc337002077492147, 0x2075b121478c62b, 0xb121478c62bc2870, 0xb148484c67001d25, 0xbcac60025281dd25, 0x25281dd25b1212])))
def rootStateRowsPart5 : Packed := (.branch (.branch (.leaf (certificateNat [0x94a075b121318966, 0x7498a3dcc6600000, 0x484c660000094a07, 0x60000081dd262988, 0x81dd27458a484c6, 0x262921318a070000, 0xa484c660025281dd, 0x660000094a227498, 0x94a077496c3dcc, 0xe25b121318a07000, 0x6c484c670025281d, 0x3360000094a22749, 0x94a225b121318, 0x9d25b121318a0700, 0xe8318a070025288, 0x8a760025281dd25b, 0x94a077492131, 0x1d6c484c62803370, 0xb121318a07002528, 0x84a0800207749d15, 0x94a077496c484c62])) (.leaf (certificateNat [0x94a4074921318576, 0x5512131857700000, 0x15c0170025281dc1, 0x70020774954484c6, 0x281e025512131857, 0x2749213185780025, 0x83185770025281e0, 0x160025281dd24850, 0x7ddd2484c615c0, 0xd2484c615c287000, 0xc615c01700252809, 0x57700207809d2484, 0x2527ddd25b121318, 0xdd26912131857700, 0x4c615c0170025281, 0x8578002077495948, 0x4a077496c5652131, 0x1dd26b9213185779, 0x4921318577002528, 0x5c28700252912077, 0x2527496b484c61]))) (.leaf (certificateNat [0x81dd23186c15c537, 0x3186c15c56700252, 0xcc2860025281dd2, 0x700000948c61b057, 0x281dd23186c15c33, 0x7748c61b05770025, 0xc15c287002529360, 0x8700000949d23186, 0x5281dd23186c15c2, 0xd23186c15c017002, 0xdc3186c70000081d, 0x5670025281dd25b0, 0x25281dd25b0c61b0, 0xe02748c61b057700, 0x4c61b05770025281, 0xc3370025281dd256, 0x25281d6c3186c15, 0x496c3186c15c0170, 0x5d6c3186c7002077, 0xb05e70025281dd26, 0x25281dd25b0c61])))
def rootStateRowsPart6 : Packed := (.branch (.branch (.leaf (certificateNat [0x86a075b121318337, 0x5b12131828700252, 0x31801700252869d2, 0x70021a81dd25b121, 0x28be1a7496c4848d, 0x25b1213188370025, 0x63148c70025281dd, 0xc7002077496c484c, 0x77496c4851e3188, 0x6c484c6230337002, 0xc62348c80025281d, 0x8d894a077496c484, 0x25281dd25b121284, 0xe077496c4848d700, 0x98a4848d60025288, 0x48d70000094a0774, 0x25281dd25b0e828, 0x1d6c484a12343370, 0x84a1234017002528, 0x848d8002077496c4, 0x25281dd26c56c4])) (.leaf (certificateNat [0x81dd25b1213186a7, 0x484c61b457700252, 0x1b43370025281dd2, 0x70025281d6c484c6, 0x27496c484c61b428, 0xc4851e3186d80025, 0x139cc6794a077496, 0xc70025281dd26fd2, 0x5281dd25b121318a, 0xd15b121318ac6002, 0x6b484c6700207749, 0xc6700207749bf5b1, 0x25281dd26c96c484, 0x9d16fd6c484c6700, 0x121478c680020774, 0xc6894a07749bf5b, 0x4a077496c4851e3f, 0x4a387d96c484c669, 0xb121478c68000009, 0x24c6894a077d9d25, 0x94a077496c4851e4]))) (.leaf (certificateNat [0x94a077316c484c66, 0x7492131857800000, 0x15c547002528be07, 0x70025281dd2484c6, 0x28be07484c615c33, 0x2729213185770025, 0x615c0f70025281dd, 0x170025281dd2484c, 0x2f81dd2484c615c0, 0xd25b121318547002, 0x213185770025281d, 0xc670025281dd2585, 0x2529062f7496c484, 0xe077496c484c6700, 0x96c484c660025291, 0x4c660000091a0774, 0x949c15855448, 0x1dca5b154484c670, 0x496c484c67002528, 0x185b70025281df97, 0x25281dd25b1213])))
def rootStateRowsPart7 : Packed := (.branch (.branch (.leaf (certificateNat [0x81d925b121478c67, 0x4851e31828600000, 0x478c67000006496c, 0x700000749a05b121, 0x76c56c4851e31833, 0xc4851e3182260020, 0x1484c67000007496, 0x670025281dd26fdb, 0x52749a05b121478c, 0xd26c521318578002, 0xc615c4360025281d, 0x160000094a07484, 0x81d92484c615c, 0x9d26812131857700, 0x4c615c0160000094, 0xc3d600000749a048, 0x81dd2484c615, 0x49ad484c615c2860, 0x84c615c337000007, 0x5c2260025281db14, 0x949d2484c61])) (.leaf (certificateNat [0x81d6e5b121318337, 0x484c60cc01700252, 0x2ec337002075c16c, 0x70025281d6c484c6, 0x281d6c56d2131833, 0xc484c60cc2470025, 0x60cc0170025281d6, 0x970020a81d6c484c, 0x525b121318330a01, 0x21318330a0207002, 0x330a0017002525b1, 0x197000005b121318, 0x25281d6c484c60cc, 0xd6c484c60cc20700, 0x8330a00170025281, 0x8337002075b12131, 0x252826075b12131, 0xe075b1213183370, 0xb121318339002529, 0x18a970025281dd25, 0x25281dd25b1213]))) (.leaf (certificateNat [0x81dd25511e3a0c67, 0x5ad1e3a0c6700252, 0x3a0c67002077496c, 0x700207749d15b11e, 0x27496c478e831828, 0x77491e3a0c660025, 0x615c4d70000090e0, 0x370025281dd23a0c, 0x5281d213a0c615c3, 0x213a0c615c017002, 0x213a0c6800207749, 0xc670025281dd2551, 0x25290607749213a0, 0xdc1551213a0c6700, 0x4e83180170025281, 0xc68002077495448, 0x4a07809d25b1213a, 0x496c565213a0c689, 0x84e831833894a077, 0x183370025281d6c4, 0x25281d70484e83])))
def rootStateRowsPart8 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dde5b1544848d7, 0x7456c4848d700252, 0x2340160025281dde, 0x700000769d25b121, 0x2779d25b12123428, 0x25b1212340170025, 0xc4848d700207779d, 0xc70025281dd25f16, 0x5281dd25b08d2246, 0xd25b12c4848d6002, 0x8d2243370000081d, 0x170025281d6c484, 0x2077496c4848d224, 0xa077496c4848d800, 0x1214288d70025286, 0x88d700252869d25b, 0x21a81dd25b12147, 0x69d25b1594848d70, 0x116c4848d7002528, 0x341970025281dd27, 0x25281dd25b1212])) (.leaf (certificateNat [0x81d6c4851e318966, 0x62950484c6600000, 0x3186d60000081dd2, 0x50000081dd262921, 0x2387498a484c6, 0x26291e3dcc660000, 0xe3183360000081dd, 0x70000081d8a4851, 0x77498a4851e318a, 0xd262921478c66002, 0x2139cc6600000889, 0x6d60000081dd2629, 0x81de25b121318, 0xde24851e31857600, 0x51e318a070000081, 0x8c67002077896c48, 0x889d25b12147, 0x89d24851e3185760, 0x851e318156000008, 0x78c67000007496c4, 0x22281dd25b1214]))) (.branch (.leaf (certificateNat [0x81dd25b12143cc67, 0x7492131857700252, 0x318337002528aa07, 0x7002528aa075b121, 0x281dd27296c484c6, 0x25b1213181370025, 0x13180170025281dd, 0xe80022a81dd25b12, 0x5281dd25b121318a, 0xd26756c484c67002, 0xc62b86c70025281d, 0x5770025281dd25b0, 0x25281dd2484c62b8, 0x96c484c62b828700, 0x4c62e8af80025274, 0x8af794a077496c48, 0x4a2f81d6c5512131, 0x496c58521318af79, 0x84c6314af794a077, 0xbc6c8002077456c4, 0x25281dd25b0c62])) (.leaf (certificateNat [0x81dd25b12132cc66, 0x5b12131827800000, 0x318b260025281dd2, 0x90000094a075b121, 0x281e067496c484c6, 0x25b121444c670025, 0xc484c670025281dd, 0x680025281dd27216, 0x5290e077496c484c, 0xd25b121454c67002, 0x213180570025281d, 0x25281dd25b1]))))
def rootStateRowsPart9 : Packed := (.branch (.branch (.leaf (certificateNat [0x749d15b1213188d8, 0x7496c4848d794a07, 0xa00f70025281de9, 0x7002527496c484c6, 0x25b1213188d0a001, 0x25b1213180f7001d, 0xc484c670025281dd, 0x1800252862077496, 0x77496c484c62340, 0xd25b121318988002, 0x213189570025281d, 0xc660025281dd25b1, 0x94a077156c484, 0xdd25b1212bc98700, 0x4c62605770025281, 0x2870025281dd248, 0x2527496c484c626, 0x496c484c62849880, 0x2ce8318a1794a077, 0x18a170025281dd26, 0x207749885b1213])) (.leaf (certificateNat [0x81dd274521318578, 0x7492131857700252, 0x3185770025281de9, 0x8002529320774921, 0x949d2484c615c28, 0x1318570a01d70000, 0x70a0277002527492, 0x8800252749213185, 0x5281dd2484c615c2, 0xd2484c615c1d7002, 0xc615c2770025281d, 0x5780025281dd2484, 0x25281e0674921318, 0x6077492131857700, 0x121318579002528b, 0xc680025281dd25b, 0x25281dd25b12137, 0x1dd25b121350c670, 0x84dc318337002528, 0x180170025281d6c4, 0x2077496c484dc3]))) (.leaf (certificateNat [0x7496c484c63146d7, 0x478c631457700207, 0x3142870020774921, 0x7001d25b121478c6, 0x281dd2484c615c49, 0x1318c515c3370025, 0x515c2870025281d2, 0x970025274921318c, 0x5281dd25b1213184, 0x6b484c6314577002, 0x6c484c6700207749, 0xc560025281dd2659, 0x901d25b121318, 0xdd25b121318b6700, 0x121318c570025281, 0x8c58002527ddd25b, 0x4a077496c5652131, 0x496c5ad21318c589, 0xb121318c56002077, 0x145870000081d905, 0x2077496c484c63])))
def rootStateRowsPart10 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b121234247, 0x4848d0a001700252, 0x4848d7002077496c, 0x800252862077496c, 0x81dd25b12123401, 0x25b1213187f80000, 0x13187d70025281dd, 0xe70025281dd25b12, 0x5281dd25b1213187, 0xd25b1212bc7f7002, 0xc61fc3370025281d, 0x170025281d6c484, 0x2077496c484c61fc, 0xdd25b0a12347f700, 0x16c484c680025281, 0xc670025281dd260, 0x25281dd2601213a, 0x1dd25b1213b0c670, 0xb121478c67002528, 0x84c6700207749805, 0x25281dd25e16c4])) (.leaf (certificateNat [0x5b1244851e318337, 0x478ea31833600207, 0x3183360000081d6c, 0x70000081d6c4790c, 0x75b121478c60cc28, 0xc49121478c670020, 0xe3a8c66002077496, 0x660000081dd25b11, 0x81dd25b11e430c, 0xf35b121318336000, 0x21478c680000081d, 0xc6700207749c15b1, 0x81df37496c484, 0xdd25b121478c6700, 0x11e414c66002077c, 0x8c470000081dd25b, 0x2077496c4851e31, 0x496c5a521478c670, 0x851e318288002077, 0xa01c7000007496c4, 0x1d25b121478c60]))) (.leaf (certificateNat [0x81dd25b11e3a0c67, 0x5511e3a0c660022f, 0x3a0c670022f81dd2, 0x794a2f81dd25b11e, 0x281dd2585213a0c6, 0xc749213a0c660025, 0x13ecc67002528bdf, 0x660025281dd25b12, 0x94a0774965484c, 0xd25b1133f4c67000, 0x2144cc680025281d, 0x6f60025281dd25b1, 0x81dd25b11e318, 0xa227496c484c6600, 0x1133186d60000094, 0xcc660000081dd25b, 0x8e9d25b11e44, 0x1d6c479133183360, 0x7913318286000008, 0x18577000007496c4, 0x25281dd2485133])))
def rootStateRowsPart11 : Packed := (.branch (.branch (.leaf (certificateNat [0x94a077496c3e0b86, 0x5b1593e0c6700000, 0x3183370025281dd2, 0x60000094a075b0f8, 0x81d6c3e0c60cc01, 0x27056c3e0c670000, 0xc3e0c670025281dd, 0x8700252936077496, 0x949d25b0f83182, 0xd25b0f8318287000, 0xd23e0c660025281d, 0xc680000094a4381d, 0x25281dd25b1213e0, 0xdd25b11e31874600, 0x1213d4c670000081, 0x4c660000081dd25b, 0x81dd2629213d, 0x1d6c484f53183360, 0x84f83d4c67000008, 0x84c66002077496c4, 0x94a077498a4])) (.leaf (certificateNat [0x81dd25b121390c66, 0x6b96c484c6800000, 0x3183c70025281dd2, 0x60025281dd25b121, 0x94a075b12131844, 0xe6416c484c670000, 0x13183370025281da, 0x680025281dae5b12, 0x7749ae5b16b484c, 0x6c5ad2139cc6894a, 0x21374c6794a07749, 0x5270025281dd25b1, 0x25281dd25b121318, 0x96c484c616056700, 0x4c61602870020774, 0x4c68002527496c48, 0x4a077496c5ad5348, 0x1e015b153484c679, 0xad58484c68002528, 0x84c6894a077496c5, 0x252912077496c4]))) (.leaf (certificateNat [0x7496c3a0c61b4286, 0x478e831867600000, 0x3a0c670000081dd2, 0x50000081dd26fd1e, 0x2267491e3a0c6, 0x26c91e3a0c660000, 0x83182860000081dd, 0x6700000749bf478e, 0x77496c478fc3a0c, 0xd25b11e41cc66002, 0x1e3a0c660000081d, 0xb46000008e1d25b1, 0x2077496c478e8318, 0xdd255d1e3a0c6600, 0x11e454c660000081, 0xc660000081dd25b, 0x81df55b11e3a, 0x1dd2478e83185770, 0x78e8318516000008, 0x5c2860000081dd24, 0x7491e3a0c61])))
def rootStateRowsPart12 : Packed := (.branch (.branch (.leaf (certificateNat [0x749c15b1214788d7, 0x5b1214788d700207, 0x2342870024d81dd2, 0x7002077496c4851e, 0x281dd25b12d4848d, 0x26fd6c4848d70025, 0xe2345770025281dd, 0x370025281dd24851, 0x5281d6c4851e2343, 0x6c4851e234287002, 0x2123457800252749, 0x3a70000094a07749, 0x25281dd24848d15c, 0xdd24848d15c51700, 0x9212345760025281, 0x45770000081dd574, 0x25283a077492123, 0x4a074848d15c3370, 0x34570cc016000009, 0x345770000081d212, 0x25281dd2705212])) (.leaf (certificateNat [0x74921478e7318577, 0x478e731828700207, 0x318ac7001d25b121, 0x6002077496c4851e, 0x77496c484fc318ac, 0xf5b1213f0c670020, 0xc484c6600207749b, 0x66000008e1d26fd6, 0x81dd26fd64484c, 0xbf5b120478c67000, 0x1e31836700207749, 0x337002077496c485, 0x2076fd6c4851e318, 0x96c4851e3f0c6800, 0x51e3187370020774, 0x8c67002077496c48, 0x207749b85b12147, 0xe1f65b121478c660, 0x851e318336000008, 0xf0c67000008e16c4, 0x2387496c4851e3]))) (.leaf (certificateNat [0x81dd26916c484af7, 0x6716c484c6700252, 0x318af70025281dd2, 0x70025282a075b121, 0x75b121318af0cc01, 0x67496c484af70020, 0xc318af70025281de, 0x870025281d6c4851, 0x529356c484c62bc2, 0x6c484c62bc017002, 0x21318af70024d81d, 0x3470025281de95b1, 0x25281d6c484c62bc, 0x56c484c62bc28700, 0x96c484af70025274, 0x1770025281de974, 0x2527496c484c60a, 0xb121318af0a00170, 0xb121318177001d25, 0x18af80025281dd25, 0x94a07819d25b1213])))
def rootStateRowsPart13 : Packed := (.branch (.branch (.leaf (certificateNat [0x7496c3a0c6284287, 0x484c628457800252, 0x2a05770025281dd2, 0x70025281dd2484c6, 0x274921318a115c28, 0xc484c62845780025, 0x1318a8794a077496, 0x670025281dd25b12, 0x5281dd26116c484c, 0xd25b121318a18002, 0x212e0a1794a07809, 0xa170025281dd25b1, 0x2527ddd25b121318, 0xdd261d6c484c6700, 0x56c484c670025281, 0x43370025281dd262, 0x25281d6c484c629, 0xb121318a10cc2870, 0x84c6284338002525, 0x18a1894a077496c4, 0x94a07749c15b1213])) (.leaf (certificateNat [0x749976516c484c67, 0x5b12131833700207, 0x3180170025281d97, 0x700207749975b121, 0x7749945b154484c6, 0x25b1213185e80020, 0x13184f70025281dd, 0x670025281dd25b12, 0x52842077496c484c, 0x25b1213185e7002, 0x213185e60025281e, 0x28700000949f75b1, 0x2527496c484c6178, 0x96c551213185e800, 0x151484c6794a0774, 0x8bf700252905d25b, 0x25281dd25b12131, 0x5d25b159484c670, 0x56c484c67002529, 0x1828700252905d27, 0x252905d25b1213]))) (.leaf (certificateNat [0x9496c3186c0cc287, 0x3186c0cc28700000, 0xcc0170025281d6c, 0x70000081d6c3186c, 0x281dd25c16c3186c, 0x15b0c61b03370025, 0xc0cc2870025281dc, 0xc8002527496c3186, 0x5281dd27056c3186, 0xfc7496c3186c7002, 0x6c3186c60025281d, 0x6c70000081dd2709, 0x25281dd25b0c6310, 0x5d25b0c61b028700, 0xc61b00170025293, 0x86c70024d81dd25b, 0x25281de97496c31, 0x1dd25b0c61b03470, 0xb0c61b0287002528, 0xa019700252749d15, 0x2527496c3186c0])))
def rootStateRowsPart14 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd26b56c4848d7, 0x5b12123428700252, 0x23401700252749b1, 0x700207749b15b121, 0x281dd25b0f83188d, 0x5b1213188d70025, 0x12bc8d800252749a, 0xd70025281dd25b12, 0x528aa077496c4848, 0xd25b0af2346c7002, 0x1e2bc8d70025281d, 0x8d7002077496c485, 0x25281d6c551212bc, 0x6075b1212bc8d700, 0x4af2342870025293, 0xc8d8002527496c48, 0x4a077496c484c62b, 0x1dd26a16c4848d79, 0xb0ba2346c7002528, 0x345770025281dd25, 0x25281dd2484ba2])) (.leaf (certificateNat [0x809d25b121478c68, 0x5b11e420c6794a07, 0x478c670025281dd2, 0x7002077fdd25b121, 0x281dd26ed6c484c6, 0xe5b121478c670025, 0xe31858700207749a, 0x37002077496c4851, 0x75b16b4851e3183, 0x6c4851e318338002, 0xc60cc2870025281d, 0x338002525b121478, 0xa077496c4851e318, 0x56c4851e31833794, 0x96c484c670020774, 0x8c670025281df374, 0x25281dd25b12146, 0x49d15b121478c680, 0xb121478c67002077, 0x78c6700207801d25, 0x24c81dd25b1214]))) (.leaf (certificateNat [0x8bdd27056c484c68, 0x5b1213180f700252, 0x484c6800252749c1, 0x794a4d8be077496c, 0x2936077296c484c6, 0x27296c484c680025, 0x13183570025281dd, 0x670025281dd25b12, 0x5281dd17296c484c, 0xca5b121318017002, 0x6c484c6800207749, 0xc6694a2f81dd2745, 0x94a077496c474, 0xdd27456c484c6700, 0x1213181970022c81, 0x8287002528bdd25b, 0x2528b1d25b12131, 0x1dd25b1213180f80, 0xb1213180c7002528, 0x180f70025281dd25, 0x252869d25b1213])))
def rootStateRowsPart15 : Packed := (.branch (.branch (.leaf (certificateNat [0x94a075b121318437, 0x484c610c01600000, 0x484c670000081d6c, 0x70025281d926316c, 0x2916076496c484c6, 0x25b1213182870025, 0x1318287000009499, 0x170025281d925b12, 0x81d925b1213180, 0xd265d6c484c67000, 0x213184370025281d, 0xc670025281dd25b1, 0x25281dd263d6c484, 0xdc16496c484c6700, 0x96c484c670025281, 0x80170025281dd164, 0x207749925b12131, 0x49a05b1213183370, 0xb121318337000009, 0x1801700252749a05, 0x749a05b1213])) (.leaf (certificateNat [0x81dd25b1213182e7, 0x5b12131801700252, 0x318b5700207799d2, 0x70025281dd25b121, 0x281dfc73d6c484c6, 0xa7496c484c670025, 0xc484c680025281df, 0x1894a07749d17056, 0x7749c15b1213180, 0xd25b1213e8c66002, 0x21318c480000081d, 0xc670025281dd25b1, 0x25281dd26b16c484, 0x96c484c631001700, 0x14f484c670020774, 0x4c660025281dd25b, 0x81dd25b14e48, 0x496c4851c3182870, 0xb169484c68002527, 0xd0c660025281dd25, 0x94a077496c3]))) (.leaf (certificateNat [0x81dd25b121318636, 0x50d2131833600000, 0x484c670000081d6c, 0x7002077496c51943, 0x281dd25192131857, 0xc519213182870025, 0x13f4c68002527496, 0x2894a077496c5192, 0x5281dd25b1213187, 0xd25b121380c67002, 0x6c484c670025281d, 0x7170025281dd25d9, 0x25281dd25b121318, 0x96c484c61c828700, 0x4fd3187280025274, 0x8c6794a077496c48, 0x25281dd26e52138, 0x1dd25b121318ab70, 0xe554484c67002528, 0x84c670025281dd26, 0x25281dd26d96c4])))
def rootStateRowsPart16 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd26016c2346c7, 0x6011e3a08d600252, 0x3b08d60000081dd2, 0x70000081dd25b11e, 0x281dd26012123457, 0x25f56c4848d70025, 0x12342870025281dd, 0x6800252749805b12, 0x5281dd25b1212348, 0x77496c4848d7002, 0x6c4848d60025285a, 0x8670000094a15749, 0x2077496c4851e234, 0xd6c4848d21833700, 0x48d2180170025281, 0x46c7002077496c48, 0x25281dde7496c23, 0x1dde5b1213f48d70, 0xb1214788d7002528, 0x3457700207779d25, 0x25281dde749212])) (.leaf (certificateNat [0x81dd25b140484c67, 0x5312131857700252, 0x3183370025281dd2, 0x80025281d6c53121, 0x281dd24850a31857, 0x1428c615c3370025, 0xa3185780025281d2, 0x6894a077496c4850, 0x77496c55121428c, 0xd25b121428c6794a, 0x21428c6800252905, 0xc6794a077496c5ad, 0x252911d25b121428, 0xd6c48d2131833700, 0x8c60cc0170025281, 0x4c67002075b12142, 0x25281dd25b12348, 0x49d15b121428c680, 0x850a31801894a077, 0x18a08002077496c4, 0x2077496c4851e3]))) (.branch (.leaf (certificateNat [0x81d6c55121318937, 0x5b12131893700252, 0x24c0170025281dd1, 0x8002077496c484c6, 0x77496c484c62bc9c, 0x26796c3186c794a0, 0xe3c0c660025281dd, 0x770000081dd25b11, 0x5281dd2679213185, 0xd267954484c67002, 0x6c484c670025281d, 0x337002527499e661, 0x25281d9e5b121318, 0x9d25b12131821600, 0x121318af80000094, 0x8af794a077499e5b, 0x252749985b12131, 0x1dd266921318af70, 0xb121318ad7002528, 0x18ba7002528a9d25, 0x2528a9d25b1213])) (.leaf (certificateNat [0x7496c484c7318286, 0x3182807401700000, 0x318287001d25b121, 0x6002527496c484ca, 0x7496c484c931828, 0x1318280800170000, 0xc318287001d25b12, 0x17002527496c484c, 0xd25b121318280900, 0x6c484cd318287001, 0xc60a001800252749, 0x198000007496c484, 0x25281dd25b121318, 0xdd25b1213181d800, 0x121318b060025281, 0x40170000094a075b, 0x2077496c484c607, 0x1dd25b121328c670, 0xb121324c66002528, 0x182480000081dd25, 0x25281dd25b1213]))))
def rootStateRowsPart17 : Packed := (.branch (.branch (.leaf (certificateNat [0x81d213188d15c337, 0x3188d15c01700252, 0x3188d80020774921, 0x794a077496c55121, 0x281dd265d6c4848d, 0x25b1213188d80025, 0x12e08d794a07809d, 0xd80025281dd25b12, 0x77496c565213188, 0xd26916c4848d794a, 0x6c484c670025281d, 0x8d60025281dd25f9, 0x94a076416c484, 0xd6c484c624c33700, 0x88d0cc2870025281, 0x4338002525b12131, 0x4a077496c484c623, 0x49c15b1213188d89, 0x496c4848d794a077, 0x188b70025281de67, 0x25281dd25b1213])) (.leaf (certificateNat [0x81dd2484db318577, 0x484c615c56700252, 0x15c33800207749d1, 0x70000094a07484c6, 0x281d21344c615c33, 0x1318570cc2870025, 0x70cc287000009492, 0x170025281d213185, 0x81d21318570cc0, 0xd2484c6178577000, 0xc615c3370025281d, 0x2870025281dc1484, 0x25274921318570cc, 0xdd27052131857800, 0x9213185770025281, 0x85760025281de674, 0x81dd27092131, 0x1dd2484c615c5570, 0x851c318577002528, 0x185770025281dd24, 0x25292e07749213]))) (.leaf (certificateNat [0x8ba077496c3186c7, 0x5b121478c6700252, 0x484c670022e81dd2, 0x70025281dd25b160, 0x28b9d27056c484c6, 0x25b1213182870025, 0x1318c58002528b9d, 0x7794a2e81dd25b12, 0x5281dd2318c51b05, 0x6c318c51b0337002, 0xc51b02870025281d, 0xc67002527496c318, 0x25281dd25b13d484, 0x96c478e8318c5700, 0x145484c670020774, 0x8c570025281dd25b, 0x2077496c484fc31, 0x496c4850a318c580, 0x851e318c5894a077, 0x18c56002077496c4, 0x81d6c505213])))
def rootStateRowsPart18 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd15b121234337, 0x4848d0cc01700252, 0x4848d7002077496c, 0x70025281ddb7496c, 0x7749c15b12123401, 0x77496c4848d80020, 0x14708d7002529360, 0x870025281dd25b12, 0x52935d25b1212342, 0xd25b121234017002, 0x6c4848d70024d81d, 0x3470025281ddd749, 0x25281dd25b121234, 0x9d15b12123428700, 0x48d0a00f70025274, 0x207002527496c48, 0x2527496c4848d0a, 0x496c4848d0a02770, 0xb121234288002527, 0x341d70025281dd25, 0x25281dd25b1212])) (.leaf (certificateNat [0x5b121478c615c287, 0x5b121478c67001d2, 0x478c670020774997, 0x700207749b45b121, 0x181dd25b121478c6, 0xc55121478c660024, 0x1478c67000007dd6, 0x87002077056c5512, 0xd25b1544851e3182, 0x6c4851e318b87001, 0x1e420c6700207749, 0x2860000081dd25b1, 0x7496c47908318, 0x96c4851e31828700, 0x521478c680020274, 0x8c66002077496c56, 0x81dd25b11e3c, 0x1dd25b1213183760, 0xb121478c67000008, 0x1833800207749bb5, 0x81d6c4851e3]))) (.leaf (certificateNat [0x7496c484c62e8578, 0x55121318ba894a07, 0x318ba894a077496c, 0x794a07809d25b121, 0x281dd26996c484c6, 0xc484ce3183370025, 0x62e83380025281d6, 0xa894a077496c484c, 0x7749d15b121318b, 0xd25b121318ba794a, 0x6c484c6900252931, 0x6c8002528be07749, 0x2528be077496c318, 0xdd25b1613186c700, 0x56c3186c70025281, 0x287002528bdd270, 0x2528bdd25b0c61b, 0xb2077496c3186c70, 0xb1213a0c68002528, 0x94c6694a2f81dd25, 0x81dd25b11e3])))
def rootStateRowsPart19 : Packed := (.branch (.branch (.leaf (certificateNat [0x749a05b1213a0c67, 0x7496c3e0c6800252, 0x3187460000094a07, 0x60000094e077496c, 0x94a075b0c61d033, 0x25b0c61d00160000, 0x53187460000081dd, 0x670000081dd25b0f, 0x5281df27496c3e0c, 0xf17496c3e0c66002, 0x6c4e4f860000081d, 0x7660000094a07749, 0x81dd25b0f8318, 0xdd23e0f531857600, 0xf53182860000081, 0xc66000007496c3e, 0x94a077498a3e, 0x4a073e0c615c3360, 0xe0c615c016000009, 0xe0c670000081dd23, 0x25281dd25b1543])) (.leaf (certificateNat [0x809d25b121318288, 0x484c609801600252, 0xa0017000007496c, 0x7002027496c484c6, 0x281dd25b12131826, 0x25b1213180180025, 0xc484c6800207809d, 0x670025281dd26916, 0x5281dd25b161484c, 0xd26356c484c67002, 0x213183370025281d, 0xc680025281da45b1, 0xa077496c5ad59484, 0xd6c5652131833894, 0x5213183370025281, 0x8336002528296c56, 0x81d6c5692131, 0x1dd25b56c484c670, 0xb159484c68002528, 0x1801894a07749d15, 0x2077496c565213]))) (.leaf (certificateNat [0x949eb551213a0c66, 0x484e838cc6800000, 0x478e8694a077496c, 0x60000081dd25b139, 0x81ded5b11e3a0c6, 0x25b12139cc680000, 0x2484c660025281dd, 0x670000094a075b13, 0x528d6077496c484c, 0x6c484e7318337002, 0xe839cc680025281d, 0xc6894a077496c484, 0x81dd25b11e3a0, 0xdd26291e3a0c6600, 0x11e3a0c660000081, 0xc6600000889d25b, 0x81dd24c51e3a, 0x496c4811e3a0c670, 0xa0c61b4676002077, 0x186d60000081dd23, 0x81dd2550e83])))
def rootStateRowsPart20 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd24850a234577, 0x4850a23401700252, 0x2347e7002077496c, 0x7002077496c4851e, 0x81dd25b1212346d, 0xc4848d1b43360000, 0xe2346d70000081d6, 0xd7002077496c4851, 0x7749bf5b1214788, 0xd25b1214788d6002, 0x1e4248d7000008e1, 0x8d7002077496c485, 0x23a81dd25b121478, 0xd214788d15c33600, 0x51e2345770000081, 0x88d7002077496c48, 0x207809d25b12147, 0xddd25b1214788d60, 0xed6c4848d6000007, 0xcc2860000081dd26, 0x5b1214788d0])) (.leaf (certificateNat [0x7496c4851e318657, 0x5b11e318a2600207, 0x478c670000081dd2, 0x600207749755b121, 0x81d725b121478c6, 0x25b121478c670000, 0x73186d70021181dd, 0xd7002077496c484e, 0x77496c484fc3186, 0xd25b1213186d7002, 0x213186d6002077d9, 0x5770000081df55b1, 0x20774921478c61b4, 0x121478c61b428700, 0x121478c67001d25b, 0x87a7002077496c4f, 0x2077496c4851e31, 0x496c4851e384c670, 0xb121478c66002077, 0x9cc67000008c9d25, 0x207749bf4851e3]))) (.leaf (certificateNat [0x745bf5b121318af6, 0x484c62bc57800207, 0x3185770025281dd2, 0x60025281dd2484d5, 0x81dd5484c62bc57, 0x7484c62bc5770000, 0xf15c287002529360, 0x780025274921318a, 0x77496c484c62bc5, 0xd25b121354c6794a, 0x21318af80025281d, 0xaf60025281d6c551, 0x81d945b121318, 0xd6c484c62bc5e700, 0xd21318af70025281, 0x4af60025281d6c54, 0x94a076556c48, 0xb154484c62bc2870, 0x5121318af8002525, 0x18af894a077496c5, 0x94a077496c565213])))
def rootStateRowsPart21 : Packed := (.branch (.branch (.leaf (certificateNat [0x81de25b121318a17, 0x5b121318a1800252, 0x318a1794a07749b1, 0x800252749a05b121, 0x281dd25b1212bca1, 0x25b0e82bca170025, 0xf2845770025281dd, 0x370025281dd2484a, 0x5281d6c484af2843, 0x75b11c2bca16002, 0xaf2842870000094a, 0xa18002527496c484, 0xa077496c484c62bc, 0x96c484c62e8a1894, 0x4c6314a1894a0774, 0xc6794a077496c48, 0x25281dd25b0f83a, 0x1dd25b13e3a0a170, 0xb0c6284797002528, 0x18a170025281dd25, 0x25281dd2550e83])) (.leaf (certificateNat [0x81d6c484c615c338, 0x484c615c33700252, 0xcc0170025281d70, 0x7002075b12131857, 0x281dd25b1213185e, 0x47496c484c670025, 0x13185780025281dd, 0x7794a4d81dd25b12, 0x5281dd25a5213185, 0xd67496c484c67002, 0xc615c2880025281d, 0x17002527496c484, 0x1d25b121318570a0, 0x9d25b12131857800, 0x92131857794a0781, 0x4c690025290e0774, 0x25281dd25b15448, 0x1dd25b1213bcc670, 0x516c484c67002528, 0x183360000081dd26, 0x81d945b1213]))) (.leaf (certificateNat [0x81dd25b1533186c7, 0x5b1543186c700252, 0x1b03370025281e02, 0x70025281d6c550c6, 0x27496c550c61b028, 0x27496c3186c80025, 0xc3186c70025281e0, 0xc700000949f77496, 0x5281dff7496c3186, 0xd25b0c61b0266002, 0x593186c800000949, 0x3370025281dd25b1, 0x25281d6c564c61b0, 0xdd25b15a3186c600, 0x96c3186c70000081, 0x5870025281dd26b, 0x25281dd25b0c61b, 0x1d6c5acc61b03370, 0xb0c61b0338002528, 0xb03370000094a075, 0x25281d705b0c61])))
def rootStateRowsPart22 : Packed := (.branch (.branch (.leaf (certificateNat [0x94a076496c2346c6, 0x6b56c2346c600000, 0x2347460000081dd2, 0x60000094a077496c, 0x94a07748f823457, 0x25b0f82342860000, 0x13e08d700000949d, 0xd60025281dd25b12, 0x81dd25b11e3e08, 0x925b1214788d6000, 0x212345770000081d, 0x5760025281dd26c5, 0x949d268121234, 0xa076496c4848d700, 0x1212342860000094, 0x48d700000949925b, 0x25281dd26496c48, 0x49a05b1212343360, 0xb56c4848d7000009, 0x343360000081dd26, 0x81dad5b1212])) (.leaf (certificateNat [0x94a3a7d56c484c66, 0x7496c484c6800000, 0x318577002528ea07, 0x7002528ea0774921, 0x281dd25b164484c6, 0xa7496c484c670025, 0xc484c67002529363, 0x870025281dd272d6, 0x5281dd25b1213180, 0xd25b121478c67002, 0xc615c4c70023a819, 0x5670025281dd2484, 0x20774921478c615c, 0x9d14851e31857700, 0x51e3185770020774, 0x84c700207819d248, 0x25281dd25b12131, 0x496c4851e3185670, 0x5121478c68002077, 0x78c6794a077496c5, 0x2077496c54d214]))) (.leaf (certificateNat [0x891d25b161484c67, 0x7496c47cc6500252, 0x484c670000000224, 0x70025481dd25b161, 0x281dd25ad61484c6, 0x15b161484c670025, 0x131828700252749c, 0x66002527496c5852, 0x81dd25b162484c, 0xd25b16b484c68000, 0x6c484c6794a2f81d, 0xc660025292a07749, 0x94a077416c484, 0xe075b12131833800, 0x121318337002528b, 0xc0f7002528c2075b, 0x25281d6c484c60c, 0x1d6c484c60cc0170, 0x496c484c670022f8, 0x18337002528be0a7, 0x2528bdc15b1213])))
def rootStateRowsPart23 : Packed := (.branch (.branch (.leaf (certificateNat [0x749b15b121318578, 0x5b12131857794a07, 0x484c6800252749a0, 0x794a07749b15b154, 0x2749a05b154484c6, 0x26c56c484c680025, 0xc484b8694a07809d, 0x660000081dd26b56, 0x949f76496c484c, 0xd26816c484c67000, 0x6c484c6600252809, 0xc68000007ddd26b5, 0xa07749b15b159484, 0x9ad5b159484c6794, 0x16b484c680020774, 0x4c6794a07749b15b, 0x252749a05b16b48, 0x4a076496c484c680, 0x496c484c66000009, 0x84c670000081d946, 0x25281d9e6496c4])) (.leaf (certificateNat [0x81dd25b1213a8c67, 0x5b12131828700252, 0x484c680025274970, 0x70025282a077496c, 0x281dd25b121430c6, 0x25b1213182870025, 0x131801700252829d, 0x370020a81dd25b12, 0x5281de65b1213183, 0x6c484c60cc017002, 0x2131833800207705, 0x3370025281dd15b1, 0x25281e005b121318, 0x56c484c60cc28700, 0x8330a02470025274, 0xc288002525b12131, 0x4a077496c484c60c, 0x26077496c484c679, 0x56c484c69002528, 0x8c670025281dd27, 0x25281dd25b1214]))) (.leaf (certificateNat [0x5b1213a0c60cc017, 0x5b1213acc6700207, 0x3a0c680025281dd2, 0x794a07749c15b121, 0x281dfc749213a0c6, 0x25b121398c670025, 0x13a0c680025281dd, 0x6794a07749d15b12, 0x5281dee7496c484c, 0x6c484e8318288002, 0xc60a020700252749, 0x28800252749213a0, 0xa077496c484e8318, 0xdd2484e831820794, 0x96c484c670025281, 0x8018002528d20774, 0x2077496c484e831, 0x496c484fd3189c80, 0xb146484c6894a077, 0x84c670025281dd25, 0x25281dd25b12e4])))
def rootStateRowsPart24 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b121234017, 0x5fd6c4848d70021a, 0x2306c70025281dd2, 0x70025281dd25b08d, 0x281dd24848d23057, 0xc4848d2302870025, 0xd1b0577002527496, 0x860000094a077488, 0x949d22346c15c2, 0xd25b08d1b0577000, 0x6c2346c70025281d, 0x6c70025281e02749, 0x25281dd25b159234, 0xa075b08d1b033700, 0x46c0cc0160000094, 0x46c70000081d6c23, 0x25281dd27056c23, 0x1dd27456c2346c70, 0x346c0a0016002528, 0x346c7000007496c2, 0x25281e067496c2])) (.leaf (certificateNat [0x81d6c50521318a06, 0x484c62806d700000, 0x318a07002077496c, 0x6002077496c484fc, 0x8e1d25b121318a0, 0x1478c62805770000, 0x6280337002077492, 0x87002075b121478c, 0xd25b121478c62802, 0x6c541213186d7001, 0x50484c6700207749, 0xc6600207749bf5b1, 0x81dbf5b141484, 0x96c4c521478c6700, 0x51e3186460020774, 0x82860000081d6c48, 0x5b1414851e31, 0x496c50521478c670, 0x851e318337002077, 0x186d8002075b1504, 0x81dd25b1213]))) (.leaf (certificateNat [0x81d6c550c62bc6c7, 0x5b0c62bc6c700252, 0x1b02870025293607, 0x8002527496c318af, 0x77496c484e8318af, 0x25b137478c6694a0, 0x7478c640000081dd, 0x6500000002385b13, 0x81dd15b137478c, 0x6c484e2318af7000, 0xe8318af60025281d, 0xaf6002075b11e3f0, 0x81d54478e8318, 0x56c478e8318af600, 0x4e8318af70020774, 0x8af794a077456c48, 0x25281d6c5192131, 0x1d6c519213f4af70, 0xb121318af7002528, 0x84c66002528e6075, 0x94a075b1414])))
def rootStateRowsPart25 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b1213189a7, 0x7496c484c6700252, 0x484c660025287e07, 0x70000094a0774985, 0x281dd2484c627057, 0xc484c62702870025, 0x62849c8002527496, 0x1894a077496c484c, 0x778dd25b121318a, 0xe05b1212bca1694a, 0xc62849e80000081d, 0xc6894a077496c484, 0x25288e077496c484, 0xe077492131857700, 0x1213183370025288, 0x4c670025288e075b, 0x25281dd27196c48, 0x1dd25b1213181470, 0xb121318017002528, 0x18a080022381dd25, 0x25281dd25b1213])) (.leaf (certificateNat [0x81dd25b1213184d8, 0x484c613433700252, 0x1340170025281d6c, 0x8002077496c484c6, 0x281dd25b12131851, 0x2484c615c5170025, 0x61443370025281dd, 0x170025281d6c484c, 0x77496c484c61440, 0xd75b121318517002, 0x213185780025281d, 0x53894a0775dd25b1, 0xa077496c484c615c, 0xdd25b12131856894, 0x4c61583370025281, 0x82870025281d6c48, 0x2527496c484c615, 0x496b484c615c5670, 0x5d21318577002077, 0x185770025281dd26, 0x25290607749213]))) (.leaf (certificateNat [0x5b16b484c6314337, 0x484c631433800207, 0xcc2870025281d6c, 0x7002525b121318c5, 0x281dd25b121340c6, 0x15b121318c580025, 0x1318c5894a07749c, 0x5794a4d81dd25b12, 0x4b81dd25b121318c, 0xd25b121318c57002, 0xc6314347002077a5, 0x287002077496c484, 0x1d27456c484c6314, 0x96c484c60a018700, 0x4c63142880025274, 0x427794a077496c48, 0x2077496c484c631, 0x4a07748c61b05780, 0x70c61b0577000009, 0xb05770025281dd23, 0x25281dd7748c61])))
def rootStateRowsPart26 : Packed := (.branch (.branch (.leaf (certificateNat [0x81d805b121318337, 0x5b12131801700252, 0x3188680020774980, 0x70025281dd25b121, 0x285a077496c484c6, 0x57496c484c660025, 0x62bc8670000094a1, 0x670025281d6c484c, 0x77496c4851e3188, 0x6c484c6218337002, 0xc62180170025281d, 0x867002077496c484, 0x25281d6c484af234, 0x9d25b1213188d700, 0x1213188970025276, 0x48d700252869d25b, 0x25286a077496c48, 0x6a077496c3186c70, 0xb121438c67002528, 0x185770025281dd25, 0x25286a07749213])) (.leaf (certificateNat [0x5b121478c60a0247, 0x4851e318197001d2, 0x318207002077496c, 0x9002077496c4851e, 0x281dd25b121478c6, 0x262921478c670025, 0x1478c670025281dd, 0x6800252889d25b12, 0x5281dd25b150484c, 0xd25b131484c67002, 0x213186460025281d, 0x2860000094a075b1, 0x9496c50521318, 0xdd25b141484c6700, 0x1213183370025281, 0x8c680025281d6c54, 0x4a077496c5412147, 0x1dd25b1213186d89, 0xb12137cc67002528, 0x84c670025281dd25, 0x25281dd25d56c4]))) (.leaf (certificateNat [0x749c15b12144cc67, 0x4851331801700252, 0x44cc67002077496c, 0x70022f81dd25b11e, 0xf81dd25b1213186d, 0xa5b121478c660022, 0x1478c6600207749b, 0x6700000889d25b12, 0x3d81dd25b121478c, 0xcc5b121478c66002, 0x21478c670000081d, 0xc668be077496c551, 0x22f7056c55121478, 0xdd26f16c484c6600, 0x121478c670000081, 0x8c660022f749c15b, 0x22f7f1d25b12147, 0x496c4851e3182870, 0xb121478c680022f7, 0x84c6794a2f81dd25, 0x2528f6077496c4])))
def rootStateRowsPart27 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b10a3e0c67, 0x5b0f83186d600252, 0x3185760000081dd2, 0x60000081dd2478f8, 0x7496c478f831828, 0x7749bf3e0c660000, 0x83183370000094a0, 0x170025281d6c484f, 0x77496c484f83180, 0x925b1213f4c67002, 0x213f4c670025281d, 0x21700207749ad5b1, 0x25281dd26c56c531, 0x9ad5b121428c6700, 0x1213186d70020774, 0x86d600207749b15b, 0x81d925b12131, 0x49bf6c521478c670, 0x851e3d4c67002077, 0x18576002077496c4, 0x81d924851e3])) (.leaf (certificateNat [0x81dd25b121458c67, 0x7496c484c6700252, 0x484c670025293644, 0x70025281dd27396c, 0x281dd25b12131804, 0xc5ad213183380025, 0x60cc2870025281d6, 0x67002525b16b484c, 0x5281dd25bd6c484c, 0xfb7496c484c67002, 0x67484c670025281d, 0x1f70025281dd25b1, 0x2527496c484c60a0, 0xdd25b1213181f700, 0x4d13183380025281, 0x83370025281d6c48, 0x25281d6c484c62a, 0xb121344c60cc2870, 0xb121318338002525, 0x183360025281d705, 0x94a255b1213]))) (.leaf (certificateNat [0x81dd25511e3a0c67, 0x478e83185e600000, 0x3183360000081dd2, 0x50000081d54478e8, 0x2077cd543a0c6, 0xc5511e3a0c670000, 0xe3a0c66002077496, 0x66000007ddd25b11, 0x81dd26ed6c3a0c, 0x70478e8318336000, 0xe83183370000081d, 0xc67002077496c478, 0x207749c15b11e3a0, 0xdfc7491e3a0c6600, 0x51e3a0c660000081, 0x2060000081dd25a, 0x7491e3a0c60a, 0x1dd2478e83182060, 0xb0e83186d7000008, 0xa0c670025281dd25, 0x25281dd26fd6c3])))
def rootStateRowsPart28 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd274521234577, 0x234570a001600252, 0x2345770000074921, 0x80025281e0674921, 0x281dd25b12123457, 0x25b1212345170025, 0x12345770025281dd, 0x760025281dd25512, 0x949f7749212345, 0xd25ad21234577000, 0x8d15c2870025281d, 0x8d8002527496c484, 0x25281dd25b154484, 0xdd25b1212345e700, 0x1534848d70025281, 0x48d70025281dd25b, 0x25281e025b15448, 0x1d6c551212343370, 0x5121234287002528, 0x848d8002527496c5, 0x25281e027496c4])) (.leaf (certificateNat [0x7d96c4851e3f0c67, 0x478fc31833700207, 0x478c68002075b121, 0x7002077d9d25b121, 0xa81df67496c484c6, 0x24851e3185770023, 0x1478c67002077d9d, 0x68002077496c55d2, 0x77496c4851e424c, 0xbe5b121478c67002, 0x21478c6600207749, 0xc67000008e9f55b1, 0x23a7496c4851e424, 0x1214790931833700, 0x121478c68002075b, 0x85770023a81dd25b, 0x23a81dd24851e31, 0x496c59121478c670, 0xb121478c67002077, 0x78c670024d8e9d25, 0x207749cb5b1214]))) (.leaf (certificateNat [0x7496c484c62bc018, 0x6a16c484c6800207, 0x484c660025281dd2, 0x600000949d26a161, 0x94a2f6396c484c6, 0x26a16c3186c70000, 0x13a0c670025281dd, 0x650025281dd26a12, 0x2076391e3a0c, 0xd25b1213ccc67000, 0x21478c670025281d, 0x57700207749a85b1, 0x25281dd26a121318, 0xe02749a8484c6700, 0x96c484c670025281, 0x80160000094a0763, 0x81d8e5b12131, 0x1dd26396c484c670, 0xb121318337002528, 0x18ba80025281da85, 0x2528bdd25b1213])))
def rootStateRowsPart29 : Packed := (.branch (.branch (.leaf (certificateNat [0x81dd25b121318a18, 0x5b121310a1794a4d, 0x318a180025281dd2, 0x894a07749d15b121, 0x27496c484c628428, 0x1318a10a00170025, 0x1318167001d25b12, 0x670025281dd25b12, 0x52886077496c484c, 0xd26c56c484c69002, 0xf8318af70025281d, 0xaf70025281dd25b0, 0x252749a05b121318, 0x9b15b121318ba800, 0x121318ba794a0774, 0x4c680025281d925b, 0x4a2f81dd26c56c48, 0x4a07749613e0c669, 0x4961484c66000009, 0x84c670000094a076, 0x2528be076496c4])) (.leaf (certificateNat [0x8fa077496c484c67, 0x5b154484c6800252, 0x484c6894a4181dd2, 0x70025281dd25b153, 0x281dd25b1213185f, 0x5b1213183360025, 0x3484c670000094a4, 0x3700252901d25b15, 0x5281d6c54d213183, 0x6c55153484c68002, 0x54484c6894a07749, 0xc670025281e025b1, 0x949f75b154484, 0x96c5512131828700, 0x554484c680025280, 0x4c6894a077496c56, 0x4a077496c5ad5448, 0x1d705b154484c679, 0x84c60cc017002528, 0x84c67002075b1544, 0x25281dfc5b1544]))) (.leaf (certificateNat [0x7496c3186c0a0247, 0x3186c0a001700252, 0x1b0197000007496c, 0x70025281dd25b0c6, 0x281dd25b0c61b024, 0xc3186c0a00170025, 0xc3186c7002077496, 0x18002528b6077496, 0x81dd25b0c61b00, 0x6c4f9213a0c68000, 0x1e3a0c6694a07749, 0xc670000081d6c4cd, 0x25281d6c4cd213a0, 0x96c4ed213a0c6700, 0xc61e44d70020774, 0x87870025281dd25b, 0x25281dd25b12131, 0x1dd25b0c61e46d60, 0x511e318796000008, 0xe42860000081dd25, 0x7496c478c61])))
def rootStateRowsPart30 : Packed := (.branch (.branch (.leaf (certificateNat [0x7496c484ba234017, 0x5b1212e88d700207, 0x2346c7002528bdd2, 0x6002528be077496c, 0x81dd25b11e44c8d, 0x7749212345770000, 0x1234337002528be0, 0xd7002528be075b12, 0x5281dd27296c4848, 0x77496c4848d7002, 0x213188d8002528b2, 0x8d794a2f81dd25b1, 0x25281dd26c16c484, 0xa077496c4848d700, 0x51e3148d7002528b, 0x48d7002077496c48, 0x2077496c5ad2131, 0x49d15b1213148d70, 0x84c63148d8002077, 0xb057794a077496c4, 0x25281dd23188d1])) (.leaf (certificateNat [0x7496c4851e318288, 0x478c60a027700252, 0x3181c7001d25b121, 0x80025281dd25b121, 0x7819d25b121478c6, 0x25b121478c670020, 0x13185780024381dd, 0x770025281dd25b12, 0x5281dd2551213185, 0x6c484c615c287002, 0xc61344a700252749, 0x2870025281dd2484, 0x2527492131857128, 0xdd2484dc31857800, 0x4d43185770025281, 0xc3370025281dd248, 0x25281d21370c615, 0x4921370c615c0170, 0x84d3318577002077, 0x343370025281dd24, 0x25281d21318571]))) (.leaf (certificateNat [0x7496c484c603c017, 0x7496c484c6800207, 0x460c66002528b207, 0x80000094a077496c, 0xf8b2077496c484c6, 0x25b121318c5994a2, 0x13188070025281dd, 0x670025281dd25b12, 0x5281dd26056c484c, 0x77496c484c67002, 0xc62386c70025286e, 0x5770025281dd25b0, 0x25281dd2484c6238, 0xd6c484c623833700, 0x4c62382870025281, 0x4a08002527496c48, 0x4a077496c484c631, 0x1de25b121318c579, 0xc16c484c68002528, 0xdcc670025281dd26, 0x94a077496c3])))
def rootStateRowsPart31 : Packed := (.branch (.branch (.leaf (certificateNat [0x749ae6b56c484c67, 0x5b1213d4c6700207, 0x484c6700207749ad, 0x700207749b06b56c, 0x81dd25b1213183d, 0xc484c60f43360000, 0x13183d70000081d6, 0x6700207749ad5b12, 0x7815d26b56c484c, 0xd26b5a7484c66002, 0x213183370000081d, 0x3370000081dad5b1, 0x207749ad5b121318, 0xe037496c484c6600, 0x1213182870000081, 0x4c6800000749ad5b, 0x25281dd26b56c48, 0x26077496c484c670, 0xb56c484c67002529, 0x84c6700207749d16, 0x207819d26b56c4])) (.leaf (certificateNat [0x81dd25b121318597, 0x5a52131828700252, 0x318288002527496c, 0x700252935d25b121, 0xd7496c484c60a001, 0x77496c484c670024, 0x13180370025293a0, 0x690025281dd25b12, 0x5281dd27456c484c, 0xe97496c484ae7002, 0x21410c670025281d, 0xc660025281dd25b1, 0x94a427496c484, 0x5e87496c484c6700, 0x56c484c68002077a, 0x4c6794a077a5d274, 0x2528e1d27456c48, 0x1d27456c484c670, 0x496c484c68002529, 0x1cc670025281e007, 0x25281dd25b1214]))) (.leaf (certificateNat [0x749b95b121318287, 0x5b1213f4c6800252, 0x3e4c6794a07749b9, 0x7002528e5d25b121, 0x281dd25b121318bd, 0x25b163484c670025, 0xc484c670025281dd, 0x97002528e5d27056, 0x5281dd25b1213180, 0xd25b121318017002, 0x213f0c680023981d, 0x7370025281dd25b1, 0x25281dd25b121318, 0xa387496c484c6700, 0x1213183360000094, 0xc670000094a385b, 0x2528e1d25b1213f, 0x1dd2484fc3185770, 0x84fc318287002528, 0xf4c67002527496c4, 0x2528e1d25b1213])))
def rootStateRows : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch rootStateRowsPart0 rootStateRowsPart1) (.branch rootStateRowsPart2 rootStateRowsPart3)) (.branch (.branch rootStateRowsPart4 rootStateRowsPart5) (.branch rootStateRowsPart6 rootStateRowsPart7))) (.branch (.branch (.branch rootStateRowsPart8 rootStateRowsPart9) (.branch rootStateRowsPart10 rootStateRowsPart11)) (.branch (.branch rootStateRowsPart12 rootStateRowsPart13) (.branch rootStateRowsPart14 rootStateRowsPart15)))) (.branch (.branch (.branch (.branch rootStateRowsPart16 rootStateRowsPart17) (.branch rootStateRowsPart18 rootStateRowsPart19)) (.branch (.branch rootStateRowsPart20 rootStateRowsPart21) (.branch rootStateRowsPart22 rootStateRowsPart23))) (.branch (.branch (.branch rootStateRowsPart24 rootStateRowsPart25) (.branch rootStateRowsPart26 rootStateRowsPart27)) (.branch (.branch rootStateRowsPart28 rootStateRowsPart29) (.branch rootStateRowsPart30 rootStateRowsPart31))))) 84)
def rootStates (i : Nat) := if i % 2 == 1 then dagTrace rootMask rootStock 10 rootData i else readStateRow rootWireWords rootStateRows 10 8 (fun _ => match dagTrace rootMask rootStock 10 rootData i with | none => [] | some s => s.2.2) (i / 2)
def rootOffsetsPart0 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4301e0078002000, 0x86043021810c086, 0x13409a04d026810c, 0x268])) (.leaf (certificateNat [0xe1870c385dc2ee0b, 0xc38e1c70c3861c30, 0x87dc3ee1e70eb875, 0x710b]))) (.branch (.leaf (certificateNat [0x6d53699b4cda06c5, 0xdc46e236f1b74db2, 0xbecdf66fb37a9b9c, 0x37f1])) (.leaf (certificateNat [0x78dbc05dfeeff77f, 0xf1d78ebc75e36f1b, 0xe3ef1f78ebc75e3a, 0xbcfd])))) (.branch (.branch (.leaf (certificateNat [0x3491a20d10688344, 0x6a034f1a78d28692, 0xd8c6a63531a98d40, 0x1b18])) (.leaf (certificateNat [0x2229114852429214, 0x445222911488a445, 0x8d245d22e916c88a, 0x91a4]))) (.leaf (certificateNat [0xa8f547aa3d51ea8f, 0x524a8f547aa3d51e, 0xa5952aa935492a49, 0x54ba])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1990cc8650326193, 0x34419b0cd0668332, 0x6b83461a30d10688, 0xd70])) (.leaf (certificateNat [0x28013f9dfcefe7, 0x7003801c00e005, 0x1e0090048024012, 0x803c]))) (.leaf (certificateNat [0x8bc45da2ed1748ba, 0x17e8bf45f22f9178, 0x31918c8c046022fd, 0x4632]))) (.branch (.branch (.leaf (certificateNat [0x4fa27d13e89ec4f5, 0xa0e50728213e89f4, 0x430a1850c283941c, 0x2861])) (.leaf (certificateNat [0x473a3951ca8e1470, 0x907481a40d2068e7, 0x2aa923484a42520e, 0xa5cd]))) (.leaf (certificateNat [0xc6062fb1798bac5d, 0x8d8c6263131898c0, 0x1bd8dac6d636b1b5, 0x637b])))))
def rootOffsetsPart1 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xdd06e037019e0cc, 0x1ca0e506e83741ba, 0x3941ca0e50728394, 0x728])) (.leaf (certificateNat [0xf1c78dbc6de34f1a, 0xe3ef1f78fbc7de3e, 0xc85e42f207903c81, 0x7923]))) (.leaf (certificateNat [0x7be3df1ef8f7c7be, 0xf9e7c03e01efcf7e, 0xf48fa47d13e89f44, 0x3e91]))) (.branch (.branch (.leaf (certificateNat [0x43c21e10d0868433, 0x87843c21e10f0878, 0x10088043e21f10f8, 0x2201])) (.leaf (certificateNat [0x3539a9cd4e6a7352, 0x6ad3569aacd4e6a7, 0xd966cb3619b04d82, 0x9b2c]))) (.leaf (certificateNat [0xb665b32d996ccb66, 0x6d2b695b4ada56d2, 0xdb16d8b6c5b4ada5, 0x5b62])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2a31518a8c5462a3, 0x55e2a51528a8c546, 0xabc55e2af1578abc, 0x1578])) (.leaf (certificateNat [0x12889444a2251128, 0x25112889444a2251, 0x4e626b129894c4a2, 0x89cc]))) (.leaf (certificateNat [0x9964c3a61d30e987, 0x32c9964cb265932c, 0x65932c9964cb2659, 0x4cca]))) (.branch (.branch (.leaf (certificateNat [0x5c12e09704b765bb, 0xb9a5c92e31718b82, 0x754baa5d52e99734, 0x2eb1])) (.leaf (certificateNat [0x5e9af4d7a6bd35e8, 0xbf35f9afcd7e2bf1, 0x832c195f9afcd7e6, 0xb065]))) (.leaf (certificateNat [0xd1f68fb47da3cd1e, 0xa44d21690b485a3e, 0x4bda5cd2d696b489, 0x6983])))))
def rootOffsetsPart2 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x83041820c104082, 0x1120890440220110, 0x2441220910488228, 0x490])) (.leaf (certificateNat [0xeb575a3aa9d54ea8, 0xd6ceb675b3ad5d6a, 0xae1d6ceb675b3ad9, 0x75c3]))) (.branch (.leaf (certificateNat [0x7763bb1dd8eec776, 0xeec7763bb1dd8eec, 0xe04eee7763bb1dd8, 0x3c09])) (.leaf (certificateNat [0x879c3761bb0dd86d, 0x13d895c4261eb0f5, 0x2a713d89ec4f627b, 0xc54e])))) (.branch (.branch (.leaf (certificateNat [0x3b01d80ec07543aa, 0x7863bf1df8efc77e, 0xf4878a3c51e28f0c, 0x1fa8])) (.leaf (certificateNat [0x2a29514a8a527293, 0x5752ba9514a8a545, 0xb2657b2ba95d4aea, 0x964c]))) (.leaf (certificateNat [0xad956cab655b2ad9, 0x5caae5572ab655b2, 0xba55d2ae5572ab95, 0x574a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2211108884442221, 0x4d623d113889c44e, 0x9d44ea27513a89d4, 0x13a8])) (.leaf (certificateNat [0x7d83ec1ee0f707b, 0x11d08284141fa0fd, 0x246123090848423a, 0x8494]))) (.leaf (certificateNat [0x92b495a4ad24e927, 0x25c92d49624ad256, 0x4d126893249924b9, 0x49a2]))) (.branch (.branch (.leaf (certificateNat [0x5602b01580ac055e, 0xacc5662b31598ac0, 0x5b4ace5672b3959c, 0x2b69])) (.leaf (certificateNat [0x56aaae54e2a71533, 0xae5572ab955aead7, 0x5deae9573ab9d5ce, 0xabbd]))) (.leaf (certificateNat [0xcca6653321990cc8, 0x9a6cd3669b349994, 0x3619a6cd3669b34d, 0x66c3])))))
def rootOffsetsPart3 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x12b09584ac25412a, 0x27c13e09f04bc25e, 0x4f827c13e09f04f8, 0x9f0])) (.leaf (certificateNat [0xf5f7afbd7debef5f, 0xef8f7b7bcbde1ee4, 0xe11f08f827c03e01, 0x7c23]))) (.leaf (certificateNat [0x8234112081040820, 0x6683041820c1060, 0xfd07e83f41f20cd, 0x41fa]))) (.branch (.branch (.leaf (certificateNat [0x48623d91ec8f647b, 0x90c486243121890c, 0x2349184892449224, 0x2469])) (.leaf (certificateNat [0x3fc9fdcfee7f53fa, 0x801400a004ff67fb, 0x46823411a08d046, 0xa08d]))) (.leaf (certificateNat [0xbbd5deaef5774bba, 0x794bca5e52f0177a, 0xf49794bca5e52f29, 0x5e92])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2f51788bb85dc2ee, 0x5f82fc17e0be05ea, 0xc3461a30d17e0bf0, 0x1868])) (.leaf (certificateNat [0x17a8bd45ea2ed176, 0x31317c8be45ea2f5, 0x63231918c8c5c62e, 0x8c64]))) (.leaf (certificateNat [0x9ee4f727ad3be9df, 0x3e29f14f8a7c53dc, 0x809404a025012809, 0x5012]))) (.branch (.branch (.leaf (certificateNat [0x6423211908c7863c, 0xc86643321990cc84, 0x938c926493249924, 0x3311])) (.leaf (certificateNat [0x6bbb5ddaeed776bb, 0xd996ccb665b2ed97, 0xb5ad9b6cdb665b32, 0xb6dd]))) (.leaf (certificateNat [0xdc66e33719b8cdbf, 0xb90dc76e33719b8c, 0x75db98dcc6e4b725, 0x6ebb])))))
def rootOffsetsPart4 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x6303181880c4058, 0xcc06603301900c8, 0x1cc0cc0660330198, 0x398])) (.leaf (certificateNat [0xe5f72fb97dcbee5f, 0xcc8e6472fb97dcbe, 0x9a1ccae657323991, 0x7343]))) (.branch (.leaf (certificateNat [0x74e3a71d38e9c74e, 0xeba74f3a79d38e9c, 0xd7cebe75e3af1d74, 0x3af9])) (.leaf (certificateNat [0x7e4bf25f92fc97e4, 0xfe77f3bf9dfcefe3, 0xf007803c015fce, 0xc076])))) (.branch (.branch (.leaf (certificateNat [0x37e1bf0df86fc37e, 0x70c3861c28e14702, 0xe307123891c48e24, 0x1c60])) (.leaf (certificateNat [0x253929c94e4a7249, 0x4d726b935c9ae4a7, 0x9ca4df26f937c9be, 0x93f4]))) (.leaf (certificateNat [0xab25592ac5562aa5, 0x564ab25592ac9564, 0xaf557aab35592ac9, 0x55ea])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1d90ec87643b21d9, 0x3c41e20f087843c2, 0x7ac3d61eb0f587ac, 0xf58])) (.leaf (certificateNat [0x34819c08a043020, 0x7103781b40d6069, 0xfa07b03c81cc0e2, 0x8244]))) (.leaf (certificateNat [0x8df46f23791b88dc, 0x1d28e1470a3811be, 0x3b11d48ea474a3a5, 0x4762]))) (.branch (.branch (.leaf (certificateNat [0x5452939498a4a524, 0xa9654b2a5952ca96, 0x538a9854c2a6152c, 0x2a71])) (.leaf (certificateNat [0x4f3a79d3ba9c74e3, 0x9eb4f5a7ad3d29e7, 0x482a4151fa8953f6, 0xa905]))) (.leaf (certificateNat [0xc876423209902c7f, 0x916c89644b221910, 0x25592ac9564ab251, 0x64ab])))))
def rootOffsetsPart5 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xfb07d83ec1f60fb, 0x23611b08b845c22e, 0x47023611b08d846c, 0x8e8])) (.leaf (certificateNat [0xf467a33d15e8af32, 0xe92f497a4bd25e8e, 0xd31e96f4a7a53d29, 0x7a63]))) (.leaf (certificateNat [0x7ff3f71fb0fd67eb, 0x8004001ffcffe, 0x110008004002001, 0x4022]))) (.branch (.branch (.leaf (certificateNat [0x45922a91548aa455, 0x8c846422c91648b2, 0x1988cc4652329194, 0x2339])) (.leaf (certificateNat [0x38d9c6ce366ff37e, 0x7293919c8ce3671b, 0xe5a72d3969ca4e52, 0x9cdc]))) (.leaf (certificateNat [0xb8b5c52e29712b89, 0x716b8b5c5ae2d716, 0xe5d72eb975c9ae4d, 0x5cc2])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2cd1668b3459a2ca, 0x5a62d31698b4c5a6, 0xb545aa2d51698b4c, 0x16c8])) (.leaf (certificateNat [0x1568a4c522291147, 0x2af1578abc55e2af, 0x5662b31598ac4562, 0x8adc]))) (.leaf (certificateNat [0x9c14e0a70137e9bf, 0x3889c44e2270d382, 0x71d38e9c64e32719, 0x4e3a]))) (.branch (.branch (.leaf (certificateNat [0x6023011808bfc5fb, 0xc0c6063031818c04, 0x840c2060f3079834, 0x3081])) (.leaf (certificateNat [0x65cb2e5972cb765b, 0xcd966cb35d9aecb9, 0x9d2ce966cb3659b2, 0xb3a5]))) (.leaf (certificateNat [0xd5d6aeb561ab0d57, 0xad0d656b1b58dabc, 0x5c1ae0d6f6b4b5a1, 0x6b83])))))
def rootOffsetsPart6 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xac05602881440a2, 0x1580ac05602b0158, 0x31418a0c506102b0, 0x628])) (.leaf (certificateNat [0xed2767bb3dd9cecc, 0xdb4ed876bbb5dda8, 0xb89dc0ee076ebb75, 0x778b]))) (.leaf (certificateNat [0x7943ca1e50f28794, 0xf3e79c3ca1e50f28, 0xe88f447a13d09e80, 0x3d19]))) (.branch (.branch (.leaf (certificateNat [0x40d206903481a404, 0x81e40f207903c81e, 0x4c820410207903c, 0x20a1])) (.leaf (certificateNat [0x325992cc9663931c, 0x6653329934c9664b, 0xcca6653329994cca, 0x99a4]))) (.leaf (certificateNat [0xb115832c1960cb06, 0x628b1458a2c45622, 0xc61630b1858b2c59, 0x5942])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2841420a10508284, 0x5222901480a40508, 0xa445222911488a44, 0x1488])) (.leaf (certificateNat [0xd786bc32e1970ca, 0x2050fe86c43621af, 0x436205102881440a, 0x886c]))) (.leaf (certificateNat [0x9544aa254d2a4951, 0x2d49684b3a5552aa, 0x5c12dc96d4b6a5a9, 0x4b82]))) (.branch (.branch (.leaf (certificateNat [0x5932c99630b1858c, 0xb285932c9964cb26, 0x668b345982cb1650, 0x2cf9])) (.leaf (certificateNat [0x599acc5662b31598, 0xb3759aacd566ab33, 0x6a2b515a6ad3569a, 0xad4d]))) (.leaf (certificateNat [0xcf3679b3cd9ccce6, 0x9e8cf467a33cd9e6, 0x3d99eccf567ab3d1, 0x67eb])))))
def rootOffsetsPart7 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1640b205802c0160, 0x2ec1760b385902c8, 0x5dc2ee1760bb05d8, 0xbb8])) (.leaf (certificateNat [0xfae7d6beb1f56fab, 0xf74fba7dcbee1f5c, 0xf15f78fbc7ddbee9, 0x7e2b]))) (.leaf (certificateNat [0x89744421c90ca865, 0x13889c44da26d134, 0x28114089f44ea275, 0x450a]))) (.branch (.branch (.leaf (certificateNat [0x4a7253929c9464a3, 0x96c4b625612b0950, 0x2e49724b825c12d8, 0x2611])) (.leaf (certificateNat [0x42ba14d0a6851428, 0x88943ca1e50e6857, 0x116889444a225112, 0xa22d]))) (.leaf (certificateNat [0xbfc5fcafe57f2bf9, 0x80cc06603301980c, 0x71816c0b605b019, 0x61fb])))) (.branch (.branch (.branch (.leaf (certificateNat [0x31818c0c5862c316, 0x64e3261930c9464a, 0xc9c64e3271938c9c, 0x1938])) (.leaf (certificateNat [0x1c58e2c71636d1b6, 0x3a11d08e44722391, 0x7d63eb1f58f8474a, 0x8fac]))) (.leaf (certificateNat [0xa33513289544aa25, 0x47ea3451a28d1468, 0x9c54e2a715382991, 0x538a]))) (.branch (.branch (.leaf (certificateNat [0x6a23509a84d4067f, 0xd526a93519a8cd44, 0xaa4d526a93549aa4, 0x3551])) (.leaf (certificateNat [0x718b8c5c62e31718, 0xe5f722b915c8ae31, 0xd72e6f72fb97dcbe, 0xbaed]))) (.leaf (certificateNat [0xde26f0b785bc2de1, 0xbdedef6f7b78dbc6, 0x7bdbdedef6f7b7bd, 0x6f83])))))
def rootOffsetsPart8 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4d026813409a04d, 0xb005802c016009a, 0x1600b005802c0160, 0x2c0])) (.leaf (certificateNat [0xe2c715b8adc56e21, 0xc74e3871c38e1c58, 0x955c8ce3b71db8e9, 0x72fb]))) (.branch (.leaf (certificateNat [0x7113839c18e04702, 0xe9a74d3a69d30e74, 0xd34e9a74d3a69d34, 0x3a69])) (.leaf (certificateNat [0x7a1bd0de86f4179f, 0xf657b2bd85ec2f45, 0xf5efaf7d7bebdf2e, 0xbf15])))) (.branch (.branch (.leaf (certificateNat [0x3661b30d986cc363, 0x6ce3671b38d9c6ce, 0xdb86dc36d1b68d9c, 0x1bf0])) (.leaf (certificateNat [0x23c91ac8d6469234, 0x49324991e48f2479, 0x926493249924c926, 0x924c]))) (.leaf (certificateNat [0xa9a54caa61530a98, 0x53ea9e54f2a79536, 0xa91546aa1550aa7d, 0x5522])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1c50d706b835c1ae, 0x3921c90e2871438a, 0x7643b21cc0e48724, 0xec8])) (.leaf (certificateNat [0xb8044022011007, 0x3901b80dc06e017, 0x7e03f01f80ec076, 0x8104]))) (.leaf (certificateNat [0x8cb46523251928c6, 0x1a68d3469a34d196, 0x3711b88d446a234d, 0x46e2]))) (.branch (.branch (.leaf (certificateNat [0x5152881440a2050c, 0xa2e51528a9454a2a, 0x490a4251c28d1468, 0x2921])) (.leaf (certificateNat [0x4c3a5cd2e69734b9, 0x98d4c5a62d316989, 0x38e9c74d8a6a531a, 0xa71d]))) (.leaf (certificateNat [0xc6f637b1bd8dec6f, 0x8e8c73639b1cd8e4, 0x1f98fac7a63d31e5, 0x63f3])))))
def rootOffsetsPart9 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xe907483a01ce0e6, 0x1ea0f507a83d41ea, 0x3d81ec0f607b03d8, 0x7b0])) (.leaf (certificateNat [0xf287933c95e48f24, 0xe5af29794bca1e50, 0xcb9e5cf2e796bcb5, 0x7993]))) (.leaf (certificateNat [0x7d83eb1f58faa7d4, 0xfc07df3ef9f74fb2, 0xfa0fce7e03f01f80, 0x3f51]))) (.branch (.branch (.leaf (certificateNat [0x447223911c884442, 0x89844a224912488e, 0x1448a04502269130, 0x2291])) (.leaf (certificateNat [0x36b9b54d9e6cd366, 0x6e53729b8cdc66e3, 0xdfa6fd37e9becdca, 0x9bf4]))) (.leaf (certificateNat [0xb7b5bdaded6f6b6f, 0x6f8b7c5be2df16f6, 0xe25710b7c5be2df1, 0x5c4a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2ba1580ac055e2af, 0x5782bc15e0ae8574, 0xaf05782bc15e0af0, 0x15e8])) (.leaf (certificateNat [0x13a89d44ea27513a, 0x27f13f89e44f2275, 0x5162871428a14506, 0x8a2c]))) (.leaf (certificateNat [0x9a24d12665332999, 0x34e9a44d22691344, 0x6a93549a94d4a69d, 0x4df2]))) (.branch (.branch (.leaf (certificateNat [0x5e92f497a4bd25e3, 0xbe85ee2f717b8bd2, 0x7dcbe85f42fa17d0, 0x2fd9])) (.leaf (certificateNat [0x61ab0d583ec1960c, 0xc4361ab0d586ac35, 0x936c65621b10d886, 0xb2d5]))) (.leaf (certificateNat [0xd426a0b501a64d30, 0xa8cd456a2b511a86, 0x559a96d4a6a4b521, 0x6ab3])))))
def rootOffsetsPart10 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x94049824c124092, 0x1440a20510288128, 0x2881440a20510288, 0x510])) (.leaf (certificateNat [0xec27613af1d78eb8, 0xd88ec47613b09d84, 0xb29d94eca7653b29, 0x7663]))) (.branch (.leaf (certificateNat [0x7813c09e04f02781, 0xf087823c09e04f02, 0xe20f0e7863c29e14, 0x3c41])) (.leaf 0xc6062ab1558aa))) (.branch (.branch (.leaf (certificateNat [0x4002000ffc7fe3ff, 0x8004002001000800, 0x108084012001000, 0x2021])) (.leaf (certificateNat [0x2cf964cb265932c9, 0x625312972cb3e59f, 0xc7263931c98e4c72, 0x98e4]))) (.leaf (certificateNat [0xaef577abb55d8ae9, 0x5e6af3579abcd5e6, 0xc1960cb0557a2bd1, 0x5832])))) (.branch (.branch (.branch (.leaf (certificateNat [0x27513a89d44ea275, 0x50028013b09d84ec, 0xa105042821408a04, 0x1420])) (.leaf (certificateNat [0xa484ec276125092, 0x1630a7853c292149, 0x32a1670b385942c6, 0x8654]))) (.leaf (certificateNat [0x9444a2250d268934, 0x2a09504a8251528a, 0x5412a09504a82541, 0x4a82]))) (.branch (.branch (.leaf (certificateNat [0x5832b995b8adc56d, 0xb1658b2c21610b08, 0x62cb1658b2c5962c, 0x2c61])) (.leaf (certificateNat [0x583ac1d60ab05577, 0xb09583ac1d60eb07, 0x622b0f586ac3561a, 0xac45]))) (.leaf (certificateNat [0xcdc66e33659b0cd8, 0x9becdf66fb3719b8, 0x3999ccce6670337d, 0x6733])))))
def rootOffsetsPart11 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x15b0ad856c27c13e, 0x2b815c0ae056c2b6, 0x5802c01600ae0570, 0xb00])) (.leaf (certificateNat [0xf877c33e15f08f84, 0xf3ef9f7cf3e69f10, 0xeadf56fab7d5be85, 0x7d5b]))) (.leaf (certificateNat [0x84f427a13d09c83f, 0xc0850428213d09e, 0x1910c88604302181, 0x4322]))) (.branch (.branch (.leaf (certificateNat [0x4912489244922491, 0x93c49424a1248924, 0x28493c49e24f1278, 0x2509])) (.leaf (certificateNat [0x413a09d04e827413, 0x851415a0ad052827, 0xa2851428a1450a2, 0xa145]))) (.leaf (certificateNat [0xbdb5edaf4d7a6bd2, 0x7cebdb5edaf6d7b6, 0xf9d7cebe75f3af9d, 0x5fca])))) (.branch (.branch (.branch (.leaf (certificateNat [0x30d1868c3461a30d, 0x61a30d1868c3461a, 0xc5862c31618a8c38, 0x18b0])) (.leaf (certificateNat [0x19d8cd466a33519a, 0x34319e8cf467633b, 0x6d63691b28d1468a, 0x8db4]))) (.leaf (certificateNat [0xa085042819404a02, 0x42ca1650b2821410, 0x89544aa2550b2859, 0x512a]))) (.branch (.branch (.leaf (certificateNat [0x663331998ccc6663, 0xcc6663331998ccc6, 0x9eccf667b33b198c, 0x33d9])) (.leaf (certificateNat [0x6fcb7e5bf2ddf6db, 0xe13709b83dbf2df9, 0xc5ae13709b84dc26, 0xb8c5]))) (.leaf (certificateNat [0xdd76ebb75dbaedd7, 0xbb0dd76ebb75dbae, 0x785bc2de16f0b761, 0x6f0b])))))
def rootOffsetsPart12 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x7403a01d00e8073, 0xfe07403a01d00e8, 0x2041000800400200, 0x408])) (.leaf (certificateNat [0xe6a73539a9cd0e68, 0xce4e7073839c1ce0, 0x9ddce6e7373939c9, 0x749b]))) (.branch (.leaf (certificateNat [0x7603b01d80ebe75f, 0xec87643b09d84ec2, 0xda0ece7673b31d90, 0x3bb1])) (.leaf (certificateNat [0x848c1e608701f80f, 0xa7853c29e147091, 0x1830c1860c2f614f, 0xc306])))) (.branch (.branch (.leaf (certificateNat [0x3911c88e4072038c, 0x7423a11d08e84742, 0xe9c74e3a71d20e90, 0x1d50])) (.leaf (certificateNat [0x27e93f49fa4fd27e, 0x5132889444a224fd, 0xa4e527293949ca26, 0x949c]))) (.leaf (certificateNat [0xac2560aaf557aabd, 0x58cac6562ab09584, 0xb61592ac95642b21, 0x56ca])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1f80fc07e03f01eb, 0x42421210907e03f0, 0x88442a2121090848, 0x1108])) (.leaf (certificateNat [0x4d826c136091048, 0xbd05d82a41520a5, 0x18e0c7063831c17a, 0x8324]))) (.leaf (certificateNat [0x91f48a24511e48ec, 0x23e91f48fa47d23e, 0x49923e91f48fa47d, 0x493a]))) (.branch (.branch (.leaf (certificateNat [0x5572ab953ca9e54e, 0xab05572ab955caae, 0x578abc55e2af1560, 0x2af1])) (.leaf (certificateNat [0x521a905482a41520, 0xa55529a94d4a6a43, 0x4b6a5952ca9654aa, 0xa96d]))) (.leaf (certificateNat [0xcbb64b325992ac95, 0x982cbf65fb2fd97e, 0x321990cc1660b305, 0x6643])))))
def rootOffsetsPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x11e08f047823a11d, 0x2461220908484242, 0x49824c1250928494, 0x950])) (.leaf (certificateNat [0xf4d7a6bd35e9af4c, 0xeb8f5c7ad3d35e9a, 0xd7debef5f7aebd75, 0x7afb]))) (.leaf (certificateNat [0x81940ca061008804, 0x3881c40ca065032, 0x7903881c40e2071, 0x40f2]))) (.branch (.branch (.leaf (certificateNat [0x468233919c8ce467, 0x8f046923491a48d0, 0x1e88f447a23c91e4, 0x23d1])) (.leaf (certificateNat [0x3aa9d54eaa73739b, 0x7733ad9d6ceb6757, 0xfea7e53f29f8cf86, 0x9fd4]))) (.leaf (certificateNat [0xb9e5cf2e79732b98, 0x752ba95d42e7d73e, 0xee9752ba95d4aea5, 0x5dd2])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2dd16e8b745b22d9, 0x5c62e31718b8c5ba, 0xbb85d02e81740b8c, 0x1770])) (.leaf (certificateNat [0x1698b4c5a62d315b, 0x2e11698b4c5a62d3, 0x5d22e11708b845c2, 0x8bac]))) (.leaf (certificateNat [0x9ce4e727393989cc, 0x3b69db4eda76d39c, 0x77d3be9db4eda76d, 0x4efa]))) (.branch (.branch (.leaf (certificateNat [0x61830a9848c24610, 0xc3a61d30c9864c30, 0x8ecc7663a30e9874, 0x31d9])) (.leaf (certificateNat [0x681b40da06ceb675, 0xd1968cb465a06d03, 0xabed3368fb47da3a, 0xb5dd]))) (.leaf (certificateNat [0xd816bf35f9afad7d, 0xb0cd856c2b609b02, 0x6fdb64db26d8b639, 0x6dfb])))))
def rootOffsetsPart14 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc6063031818a0c5, 0x1920c9064832418c, 0x3301980c90648324, 0x660])) (.leaf (certificateNat [0xef477a3bd1de4ef2, 0xdfcefe77f3bd9de8, 0xbfddfeefe77f3bf9, 0x7803]))) (.leaf (certificateNat [0x7a93d49ea0f4c7a3, 0xf767b03d71eb0f56, 0xef0f787bc3de1ef0, 0x3df1]))) (.branch (.branch (.leaf (certificateNat [0x42120b105882a414, 0x8424212109084842, 0x888444212109084, 0x2119])) (.leaf (certificateNat [0x33799bccde669334, 0x6833419a0cd0666f, 0xd4a6a33429a14d06, 0x9a94]))) (.leaf (certificateNat [0xb29594aca5652b29, 0x672b3959b2cd966c, 0xd956cab655a7ace5, 0x5b2a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2921490a44522291, 0x54629614b0a50528, 0xa8c5462a31518a8c, 0x1518])) (.leaf (certificateNat [0x113889c44e22710d, 0x22b11488a444e227, 0x49e24f12788c4462, 0x893c]))) (.leaf (certificateNat [0x9744ba25d12e2970, 0x2fa97d4bca5e12f0, 0x6112fc97e4bea5f5, 0x4c2a]))) (.branch (.branch (.leaf (certificateNat [0x5a32d1967cb3e59f, 0xb685b42d8168cb46, 0x6dcb6c5b62da16d0, 0x2dd9])) (.leaf (certificateNat [0x5b7adbd6b2b575a9, 0xbb95dcae856e6b73, 0x79ebb95dcaee5772, 0xaf45]))) (.leaf (certificateNat [0xd0267fb3fd9facfd, 0xa18d04682340da06, 0x479a3cd0d686b431, 0x68f3])))))
def rootOffsetsPart15 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1870bb85dc2ee177, 0x3101880c3861c30e, 0x6243121890c48624, 0xc48])) (.leaf (certificateNat [0xfcd7e63f31f98fc7, 0xfc4fe17e7bf3df9c, 0xf95fc8fe47f13f89, 0x7f2b]))) (.leaf (certificateNat [0x8a745322951448a2, 0x15e8af453a29d14e, 0x2bd15e8af457a2bd, 0x4582]))) (.branch (.branch (.leaf (certificateNat [0x4e927493a49d24e5, 0x9d84ec27613b09d2, 0x3d09e84f127893c0, 0x27a1])) (.leaf (certificateNat [0x455a27d13e88d446, 0x8b1458a2b51568ab, 0x19a8cd466a335162, 0xa385]))) (.leaf (certificateNat [0xc4a6243121890c45, 0x8aec5762bb131896, 0x1758bac5d62eb15d, 0x62eb])))) (.branch (.branch (.branch (.leaf (certificateNat [0x33619a8ca464e327, 0x66c33619b0cd866c, 0xcdc66c33619b0cd8, 0x1a20])) (.leaf (certificateNat [0x20090048024011f5, 0x41520a905482a401, 0x85242920a905482a, 0x90a4]))) (.leaf (certificateNat [0xa7253929c54e2a71, 0x4e6a7253929c94e4, 0xa154eca7653b29d9, 0x542a]))) (.branch (.branch (.leaf (certificateNat [0x6b03581ac0d546aa, 0xd6e6b73589ac4d62, 0xb14d8a6c53629b14, 0x3629])) (.leaf (certificateNat [0x76ebb75db6ed975d, 0xee5771bb75dbaedd, 0xdfaee9774bba5dca, 0xbbf5]))) (.leaf (certificateNat [0xe01700b7fdbe2df0, 0xc10e087043821c02, 0x829c14e097043821, 0x705b])))))
def rootOffsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch rootOffsetsPart0 rootOffsetsPart1) (.branch rootOffsetsPart2 rootOffsetsPart3)) (.branch (.branch rootOffsetsPart4 rootOffsetsPart5) (.branch rootOffsetsPart6 rootOffsetsPart7))) (.branch (.branch (.branch rootOffsetsPart8 rootOffsetsPart9) (.branch rootOffsetsPart10 rootOffsetsPart11)) (.branch (.branch rootOffsetsPart12 rootOffsetsPart13) (.branch rootOffsetsPart14 rootOffsetsPart15)))) 13)
def rootEdgesPart0 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x8a3824004100003f, 0xcbb856cf22024d07, 0x74ac459e9223768c, 0x7ab831bdc95d04c9, 0xddce1d6dd4e96186, 0x4e13])) (.leaf (certificateNat [0x482ae244df3224f8, 0x2238e81684490966, 0x816a449104a486be, 0x91509486be223ce, 0x248b8aa4584c16c2, 0x8902]))) (.branch (.leaf (certificateNat [0x2162212b82095a0c, 0x874840840084af72, 0xc5e24d460221558c, 0x14b32d258964e949, 0xf21b9f52d0e88dc6, 0x42d3])) (.leaf (certificateNat [0x615c530b2992c121, 0x84e88985c2a67413, 0x16e47a6e13a4f092, 0x5b8f7c60aada9296, 0x9e17b3278a42ceb1, 0xc1c1])))) (.branch (.branch (.leaf (certificateNat [0x12ea40970c029a48, 0x864c404c00825ec0, 0x44ceb02663a13093, 0xc2637f1343e09897, 0x2132ae0990984d34, 0x26b6])) (.leaf (certificateNat [0x5650983d04159212, 0x68b8e8f226169e22, 0x2968859eb3d5659e, 0x6acc5d550ac2b394, 0xad66bfab49f15a2e, 0x9258]))) (.leaf (certificateNat [0xa9c345b0960dcc7a, 0x1ba298dcefe6d474, 0x2d867468d2203f08, 0x507f22375a55ba91, 0xab471d0c68ce4024, 0x69a3]))))
def rootEdgesPart1 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x8781d4384e812263, 0xc1191606a871393d, 0x208a30fc4f84e24, 0x313a5b890ac44596, 0xd86733c30d9a0d0c, 0x1116])) (.leaf (certificateNat [0x33e1d27d4c443e20, 0x1615a53f0b09f649, 0x9207219f78b4fcbe, 0x29fc1516189a7ea9, 0x34001e834c893e03, 0x9fd4]))) (.leaf (certificateNat [0x2e5c8173a98b992e, 0x175330b992c5d192, 0xbac0e5d3662e930, 0xa5893a29c1107b44, 0x6aeb2d96dd60bae7, 0x5616]))) (.branch (.branch (.leaf (certificateNat [0x19f210e8f007452c, 0xe9f0074d2c3a572, 0x752b43ab4e19f95, 0x43b19c1d7480eb5b, 0x21d5480d00a875f7, 0x3ac7])) (.leaf (certificateNat [0xa0025ee051771c7b, 0xea8d63450b079f4f, 0x728ad966467dc7ad, 0x4b907c5b539e741b, 0x3514be1b056022e7, 0xb921]))) (.leaf (certificateNat [0xbfa91026410c6f14, 0x5fdd60fec7447f24, 0xfead08fd60b1cad, 0x509a103ff431fd9a, 0xa9330c6004530002, 0x7c61]))))
def rootEdgesPart2 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x5616c2acae04a4f, 0xc2d8ea1667408631, 0x615a8703c3f8191e, 0xb85185ba7c2bd1, 0xd826adc2fd6217ab, 0x585])) (.leaf (certificateNat [0x10d8225aa012d2b8, 0x25d4e92dc6296d22, 0x12e89297348cb7a4, 0xd9777c2bf34a5d96, 0xa4b811087010c7af, 0x9713]))) (.leaf (certificateNat [0x2e228d7013a9fc79, 0x558d86aa0c15d558, 0x6b90d95ad67aceb3, 0xf5e17caed3e173db, 0xbabe42d59612a62f, 0x5ae8]))) (.branch (.branch (.leaf (certificateNat [0x18b488c4a40630f8, 0xc21b060e9c31aa6, 0x860e441a010184c8, 0x30d7c1862c0c2ce, 0xc1882c0c20883422, 0x3117])) (.leaf (certificateNat [0x9d913eca852d6020, 0xea60eb5267479a2b, 0x75ec9f80b43a5f1e, 0xfb3958d9a2c2c594, 0x1ce2c2e4da12cb0f, 0xb329]))) (.leaf (certificateNat [0x3b3181d95b0ee8a0, 0x1bf8881182077690, 0xe94a17783cba01d, 0x876f7c3b3b99d796, 0x2b7f88023410ef47, 0x2961])))) (.branch (.branch (.branch (.leaf (certificateNat [0x8b91e4744e83965a, 0x874d603a49d1cf48, 0x43acf81d4750e631, 0xc1d5970e84547361, 0x20bc0445a9683af4, 0x1dc2])) (.leaf (certificateNat [0xd49b6a0a99eb1ac7, 0x2aa9d754ee7a986d, 0xf4e8feab37cd583e, 0x79148ab25c2e9e5f, 0x7d4fc8ea664536f1, 0xaad9]))) (.leaf (certificateNat [0x3303e1945b4c9cb0, 0x5971c8cc34c65f93, 0xc3f2445f41033184, 0x611453171d0a68a, 0xb323e18958cc90b, 0x6439]))) (.branch (.branch (.leaf (certificateNat [0x1a7950fdf00794e4, 0xffae8822d03cb4e, 0x8634441c4101a80c, 0x436c489a8a40e7ce, 0x62013e0f61cc798e, 0x3de9])) (.leaf (certificateNat [0xd1e1d1ea0ac5c625, 0x2762157b4f84ca3c, 0x17b114bd7305edd3, 0x1bdd14b698804ac1, 0xa3d4956f8088f503, 0xaac3]))) (.leaf (certificateNat [0x853082200270fe0f, 0xe20c9f1044b21510, 0xb11a7473b311bb16, 0x78883fc439ee240e, 0x844928e2453e91a8, 0x8975])))))
def rootEdgesPart3 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x20b900fdc807b38, 0x4104c207e4403910, 0x8eb40447c01eb0, 0x404a270261101127, 0xa825b141416009e7, 0x4d8])) (.leaf (certificateNat [0x5f882435f0edee6, 0xa524fd1324494815, 0xa930c190e583b827, 0xa94b81494b963899, 0x83b898253e9929b3, 0x94a4]))) (.branch (.leaf (certificateNat [0xa84c2d3f98aa54b1, 0xd49646a33175148a, 0x3b40852fa62964b, 0x54f2222750c53a04, 0xe27a2593d4e89dc5, 0x4f64])) (.leaf (certificateNat [0xaecc66e59f1882c2, 0xc9241228608be69e, 0x68202b6e91017583, 0xbab422d29111ed46, 0x3d8498e064ae9bc4, 0xb273])))) (.branch (.branch (.leaf (certificateNat [0x13a318b156055492, 0xb1e9852f0a2c67c, 0x857a9c2ca0816483, 0x2ab6015f240b309, 0x6168300b3d6859b2, 0x2d16])) (.leaf (certificateNat [0x56f492c209160d4c, 0x5a9c881fa20b0a68, 0x35a67471230d6216, 0x94bb60d422c1e592, 0xd570c9abf1f15eae, 0xaff9]))) (.leaf (certificateNat [0x390271c7598e3914, 0x1c9588e461071e8a, 0xe4d1472484393dd, 0x108504393311c902, 0x33969d1cac40e521, 0x70c4]))))
def rootEdgesPart4 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xac98056e282b314, 0x5a4642942615b48, 0xa2da74165250b591, 0x81665d0b72c05a90, 0x60b645459dfc2def, 0x170a])) (.leaf (certificateNat [0x5059f68d8b346a4d, 0x561d8b432b9a3058, 0x14707ca37a6487c5, 0x4a82ab4411037c4, 0x6d1db068e96b47ab, 0xa3c6]))) (.leaf (certificateNat [0xb0745582e12c26f8, 0x7cc10c252d3e490, 0x4c02442821aaff88, 0x1606583021d1808c, 0xc302b6580d9ac00c, 0x35e2]))) (.branch (.branch (.leaf (certificateNat [0x989080a941e39209, 0xce8c8a72e4432119, 0xe6ac553e02798212, 0x43e4339dc98cf88a, 0x39799ecfa8ea7cc7, 0x3704])) (.leaf (certificateNat [0x3651d0484893a915, 0x6ed96b464b0ba245, 0x35f6e58106ca62b3, 0x4bb7a65da4ea53e4, 0x25dd2e2ea219710b, 0x1222]))) (.leaf (certificateNat [0xc8a1d6404e8e6462, 0xe391171a8874873d, 0x327cb092d51c90a7, 0x35655da8a2de51d6, 0x3c9b36e3d98f1d8c, 0x9507]))))
def rootEdgesPart5 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x7db983d5a41f4b0, 0x3da2c16f090fc7c, 0x1f2e40f76807ed3, 0x90f8308759101c04, 0xc080b904010a1fe7, 0x1047])) (.leaf (certificateNat [0x4c822a65d1339474, 0x26f9b5376b078249, 0x939b4c9cb934e63e, 0x8b9244e4b918210, 0xa94d0c673c521982, 0x9761]))) (.leaf (certificateNat [0x2aec515fa18aa708, 0x15fd98aa8e4581cc, 0x8a66441e8102c036, 0xd50342ac19e5618e, 0xcac22d562560b0e9, 0x5855]))) (.branch (.branch (.leaf (certificateNat [0x1b6530d9e2c6c314, 0x4d5c40356083548a, 0x6b2742b9311ac16, 0x835e2c1adbe0d696, 0x29b1110d50403580, 0x3633])) (.leaf (certificateNat [0x45cc5272a2acbd09, 0x2d66316b4dca75a8, 0x21e08b5d925ad24, 0xdb613a54e111ae44, 0xd99a460c90ab5e7, 0xb625]))) (.leaf (certificateNat [0x3db311dea40ef374, 0x1e2228f0f687b76e, 0x582557032204908, 0x879673389339e396, 0x4849821ec698f40f, 0x2050])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1129305949036094, 0x89e403a4c02262c, 0x84573822a60114ad, 0x817f801171608b49, 0xe1189608c0983104, 0x1f8a])) (.leaf (certificateNat [0x5311583bc894b836, 0x4e712b5447d6983a, 0x5546f8a95733c627, 0xca9d9748fc869da1, 0x5011f2a98215494, 0xa6a6]))) (.leaf (certificateNat [0x3522c1a89428c085, 0x9a99f0d4ae669f69, 0xd3b206a7a635045, 0x407010351b91a85a, 0x2354a15a88c2d284, 0x6aa7]))) (.branch (.branch (.leaf (certificateNat [0xa2c2750fa008a315, 0x1165c88b32c45a90, 0x88382045d6822e63, 0xd45f3a2141687388, 0x521fb19185608c09, 0x4627])) (.leaf (certificateNat [0x99083010258060e, 0xb01894db444c0513, 0x49a485a433a60393, 0x567084e04be30217, 0x46064c235e293bb1, 0x1330]))) (.leaf (certificateNat [0x46645124cf318e49, 0x1d20c0e8e9c8cd90, 0xa15a0874a4e3a4a7, 0x58d61046a8452201, 0x545d21a2b0890c82, 0x8d84])))))
def rootEdgesPart6 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x43e00158c006ba, 0x8040e80164e00a25, 0x4022b000f430061e, 0xc00e7f0093e00357, 0x2005098054100274, 0x192])) (.leaf (certificateNat [0xc93a76468e8ed262, 0x24c19925ec192e5a, 0x17208934a6499ce, 0x891b3a4499124c44, 0x144a0802e811264f, 0x76a3]))) (.branch (.leaf (certificateNat [0xa31910abc643aa20, 0x9341129527447631, 0x96c9d47d48a68a2, 0x94d47c269ba93496, 0x422ec212862a8b90, 0x4d64])) (.leaf (certificateNat [0xdc92c1370f549a74, 0x59ddfcbacc55d65c, 0x45d40ec33a64b145, 0x47b32509f0830d42, 0xf5c9ac2060f549c7, 0x9e47])))) (.branch (.branch (.leaf (certificateNat [0xcb820a3d705124c, 0x4a4d605247429122, 0x51e7c28a262b530, 0xc2916214c040a305, 0x2142a20a6c2051a7, 0x2926])) (.leaf (certificateNat [0xb292d6ba5615d074, 0x2bbe315d0dc9bf60, 0x959c446a21007c02, 0x8af2725789e6a18e, 0x457ad3249e135e8f, 0xf90]))) (.leaf (certificateNat [0x379c81bc9b057060, 0xae4c0de9746efb4, 0x8576246f19037836, 0x2b930378c51bc22, 0xd15e0c5bd84a1042, 0x6f73]))))
def rootEdgesPart7 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xaa92c7f48833a33, 0xc678b42c64f15627, 0xa43a74202318e296, 0xf1713d8b21e888ce, 0x98ec21c7290c2e67, 0x2054])) (.leaf (certificateNat [0xac2b1686d614329d, 0x6871f1434d9a1766, 0xd43d4ca1d9d485c5, 0xa0d9225100a99184, 0x85021e9a08e93604, 0xa215]))) (.leaf (certificateNat [0xfe0847c440bee09, 0xad866bf02727e13, 0x6c284f5fc2731591, 0x56453a31898cc00b, 0xfb0b9ed130f4c967, 0x6193]))) (.branch (.branch (.leaf (certificateNat [0x1e2990f09f0702cd, 0xe44e8618441b610, 0x792f8382669e0ac, 0x3923a1869106dc4, 0xdc020f25f0784b, 0x30e1])) (.leaf (certificateNat [0x59cb6e0dd9eb76c7, 0xeee1f376af8bab73, 0x73a5179478ab32c2, 0xcbb99ddd84badae4, 0x8b63080474117774, 0x7a31]))) (.leaf (certificateNat [0x24130601560fc296, 0x205a98fdd1a8117c, 0xf03a112090484f02, 0xb82a3ac131d0dc49, 0x8417a8e0b13e90a7, 0x8335]))))
def rootEdgesPart8 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x80cc34c4e00c21, 0xc3549e1a84b06a22, 0x81346303e2d81995, 0xf0d73d86e9d4368e, 0x982ca2c13d0e1b07, 0xa04])) (.leaf (certificateNat [0x4cd312669113330c, 0x267d8933b8099b42, 0x1340889a0624d0c6, 0xd9a73a4d21103241, 0x84d428669522afa7, 0x9ab5]))) (.leaf (certificateNat [0x2b15315762caab14, 0x79810aa8c45528a, 0xea7c56556222a908, 0x555a582ac9d155cc, 0xc2adb95561a2a02b, 0x55c7]))) (.branch (.branch (.leaf (certificateNat [0x9a5b6cd0d9e66ec3, 0x690406a2f834f73, 0x264eb03263a19291, 0x432a8a1943e0c917, 0x4198040cba5865ae, 0x1a50])) (.leaf (certificateNat [0x9db13ed5c8b69e44, 0xea7ceb5327479b2b, 0x75c89280d43a609e, 0x3af84fdada5ed612, 0xbdb5ac6da16162ea, 0x5255]))) (.leaf (certificateNat [0x3b2481d8e28ec520, 0x1da2d0ecf207658a, 0xed514769b43ccce, 0x9090103c15a1daed, 0xe95f955c0488f3a2, 0x79e3])))) (.branch (.branch (.branch (.leaf (certificateNat [0xfac5862e14400f8, 0x80c5029224201a6, 0x8409741583e0cc15, 0x206140a5090564f, 0xa0e7b0081c683263, 0x2088])) (.leaf (certificateNat [0x750829eb014ef2d, 0x69f0b2d2644a6113, 0xb4de79a2e3a38798, 0x6a7e6f540ac12bd0, 0x148cc56a0df1504e, 0xa7f9]))) (.leaf (certificateNat [0xb629d5af0e8d5067, 0xdac126a648b50b43, 0x2dbab06d151b6627, 0xb6b567b15b0db8d6, 0x3b763e1ba5cedaed, 0x67b1]))) (.branch (.branch (.leaf (certificateNat [0xa0ea45064f483079, 0x906974468b04204e, 0xa836fe4237c210ba, 0x4424a62114b907a2, 0x40b52d10589082d1, 0x1cb0])) (.leaf (certificateNat [0xdfb13efbc9b7da4b, 0xeb90c37ee577f02a, 0x980267bfc32dfc98, 0xb4cf3ce051d7008e, 0x858124e04d0e9aa7, 0xbb05]))) (.leaf (certificateNat [0x457c5a2a205166f8, 0x2288a91694c8b18d, 0x914ce48a5483a127, 0x8ad8c3a19822a62, 0x45b0442ac11160d, 0x8b81])))))
def rootEdgesPart9 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x359d01fdf00fce7, 0x1c5c80daf806c58, 0x80ecf8075580359d, 0x407c7c03aac01b0e, 0x683e3e01d9600da7, 0xa0])) (.leaf (certificateNat [0xcb02de48163224b0, 0xe3ada71c6cf49a61, 0x328af893475c9639, 0x962073bc39253df, 0xd44f11258c4c1882, 0x9643]))) (.leaf (certificateNat [0x2861d13a0b43b844, 0x143a989fed150d58, 0x8a23744ea3e2880a, 0xa1dd102898a13acf, 0xf2781f945888a2a2, 0x5114]))) (.branch (.branch (.leaf (certificateNat [0x8cf020ba2984f90e, 0xcc14405440f1c504, 0x87404538e2218d8c, 0x72ef3d9a9154c88a, 0xe1d425ce91266da8, 0x3ba4])) (.leaf (certificateNat [0x58ad3270a2d26114, 0x2c6271265209318a, 0x5a40f22b0488082, 0x4799199d88adaa84, 0xbd79186a488b5164, 0x6565]))) (.leaf (certificateNat [0xb7d11021c40e72d8, 0x1cf93ce7a7473c24, 0xe84787407c39fac, 0x46fb10044021d0d4, 0xf3a39d1d1492e864, 0x7484])))) (.branch (.branch (.branch (.leaf (certificateNat [0xdc2786d13835455, 0x4709f0372d81c158, 0x8381221bc900d6c2, 0x1a16c0d02707129, 0xa0d3110690403452, 0x1a73])) (.leaf (certificateNat [0xd152c293cf4d1874, 0xa8f5d2b12d1a1b62, 0x14a34c91390d283f, 0xda2b3a3469103904, 0x9cdb456951134a67, 0x9f31]))) (.leaf (certificateNat [0x131890a3060c6974, 0x18de28c716863614, 0xc76286398c31b8a, 0x663d1a8fb0817c41, 0x93059f990088c7e3, 0x6334]))) (.branch (.branch (.leaf (certificateNat [0x9dcc54e3612608fd, 0x704407fd393fc96, 0x26889039c3a18b91, 0x54007c1ed390da92, 0x61fdcb8fc25870d1, 0x402a])) (.leaf (certificateNat [0xdd69d2c04c55fc61, 0x2f193d78a85bc43c, 0xd2ab095c15cde3ac, 0x9568a5e4d32f225, 0xa367910498417973, 0xa373]))) (.leaf (certificateNat [0x4269f2155f10a6c6, 0xa164404240885780, 0x10b6b085a3a39b18, 0xc8575c4271f2171f, 0x44219f2181b10847, 0x8444])))))
def rootEdgesPart10 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x88836c3319e17acd, 0x1d4e8234f811973, 0x822ef80be6c86dac, 0x21177c06e2c01d8e, 0xa08e9381dc882381, 0xdd3])) (.leaf (certificateNat [0xb22426789fb3a0f8, 0x2790493bf399cd96, 0x19e089e5a84d5c6, 0x9b63a3c398a61c4, 0x6cf437679d733a2b, 0x9ae8]))) (.leaf (certificateNat [0x2d2c21685a0b44c0, 0x1661b0b52945a268, 0xb47145af682d613, 0x5b3cc2d34816c23, 0x20f50816c9b0b62c, 0x5352]))) (.branch (.branch (.leaf (certificateNat [0x1bc8806bc10704f8, 0xe15f06fe7431e31, 0x870b383656c1ad33, 0x83666c1adb30e216, 0x81aea10e28b07053, 0x3674])) (.leaf (certificateNat [0xd501d6890e8f3863, 0xd6d116a4e87b833f, 0x3716b0b344fc19a4, 0xf93e66b3130ee456, 0xc5cbb9eda1b739cc, 0xb9b7]))) (.leaf (certificateNat [0xbe09d1f00890ca31, 0x1f0df0f84b04793c, 0x8f87207c2903e0c8, 0xe7cbba23d2d1eec1, 0x504a881f3824f9a0, 0x7cf2])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf6c6060a180bc24, 0x8548ac496c424a5c, 0xc2c48a2013a0ce18, 0xe170611112c07112, 0xb0c24388ddf03aec, 0x1e08])) (.leaf (certificateNat [0xd6a116b208958e33, 0x1e5caef20553a427, 0x696079a853ad3d9d, 0xaf050c0521d2f0f, 0x1ac8aed4896f5f2b, 0x82c6]))) (.leaf (certificateNat [0xb431d1b189c0ee44, 0x9b1d74d489d46148, 0x8d932e6ca7c36439, 0x96872203c081b2e9, 0x8352a45b38cad9a5, 0x6c85]))) (.branch (.branch (.leaf (certificateNat [0x2440987404083c08, 0xd0acfc91a4448b15, 0xa92cb046f4f24725, 0x24987c24bb952519, 0xe24d5312667c8830, 0x4893])) (.leaf (certificateNat [0xdc5ac2c81476089f, 0x59cd8785ab7bb558, 0xf6e2db9e067cae33, 0x4182046183e3051c, 0xa60d158b9c9448a4, 0x6de3]))) (.leaf (certificateNat [0x477b123cd60eaa9e, 0x1d5cc11e5198f47c, 0x5160200b1043ab24, 0x48f062c789d1d60c, 0x447a8a23c5a11e0c, 0xb20])))))
def rootEdgesPart11 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x80f8ac0504e0d220, 0xc3988a1a04408019, 0x6126570372781612, 0x51123a07f19c3c8c, 0x382a1fc124f62367, 0x9e4])) (.leaf (certificateNat [0x5b821d79c8ebae4, 0x62e8ab2444d89110, 0x4ec0909253a49216, 0x54975ac8cac1da12, 0x1c94be249dd31d2c, 0x5708]))) (.branch (.leaf (certificateNat [0x25ba712d9b09844c, 0x899cac3a64423410, 0x8648a4613a15618, 0x8444632622e929d6, 0x624c48514e1498af, 0x4c6a])) (.leaf (certificateNat [0x89e0830c81d76ef9, 0xba4678682624710, 0x681c5bc392537191, 0xaab33ad261d1ec8c, 0xfc0ba4d36d0f87c7, 0xb074])))) (.branch (.branch (.leaf (certificateNat [0x138ad1551d04f94c, 0x4a049832a2027f04, 0x852c6228b2714413, 0x28e3e9319e8a5ce, 0xd14a2e4a4170534b, 0x2955])) (.leaf (certificateNat [0x56cb05651735b0b5, 0xa49a135bef8add6d, 0x96c6e8ae1a65704e, 0xf604571b92b599, 0x23860c6b9452d402, 0xae62]))) (.leaf (certificateNat [0x18d93cadc4ae0821, 0x9198f6f1e757893a, 0xce308b71343b83a1, 0x79851bcba7de413, 0xda87adde8562f38b, 0x53c5]))))
def rootEdgesPart12 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x721101f8402854c, 0x45152a2887d1193a, 0xe0fe4401319867c2, 0x40923181596c078a, 0x581b21c3c4ea1ca7, 0x484])) (.leaf (certificateNat [0x6a8828229920f21, 0x5294ab40a4967e22, 0xb420f8a0b6d50524, 0xca0f975064b24222, 0x206b082426294234, 0x67f2]))) (.leaf (certificateNat [0xaefbf8911f0b84e5, 0x5e570bc14c57b8a, 0x8b164453a100f702, 0xd55360aec2c16e4e, 0xc2e5b6578da2b46c, 0x5e57]))) (.branch (.branch (.leaf (certificateNat [0x9c7910c7c6661420, 0xceec9e5e24b3a122, 0x877c673a5319de95, 0xf2f63d9e19d4f00e, 0xf9d9a4cdcd0e5fc7, 0x3c44])) (.leaf (certificateNat [0x88d112dec6f3a315, 0xdb10e85b66323722, 0xf409f4024bdc122, 0xfb8a63d522c68b16, 0x3c1b36d6e9a6a52c, 0xb377]))) (.leaf (certificateNat [0x9338c426c4101c58, 0x1f7d2ce20927c71a, 0xd020f87e969401ac, 0x7ea86408d31fee2, 0xa9340c60544a1382, 0x7c81]))))
def rootEdgesPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x452402253816af8, 0x2f0b0175380b966, 0x168b008b4f05411, 0xe0a922060a202f9f, 0x685f3e02d5601189, 0xe0])) (.leaf (certificateNat [0xcc33e260575308b0, 0x66165b3072164084, 0x13149497f4e4c3ce, 0x477e191c50a43201, 0xdcc89d26309331e4, 0x49d3]))) (.leaf (certificateNat [0x29fc514f610a8ee5, 0x1512d4a816854690, 0xa82d15424f29f45, 0x4542b42a1c814fa1, 0x62a542152140a871, 0x54b8]))) (.branch (.branch (.leaf (certificateNat [0x18eb90ae52064380, 0xc7a2863b1431e96, 0xe38c091a30415ca4, 0x3329109918809741, 0x599e914ce4885703, 0x2f02])) (.leaf (certificateNat [0xb591104244166724, 0x6a556166059b3526, 0x966f4c93d8ad9b2e, 0x4b3b8059d132ce0f, 0x63599104284167a9, 0xb3f2]))) (.leaf (certificateNat [0x847081e21b88e8b5, 0x9e2cf457a5578a24, 0xcf1af878c58387a4, 0xc77f913ad481cb62, 0x63aecb1d7240f1d4, 0x75e9])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf3c244f5f03d8d9, 0x79a283df4c1ee9d, 0x43c4c01795c0f345, 0x41f22d0fa9106546, 0x30fcac07350c3ee7, 0x1f46])) (.leaf (certificateNat [0x531be2989614c29e, 0x9e29394c94c9b87f, 0x900e260e81025683, 0xda683a3c5985a448, 0xf535be29a9614d29, 0xa677]))) (.leaf (certificateNat [0xb382c19453ac7091, 0x999df08b8c161a5c, 0xa8ba84672a6338cc, 0x61fb222fb0819d01, 0x8309a298c0e853a5, 0x64a5]))) (.branch (.branch (.leaf (certificateNat [0xa5827520d268ee91, 0x90e56e986b04bc4f, 0xe8acc344b5da1eae, 0x74be6da42b3d15d8, 0xca6bbe1325d498ee, 0x4db7])) (.leaf (certificateNat [0x96822f9a997cb3a, 0x13349347c446d510, 0x37d0b966b5adf2ac, 0x8be968db83367618, 0x4ecc259b1fb7d4f, 0x12e1]))) (.leaf (certificateNat [0x4472c029c8911914, 0x1cf920e7a9c88f7c, 0x912c4c8949c449b3, 0x888e5839fa782a08, 0xf05491226cf9130f, 0x7404])))))
def rootEdgesPart14 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x7098182980bf3a, 0x1889c0304a06422, 0x40ceb002f3d0331d, 0x30658a8343e018d7, 0x28351100806e0323, 0x6e2])) (.leaf (certificateNat [0xca9ac2538e925661, 0x655998ee8605775c, 0x5138200c2042bc40, 0x54993cc889d1dd4c, 0x4cac3f656df11f8c, 0x9598]))) (.branch (.leaf (certificateNat [0x2759813be289d8cc, 0x13b0c09e2e44ef48, 0x29d2201db04279a7, 0xd4f73a2799113b46, 0x227c3e13c5829cc7, 0x4f87])) (.leaf (certificateNat [0x55b111edc6282229, 0x71398389ab5b9a3a, 0x93d109c507c627b6, 0x324c108a3081d5a2, 0x1a0916dbb0885da3, 0x7b83])))) (.branch (.branch (.leaf (certificateNat [0x13bc00b7cf8558cc, 0xb8a105c2fc2ad42, 0x84c6782ae42171c5, 0xd29ca8157b00b94f, 0xf0cd910960405ce0, 0x2c04])) (.leaf (certificateNat [0xd92be6c81f1632e4, 0xe7021725b096537f, 0x964f3bb1b9758bc5, 0x622a10587022ca29, 0x7354910b406459e2, 0x3ad2]))) (.leaf (certificateNat [0xb9898cc709ee8245, 0x5d68e8e966774432, 0x6e2e8746f3dbaf9d, 0xe7514bba624dc6d1, 0x83b4a8dda13eec09, 0x76d5]))))
def rootEdgesPart15 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xc253060e742fb09, 0x5304c30cc41765a, 0x431a74188250c591, 0x81895d0c72c059cf, 0x40c645462a1231ef, 0x191b])) (.leaf (certificateNat [0xcf70866d22ac9309, 0x27e46f3e433a4713, 0xf4904b2212287091, 0xb68a3a16318e7fca, 0x9d0822e81d0f4927, 0x4aa4]))) (.leaf (certificateNat [0x30f431870f8c3580, 0x7d010c3a4c61d5c, 0x2c4a746232231008, 0x162858313275428f, 0xc313b658919ac42c, 0x6297]))) (.branch (.branch (.leaf (certificateNat [0x1f2a10f8cb07c2e4, 0xc4c887ce261bd10, 0x87d2f83e8581cc1d, 0x4314220df080fb8c, 0xc1f42c0d69227327, 0x3f17])) (.leaf (certificateNat [0xde1996ef49b54e45, 0xebf523024874c73d, 0xeb80b9bab5858024, 0x79d585ca84259a1f, 0x45e6532f2a5f6db1, 0x23c0]))) (.leaf (certificateNat [0x4353e21919d0acb9, 0xa17a050bb0185880, 0x8bd64886ca6433c6, 0x842089080221016, 0xa424188d60ad0882, 0x8493]))))
def rootEdgesPart16 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x8593042a9817709, 0x4434520302507310, 0x41dc7410e220428c, 0x810f690882c03d92, 0x88984c32e12222f, 0x71])) (.leaf (certificateNat [0x8668226a5893b398, 0xa650b530a2029c06, 0xa8a2799b43a3c218, 0x9dc50cdf27676cf, 0xc4ceb152856b3bab, 0x9d47]))) (.leaf (certificateNat [0x2cab015c2bab352c, 0x5661c88b2795969c, 0x8ae5095986c2b8c2, 0x1534100f48216725, 0xa97d93567888a7a3, 0x5462]))) (.branch (.branch (.leaf (certificateNat [0x1ba600dcdc86c090, 0x8de8b26ec201ad04, 0xa6ac8437d3a18e18, 0x6380721b0a40df10, 0x61c24b0e19f0706e, 0x387a])) (.leaf (certificateNat [0x5b0b7aa75616aa74, 0x27322acc109b6a7c, 0x16dc94aec6c5b613, 0xb63685b8452d89a, 0xcdb9125aec882222, 0xb4b2]))) (.leaf (certificateNat [0xaa4aed4496f01eb0, 0xdfbd8efcac67e361, 0x3028f881273c05b6, 0xb7f08531abfe05df, 0xdc09cbe03646ffb0, 0x8199])))) (.branch (.branch (.branch (.leaf (certificateNat [0xb73008e42046f4c, 0x8f1104767c1d366, 0x47cfc1d4420f5c3, 0x42413e0b39e08fe1, 0xe0eab009091039a8, 0x1faa])) (.leaf (certificateNat [0x535b09e353a73a95, 0xaa8df151ceaa8373, 0x953d2e92090d3c42, 0xcab55c50e1e2aca9, 0xb0789129786d56cd, 0xa642]))) (.leaf (certificateNat [0x34b9d1ae088d6c35, 0x1ae5a4d74b06a049, 0x6d6e9c62d84b5dbe, 0xf1ff2283a111af45, 0xab419d0c5cced7c4, 0x6983]))) (.branch (.branch (.leaf (certificateNat [0x2364211b2588d4c4, 0x11c9c88e0d946814, 0x8d428471922348a, 0x446c1423a6311ac5, 0xa2368a11ca405525, 0x474b])) (.leaf (certificateNat [0x9a083031b16c6d0, 0x7054f348a746dc22, 0xaff891bf544a2a21, 0x1c0958600286bb53, 0xab39426ed1f09a8c, 0x9df8]))) (.leaf (certificateNat [0x4330342b810e9c90, 0x1d40c51945a8ad10, 0x11b4894953cc6d9d, 0x88da8646ebe23716, 0x57822372311b71, 0x8ae1])))))
def rootEdgesPart17 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x114500ae9805122, 0x9120044600248a, 0x801e3200c1320c88, 0x402d2700b1280c48, 0xc0172e80d1600667, 0x357])) (.leaf (certificateNat [0x49dac24e8e923c44, 0x42f44127e1393b4a, 0xf0d4339401590b88, 0xf8b322c4b9121f06, 0xbc60a4ce19172827, 0x8d24]))) (.branch (.leaf (certificateNat [0x223c31375689b80c, 0x1090409beb84cc9e, 0x8562622692b0eb91, 0x94ab5821aa29194e, 0x72633e12edca904d, 0x44a8])) (.leaf (certificateNat [0xa00830fc249b80e, 0x2c2094dcc4481813, 0xb710b04dd42d279d, 0xc9658ae0bbf975d8, 0x933b83b102118834, 0xc430])))) (.branch (.branch (.leaf (certificateNat [0x157cb8ac1f055aea, 0xaa5205529c2b1a6, 0x4e7002b34f15733, 0xa25d148cc0809541, 0x695e110ae86c5702, 0x25c2])) (.leaf (certificateNat [0xd7dbe2b6dbd502b0, 0x2bf2995d9229298a, 0xb5a2446a51007d82, 0x9afe50d411d1e50a, 0x6495426b8da2b32b, 0xaffa]))) (.leaf (certificateNat [0x842021c1ae8e0a48, 0x5c3ce8e142070808, 0xe16c6710582371e, 0x4712a6386429c45f, 0x8b87311c3420e131, 0x7140]))))
def rootEdgesPart18 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xc83fc61dfc48ef9, 0xc8322a3f90b1f185, 0x64812f22f9190cc5, 0xa14d189265309267, 0x30a51e853ce82924, 0x14e4])) (.leaf (certificateNat [0x41427d6192ea3c93, 0xe88587454b1a2858, 0xf366db90c6cb2433, 0xdb3a5163e28adc, 0xa514be2435cad08b, 0xdc3]))) (.leaf (certificateNat [0xb2d4858f22acecf9, 0x97c088bd42666d96, 0xbda7a5f23a2f613, 0xd5f67c2f72e97d16, 0x6af9c857c62abdef, 0x5f59]))) (.branch (.branch (.leaf (certificateNat [0x1e7c80f62987ad2e, 0xa901e390091b904, 0xa728443201998788, 0x336f439791ece888, 0x89ed2c0eb92e74c9, 0x3dc5])) (.leaf (certificateNat [0x59da460e50ab787d, 0x56f57374ab5ba858, 0x529709ba766dd330, 0x94c8a5d5532ea67, 0x4d181d1b208823e2, 0xbac4]))) (.leaf (certificateNat [0x4142c20886b04e29, 0x208c2305628829a6, 0x90625882e9241696, 0x5834148508820ca4, 0x641aae60a1610483, 0x836a]))))
def rootEdgesPart19 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x5ab6436d600d874, 0x371600da740e27c, 0xa0dc440e7130713e, 0xa08e3081316406ca, 0x8075a883a93c1d07, 0xef5])) (.leaf (certificateNat [0x4d9ac1fe92530444, 0x66c9fb36af89a469, 0x936d399b496b2142, 0x472d484dc8a26e04, 0x4dd541dfd3931e9, 0x9bbc]))) (.leaf (certificateNat [0x2aac515b21aad709, 0x15e65aae7215648b, 0xaaf685568a2bdd3, 0x8558662a09895a30, 0x62b6c815aa18ad53, 0x56e9]))) (.branch (.branch (.leaf (certificateNat [0x19d1d0c988834e20, 0xd19f066acd34558, 0x864e441a8101a499, 0x8336669a2ac0cece, 0x20d4880d412869af, 0x3282])) (.leaf (certificateNat [0x5a4276d153968874, 0x16c1bd694b0b494f, 0x33910965b7eda5be, 0x23204304420f824, 0x85a31d2a6c88d6e2, 0xb475]))) (.leaf (certificateNat [0xbb95a151e02f28d8, 0x1ea210ee9145485c, 0xaeed14775b43d4c8, 0x57ac44386211eacf, 0x43c25a1eb6648ecb, 0x785b])))) (.branch (.branch (.branch (.leaf (certificateNat [0x10c53079e1c3bb0a, 0x84a18422c421044, 0x4342814c1210a36, 0xc18ca810d8d06546, 0x490f094871203ed5, 0x21f1])) (.leaf (certificateNat [0xb4a9103b04123720, 0x2a3d69518f891c66, 0x13d6b4a864e5464e, 0x40ed10543a72a4a7, 0xad4aac2a50b2d2c4, 0x91d8]))) (.leaf (certificateNat [0xb44b6d8b19ed04b7, 0x19fe58d1cf868d73, 0x8d0af8684580359d, 0x468b7c3422c01b0e, 0x5345be1a15600da7, 0x6901]))) (.branch (.branch (.leaf (certificateNat [0x178b910ddb086878, 0x10f2188747c43896, 0x3980843b2621dae, 0x94443a2211110fc4, 0xa23ac11153a87c7, 0x4406])) (.leaf (certificateNat [0x26b1293409348444, 0x2fc5237e085bb13a, 0xb7eaf85d1755f9ac, 0x8bf496cedc259b9f, 0xc5f7122fc9a10cb0, 0x4d13]))) (.leaf (certificateNat [0x9bd1362ac410e011, 0x9d10c117e568be2a, 0x5188798cf3a3a598, 0x248e5bc682c23392, 0x1c693e2345cd190c, 0x5678])))))
def rootEdgesPart20 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x45278224e811065, 0x22640118f808b58, 0xa1192008b9004545, 0x60951004a0440301, 0xe84d1d0258b41085, 0x3a3])) (.leaf (certificateNat [0x4c495dca0ac7124f, 0x1decc532c5b98b2d, 0xc9367b9b73acd79d, 0xf99c45ccc21dfc10, 0x8ce72c2701473789, 0x9d25]))) (.leaf (certificateNat [0xef9114a022a4c4c, 0x5479609f88a50d3a, 0xa534c51890a82b4, 0x452e982969f14ac2, 0x827ea29438e83c04, 0x51f5]))) (.branch (.branch (.leaf (certificateNat [0xa044bcfe2447bf20, 0xbc1208254c4109d, 0x5e7802f296178b9, 0x42f7c017b390bd52, 0xa17dc50bf9385f25, 0x2ffb])) (.leaf (certificateNat [0x4e242595dfb63ef8, 0x6a38e8d5a4410410, 0x3646b5b215a57a27, 0xa9348ad8a336c418, 0x2082882c929963f3, 0x6ae2]))) (.leaf (certificateNat [0x39e9d1d6c9c11220, 0x1d79f0ebab075c3d, 0xae7c446fc1004502, 0x94723cbb11d1d84c, 0xdbb22c1d4d2ae388, 0x5425])))) (.branch (.branch (.branch (.leaf (certificateNat [0xdbbe06b98236cb0, 0x46e960364441a110, 0x8344201bb7c0d7b0, 0x1bd3a0d59546cc8, 0x20d3a406fdf037cb, 0x1ba7])) (.leaf (certificateNat [0x51fbae8ddcf052db, 0xa95c1f4a2f9a4b7c, 0x21cc20a5f09d2c04, 0x3a6513d3009888c4, 0xd9c7165a3c885903, 0x3a02]))) (.leaf (certificateNat [0xb253e188d8cc90b0, 0x193018c932d64290, 0x8c9d8060c4432684, 0x651ba3069f19409, 0xa329490f3c9879f2, 0x6545]))) (.branch (.branch (.leaf (certificateNat [0x1a5950fd6e880f20, 0xf76407acd83d24e, 0x8630441c2101fe5d, 0x40c3ca051e0e74e, 0x31e4390dad226989, 0x3d77])) (.leaf (certificateNat [0xd551168e488f4e33, 0x6f9160b887f4c924, 0xf7b8cdbd560de82d, 0x79d785cabc259a9f, 0x45f5d32f9e756df1, 0xbd10]))) (.leaf (certificateNat [0x90982215619096c4, 0x21b8410c20e85f06, 0xce6e92870454399d, 0x98756c43dac21d13, 0x343e3e21e9b50f2d, 0x56c9])))))
def rootEdgesPart21 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3c88049cf824d4c, 0x44a56a258b00df22, 0x41850912b6689530, 0x407a100975304b67, 0xa8981340bc921c04, 0x982])) (.leaf (certificateNat [0xa8da1e858ff4247b, 0xe8d13f04c9358245, 0xf498b1a465851ca8, 0xf90166b22b0e87d6, 0xc52939e901b735ec, 0xa557]))) (.leaf (certificateNat [0xac391151c66a6c20, 0x56f960b32915c132, 0x2b84f85a866ab030, 0x454818ae1d315da1, 0xe2e33615e212b52e, 0x5c57]))) (.branch (.branch (.leaf (certificateNat [0x1cfd30e6e4472f20, 0xe40e860e441b110, 0x724f837e669c8ac, 0xd395581841106c84, 0x20d9880e59f06fec, 0x3092])) (.leaf (certificateNat [0x5352c2dfd236fa85, 0x2e025d28315b817c, 0x128520b7e625c153, 0x9a273a35f9104544, 0x859b2760d522b6a8, 0xb875]))) (.leaf (certificateNat [0x3f2461f60a8fc34c, 0x11f092fce4409704, 0xafd6b07ea4ebf49d, 0x87e866aa5ae5f996, 0x43f7531fb674fd8f, 0x9a97])))) (.branch (.branch (.branch (.leaf (certificateNat [0x96bac0b39465969f, 0xc9c9744e0b72dc58, 0x656ac72b46193eae, 0x82e07596f39cb4db, 0xf93f3f8ba5f25ccf, 0x29e7])) (.leaf (certificateNat [0x34e080898116174c, 0x6aece957455a7c22, 0x7769d4bd3d2589e, 0x9ac37c2ca37ab096, 0x1560486af2412450, 0xac19]))) (.leaf (certificateNat [0x231a15b68e8db265, 0x5b71f0db6de6c958, 0xa0f6446de13b17c2, 0x431833b6f92c8008, 0x9b701eda64ead147, 0x4644]))) (.branch (.branch (.leaf (certificateNat [0x24ea59270504c624, 0x1146a08facc4734f, 0x893c8447e48250e3, 0x649f4224fcb12831, 0x8a518351d13c9409, 0x4a40])) (.leaf (certificateNat [0x60fb3308a993c2fe, 0x306c658482ac208a, 0xadbe747af2509c11, 0x2b055b558ac1ec13, 0xdb93fae39f184ec, 0x95f9]))) (.leaf (certificateNat [0x4669615aa012014c, 0x239d111fb388cc44, 0x12061390207c7ecc, 0xb9041390b0842cc4, 0x243d8de1a06720c2, 0x88d2])))))
def rootEdgesPart22 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xd94a4e0710ea607f, 0x70616179ea3bbc4f, 0x707ac15e85be18ac, 0x7bec6dda0b3e5998, 0x7801027145f188ce, 0x90])) (.leaf (certificateNat [0x467a56301226fa89, 0xa4616cebe9e75a4e, 0xd23ef891a7548cb9, 0xc75b484905324765, 0xa48e4e246db0eb89, 0x91e4]))) (.branch (.leaf (certificateNat [0x22c31d2bd608ea91, 0x925e2a974f84b56f, 0x89652c4bba625b48, 0x84b96e25c1612dc9, 0xc25f9310b8f897a5, 0x4c02])) (.leaf (certificateNat [0xe1115c9188a27644, 0xf0a10edc4742e831, 0x3496b07b14fa06a5, 0xb4da67e1630eac96, 0xc5923aec19cf02cd, 0xb907])))) (.branch (.branch (.leaf (certificateNat [0x137e309b5084d678, 0x9c6184dc8426e96, 0x24ec74274220ca02, 0xd2795813ba749ccf, 0xd13d3e09e1b24eac, 0x27b9])) (.leaf (certificateNat [0x568392b3cf15a74c, 0x3d4115ad24a695a, 0x34fc4479218b4f88, 0x55923ed6d9d12d49, 0x856e276b692305c8, 0xade5]))) (.leaf (certificateNat [0x357a8da9d3e8ca93, 0xd4399ed96b16c458, 0x6d9ee76b36da9db4, 0x86e87cb713e1b59d, 0x37704c808121000, 0x6f51]))))
def rootEdgesPart23 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x3e1d04edf0268e7, 0x84f41c22ef80e258, 0x827e4a07d2209f09, 0x5118580a01e838ce, 0xa8a0bf84b1d20bac, 0xc48])) (.leaf (certificateNat [0x4d83fa7fdf13fcb0, 0xa7ac4140408a00a6, 0x41a844a031525189, 0x967d3a4fe95a0009, 0xf503be28196140a8, 0xa047]))) (.leaf (certificateNat [0x9223e1735cab54d9, 0x176698bb13a57a8a, 0x4a72445db1309e88, 0x5dd3d2c51d17709, 0x801ae977972b70b, 0x5066]))) (.branch (.branch (.leaf (certificateNat [0x1a0950ec270754b4, 0xd0908761203ac4e, 0x876a943b4c01d9b9, 0x3b8961dbb90d0d0, 0x78e38246d0107738, 0x2a30])) (.leaf (certificateNat [0x3611d2e4c9423044, 0x6e1d8b454b0b943d, 0x928d21b957f2dbb4, 0x46c32208c882e5a9, 0xdcca26e60fb4567, 0xb9a5]))) (.leaf (certificateNat [0x401ac12010afa644, 0x1fea2d008f87e769, 0x100e2480290402d3, 0x47db4a387a420205, 0xa406161f71110131, 0x70c2]))))
def rootEdgesPart24 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x85db6c2c98e160c3, 0x430df0184eb0c073, 0x14e74087310623e, 0xc08830054be02a16, 0x80539102c58815d0, 0xb45])) (.leaf (certificateNat [0x2463058f96b2e4b0, 0x25ac192e4d89714e, 0x52f60e63fa84bcb6, 0xe97d250638825f02, 0xd4c11d1df0c52fc4, 0x9803]))) (.leaf (certificateNat [0x2f34ed78a74ba123, 0x14cc883c8205e7a6, 0xa6c9d4ff42a9a9d, 0x85376ca9a3354e16, 0xf29dd314ea74a72f, 0x5454]))) (.branch (.branch (.leaf (certificateNat [0x1899d0c248834420, 0xc41c862af831458, 0x8618e43193c18a4b, 0x31196186b90c565, 0x41904b0c7dc85709, 0x31cb])) (.leaf (certificateNat [0x117022cfa996792f, 0x6cacab528446b110, 0x69807ab2d3a59618, 0x9b305859727abdd2, 0xa598d32cbe4526f0, 0x9388]))) (.leaf (certificateNat [0x3bf199df4caef844, 0x1e013c8e67b77f3a, 0xaf0cf85445dbc1ac, 0xd78290b98c258d1f, 0xebc0991e1e72f092, 0x7853])))) (.branch (.branch (.branch (.leaf (certificateNat [0x8efac0778e83b45a, 0x76d383c14c1dd8a, 0x83c8201e28c00184, 0xd1863e8f51d07a08, 0x68f2b047b5603d69, 0x1e96])) (.leaf (certificateNat [0xa822ade995693b, 0x29690cd2044a5919, 0x54baf858f6352e2c, 0xea5ea648ac5696e1, 0xd38298839c405920, 0x8073]))) (.leaf (certificateNat [0x229b0199820cc12d, 0x189a00cd27c667c6, 0xbea0866ccc335bf, 0xe62f2214e0987e84, 0x5337225924e8c244, 0x66f4]))) (.branch (.branch (.leaf (certificateNat [0x2128250501081b4c, 0xc97c4c3b0211ca10, 0x8564332a61921309, 0xb43627a139391788, 0xaa511d1198c65de5, 0x4ac3])) (.leaf (certificateNat [0xdf13e2f85a499679, 0x2f8e996e11695a84, 0x825820bdf905ef15, 0x14cc42d1e9d1b508, 0xadf1366f699b7a6c, 0x95b8]))) (.leaf (certificateNat [0xc45aee2296f132b1, 0xe255b6accc751661, 0x313af889c75c4d39, 0x73c4e440982279f, 0x64434b2215c91089, 0x8896])))))
def rootEdgesPart25 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x28840138500a54c, 0x154400060805308, 0xa0967905b3a02c91, 0x105d5802d2441590, 0x482f3e0171b20aec, 0x588])) (.leaf (certificateNat [0x60022539a129914, 0x643ce8ee46289a10, 0x32a889952444a89f, 0x194d7c4953665554, 0x23b98c830410aed0, 0x9102]))) (.branch (.leaf (certificateNat [0xa7e2c13e93c9f29d, 0x13ee449e1094e35c, 0x9c8cc4e64e27ed3, 0xc4e548272a7139db, 0xe275c513b5389d29, 0x4ec4])) (.leaf (certificateNat [0xe239f6ee4eb72e74, 0x92c113cd09c4c4a, 0x373274a542237508, 0x8c4a6ce24b371218, 0xa282279e13896f, 0x6eb1])))) (.branch (.branch (.leaf (certificateNat [0x16b130b50985a538, 0x495c405b011299a8, 0x57e9e19a2216c8a, 0xa2da7c13b318b156, 0x16e840b6e985350, 0x2676])) (.leaf (certificateNat [0x9140243f81160d4c, 0xcea056d50202ce07, 0x352245a88223cc0c, 0x7b1242d869e6bc0c, 0x7c17b0d66d76a48b, 0xb166]))) (.leaf (certificateNat [0xb97be1cb18ce5cb0, 0x1cc6e8e54906337e, 0xdde132040484302, 0xb73313b83085be44, 0x239d0ddcc466e6e2, 0x73b2]))))
def rootEdgesPart26 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x23005c9982d0b8, 0x5da1800a281749c, 0x82fc4417a100bc02, 0x117b428bc9f4600e, 0xc8be304609602fe9, 0x1816])) (.leaf (certificateNat [0x51fd328fa7522315, 0x681092d12440e010, 0x3484594522ad2093, 0x4a942d219d1fe8c, 0xed22be2911bd462b, 0xa227]))) (.leaf (certificateNat [0x1f2c8182628c1108, 0x1804c0c129060842, 0x8c08906034230115, 0x461548303241814a, 0xc30c310c1300c2d7, 0x6183]))) (.branch (.branch (.leaf (certificateNat [0x9f5a7cebd2e74e93, 0xcfc9627e0b03ec51, 0xe6e8c32ff5d97bad, 0x73ef6f9f6b6ced19, 0xc9fb3e0fd5d67e6e, 0x3f77])) (.leaf (certificateNat [0xd19ac2e8d14d9674, 0xabf1cb022d94c666, 0x176f4cbae9d5d543, 0x2de0791d02448c1, 0x23d20cd01056d982, 0xa342]))) (.leaf (certificateNat [0x4b0be6571f12aeeb, 0xa17c6a41e2083f04, 0xb0827c862224308d, 0xe863494279fa130f, 0xc2442da1a160e669, 0x8515]))))
def rootEdgesPart27 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x8353040e5c17109, 0x43b0880e2200b98a, 0x8204f80ba6087c98, 0x9072100814e04156, 0xc884ac03b4e82102, 0x5a5])) (.leaf (certificateNat [0x4c9a59cb92530844, 0x269da5366b07834f, 0x33992d64384ce83e, 0xc7fb664e98a27467, 0x44d4312759113a98, 0x9d88]))) (.leaf (certificateNat [0xac53e1621b2abccd, 0x163298b173a56f8a, 0xab212058f802c73f, 0x45926822c1e5514a, 0x2ca46164e28b32e, 0x5979]))) (.branch (.branch (.leaf (certificateNat [0x1b33e0d95606c874, 0xd92406b31436832, 0x6b714365901ad45, 0x435f481aaa10d9a4, 0x81b8600dbe586dce, 0x3720])) (.leaf (certificateNat [0xad82e6d7d6b6cab0, 0x6d99f16c8d9b6060, 0x96c6e49cb84b2fbf, 0x4110105aeb32d8db, 0xda5166da49ad744, 0x72e3]))) (.leaf (certificateNat [0xbde045ee81e4be0d, 0xdf5842f98207ca09, 0x4fae577072b1b693, 0x57ff3a3f116df64b, 0xfa419ed1dcf300c7, 0x80a4])))) (.branch (.branch (.branch (.leaf (certificateNat [0x11a8a48d0224649c, 0x87fce8334621502b, 0xc440b01c14b0b022, 0x81ea690efb386018, 0x8fcc5863a1446cf, 0x2179])) (.leaf (certificateNat [0x554a82aa0f9502e4, 0x2ab241556fca826c, 0x14fe9caae3e5339e, 0x4a5d1b53bd42abd4, 0xcb4c9d298cac1e04, 0xab13]))) (.leaf (certificateNat [0x357d31ab25cd5af8, 0x1a8cc2d2a4407110, 0xd57386ae5a355be, 0x6963a3588d41c84, 0x35a131ace98d64b, 0x731]))) (.branch (.branch (.leaf (certificateNat [0x231cb9142148c8f8, 0x4aa0a88ce28465a6, 0x88eae446e6615995, 0x8476c7239dd91bee, 0x2a36cb91ae148d10, 0x4694])) (.leaf (certificateNat [0xd22111eb466db620, 0x54b8f3766744d324, 0x381cb5c11585e5a7, 0x8c1066e07b057457, 0x24ef4259c5fb824f, 0x9a96]))) (.leaf (certificateNat [0xc70ac1d313d19096, 0x2389f11c0d14945a, 0x91bf0e8de86c6cc3, 0x28c94543295238e9, 0x46b921231b0e9a9, 0x74f3])))))
def rootEdgesPart28 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xe2c0058f403674, 0x4061fc03af80175d, 0x20402001ea600d45, 0xe0232a8131100846, 0x48153e00a56004e9, 0x258])) (.leaf (certificateNat [0x49abf24a13b23874, 0x6254401760893290, 0x5278599392c49b93, 0xd93d7c48eac1dad2, 0x905e0224e1211f30, 0x76c1]))) (.branch (.leaf (certificateNat [0xeb11108c409b00d, 0x9190e8560622682b, 0x29b2b54aa58219a2, 0xa4c57c25d395205b, 0x626a4e926a428a90, 0x4daa])) (.leaf (certificateNat [0x61bc230d9098714c, 0x1ecc4c27e20c3a09, 0x5438747b430b7291, 0x5b747f5ca2c2c20f, 0x461da130f6992c91, 0xc3c8])))) (.branch (.branch (.leaf (certificateNat [0x14f9f0a1d1050c4c, 0x97520543002a05c, 0x54b802a496151b9, 0x42a8311538809501, 0x8155a749b4fa5547, 0x2ac5])) (.leaf (certificateNat [0xd439d2b4088d4620, 0x6bce715e6f892860, 0x81f420ada8c57b93, 0x1ac22cd7d139a908, 0x8d7d1faa84e8e206, 0x7934]))) (.leaf (certificateNat [0x3813e1c0560e009e, 0x1bfe2cdf3146f87f, 0xadf44408310381d3, 0x86fd5837e279becc, 0x37ec81bf228dfcf, 0x6fe9]))))
def rootEdgesPart29 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x919ac08a1464489f, 0xc5dd742eab723858, 0xc3c2c31d9610c2ae, 0xb209678f831c78d8, 0xc11ebac8e9ce458d, 0x2437])) (.leaf (certificateNat [0xd114b66ca43446f8, 0xe898573da21a2509, 0xa1b4449f81bcf88c, 0x42c531cff15c8808, 0x5d0a21e89cfed067, 0xa184]))) (.leaf (certificateNat [0xb27a7d8d5268b687, 0xd99562cc4b065351, 0x6c54bb61f5d30dad, 0xb63a67a98b1d4258, 0xc3353ad9a1cecb0d, 0x6737]))) (.branch (.branch (.leaf (certificateNat [0x9aa954f389a72644, 0x4bc4f27a0743ad32, 0x756953a5489b721, 0xa3d4731e8b78f4d6, 0x11c1c24f5df07aae, 0x3d29])) (.leaf (certificateNat [0x5d0156e789340444, 0x2be93b5f4919eb3a, 0x97432294984dd13e, 0x894a8a5cfae2e8e9, 0x4d17911b1c4023c0, 0x4c42]))) (.leaf (certificateNat [0xc1848d8e9ff06eb1, 0x82c110794c83a97, 0x903e623722740f11, 0x8234fc1024a088e, 0x412d320862d048b, 0xa01]))))
def rootEdgesPart30 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x870ac037d461bc9f, 0x4199861b2b70e358, 0xe1c0db0ca67859b3, 0x40d696072be0391c, 0xc05a36436d600d67, 0xdc7])) (.leaf (certificateNat [0xcd33355f973346b5, 0x1905fb358f89aa6c, 0x1352dc9a9722aa2e, 0x50ca104d76326858, 0xa94b8c66c4533602, 0x9751]))) (.leaf (certificateNat [0x2adc5156a40ab320, 0x79c10ac96855c90, 0x8a80625672dab308, 0x5575582b827d5bce, 0xc2bb3955a58aa04b, 0x57a7]))) (.branch (.branch (.leaf (certificateNat [0x199964ca88866420, 0xcd560668742b931, 0x834c203382c19b3e, 0xd33b5819d1d0c948, 0x21a01e0cf1f0668c, 0x3417])) (.leaf (certificateNat [0x5ae33e0c186b5cbb, 0xecc9b76ced3b5e69, 0x36e2f8b6f75db6b9, 0x89c784b2d3f6dcdf, 0xad4d111ad8404620, 0xb432]))) (.leaf (certificateNat [0x397459e7df0f18b0, 0x1e8298f072276d90, 0x8f442876f963b748, 0x479372388331e8cf, 0x3d2a21dc628ee17, 0x7a65])))) (.branch (.branch (.branch (.leaf (certificateNat [0xbdc0082c6841428, 0x883c6441c2a20d13, 0x42b87e215221098d, 0x6216581022786b51, 0x110bbe0741842d8b, 0x17d8])) (.leaf (certificateNat [0x5403729f6415094c, 0x2a1dc950ce8a695a, 0xb4d0796942207588, 0x8a8b72545246a250, 0x6546cba46a2b51cf, 0xa90a]))) (.leaf (certificateNat [0x8ff1141a888cf82b, 0x117cc6cfc4f67d25, 0xed007b6863ab419d, 0xf5334ba8624da04f, 0x8b452c1a2146d0e9, 0x68c5]))) (.branch (.branch (.leaf (certificateNat [0x2149550b08885020, 0x50b92485a9142f3a, 0x860d9432581df27, 0xc43191215c250cdf, 0x22152410aa2886b4, 0x3bf7])) (.leaf (certificateNat [0xc1d30d74176a58b7, 0xf035bd816dbb3c67, 0x3828f8bca73e09b7, 0x89da84b36bf7059f, 0x9b6c080908117dc8, 0x7ab1]))) (.leaf (certificateNat [0x45f2562a8890c625, 0xa30160e629e8bf4b, 0x917b0e8c17c45d30, 0x88b76c30415230a9, 0x445e4322ec211724, 0xac0])))))
def rootEdgesPart31 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x109342084010211, 0x23d3c1088608e3a, 0x810b0a0917c0482c, 0x4092a6046c5821a2, 0x684391020c401071, 0x222])) (.leaf (certificateNat [0x4b2ada44d60ef29e, 0x63fe32af50d9467c, 0x218a0877a4e4adcf, 0x19670793f0348641, 0xcbd0825e0272d81, 0x9881]))) (.leaf (certificateNat [0x281435461f0a2eb0, 0x77888a381151a14, 0x2a3ab951e582861d, 0x51fa628bc8540da, 0x62919313c910a421, 0x4f42]))) (.branch (.branch (.leaf (certificateNat [0xa01ac4ffd6079a9e, 0xcdc5865f0bb2f45b, 0x6808e73d96c1d933, 0xf40e7ca04be1019d, 0xb9c4c2cdd612600f, 0x3b68])) (.leaf (certificateNat [0x58c33e70d87266c1, 0x1aac8820420b1a7c, 0x20608af34ed461d, 0xd6543cd46911ab04, 0x558eac27050b6387, 0xb1e7]))) (.leaf (certificateNat [0xba32e1d29f0e92b0, 0x5d3d28e9c3474d14, 0x88e2797508c2382d, 0x47546c3a92d5d4d3, 0xcbac341d5d28eac3, 0x5415])))) (.branch (.branch (.branch (.leaf (certificateNat [0xd4be069582350b0, 0x6ad08359141ab84, 0x35f2c1ae720d624, 0x1b26c0d8a70698c, 0xa0d8910680403672, 0x1b53])) (.leaf (certificateNat [0x911114394893f437, 0xda38e858e63a002b, 0xe95693a1145d0421, 0x3a3358d162c20153, 0x9a8fb3e8798f42ac, 0x58c6]))) (.leaf (certificateNat [0x228ad990960c689e, 0x988a04c86f863867, 0xac7cd8644a6320c6, 0x45f2103238459181, 0x33161d0a5cac3ee4, 0x4524]))) (.branch (.branch (.leaf (certificateNat [0x1f8ce0d15b0802b4, 0xd1d207b7383466c, 0x87e5803dc961e9b9, 0x43d46c202a50d20a, 0xe1a5150d24607e77, 0x3d54])) (.leaf (certificateNat [0xde4a86f091379a7c, 0x170e1b75cf8aff6c, 0xb470446d01009382, 0x9128045d7ac2f38a, 0x5b68880b801e47a0, 0x4061]))) (.leaf (certificateNat [0x3040a2166190a4c4, 0x2114f90ca288503e, 0x908e4c8462643346, 0xc8546243484214cf, 0x64253121ac210b50, 0x85b8])))))
def rootEdgesPart32 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x7d27426d2206885, 0x4485f023ee611e5d, 0x2454c1209705fc5, 0x51242686f1101e04, 0x488fac03ed2224a6, 0xc08])) (.leaf (certificateNat [0xcf5025d5a28f1060, 0x4340413e8139ef07, 0x8584339fb1390e88, 0x7a0927d0092d9e88, 0xad121d1ffcc69445, 0xa2d3]))) (.leaf (certificateNat [0x282a156d4fab0c74, 0x557d9ab6cb95b758, 0x4aeb155b87c2d3b6, 0x45bc5c2dd5316e67, 0x42dfcb16f600b7ce, 0x1eb0]))) (.branch (.branch (.leaf (certificateNat [0x1c6e00e3258716e4, 0x1821086bc6036818, 0x267260306220d808, 0x3934f1c7a70da4c, 0xa9cebe0e51b0738b, 0x37d8])) (.leaf (certificateNat [0x16c9585b88846a20, 0x2de124d7a74b7731, 0xd6f4f85b6695132c, 0xb7ba649fc86de62, 0xa3cf185af8882282, 0xaa23]))) (.leaf (certificateNat [0x23da15f4ce8fa04e, 0x1f49fcfa8f87d15d, 0x812c087d84a3ead3, 0x27dd3a3ed125f6c8, 0x13f03e1f7d60fb89, 0x7de9])))) (.branch (.branch (.branch (.leaf (certificateNat [0x92702091a983df1a, 0xc674423242025a04, 0x856e622a22d92d93, 0xb25f3d1641d4b08e, 0x39532189b0fe4d47, 0x2b24])) (.leaf (certificateNat [0xd7134eb5da55aacf, 0x2c01cf5fae6af66d, 0x2c9effb077cd823e, 0x7ae48b4de42e4861, 0xdd814bebe2475dd1, 0xb099]))) (.leaf (certificateNat [0x3681f1b3e98a6cc5, 0x1188aad104407910, 0x4da6cd6d260b6a2c, 0x407a1036b531b567, 0xb6c165140aad124, 0x6a03]))) (.branch (.branch (.leaf (certificateNat [0x247b01231b091500, 0x1245a0920cc4928a, 0x922844938c24830, 0x8470732493792305, 0xc238a7924d2c92b1, 0x4726])) (.leaf (certificateNat [0x26c2da91d6183686, 0x257642ce8feb8c7c, 0x583c2a2e71360e53, 0x7af3d09b9130686, 0xc610b0a0556d490b, 0xb8d7]))) (.leaf (certificateNat [0x46596a2c4410ce0d, 0x2399151f07475931, 0x31e4c15695cc7dac, 0xd8ff7c47e3a63e5b, 0x6c7d4855b2031eef, 0x8fe9])))))
def rootEdgesPart33 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x9428c48d3e20e93, 0x41856e278b113558, 0x6218cf0c561851b0, 0x41467c0a1b9c4bdb, 0x8002219064f400c7, 0x75])) (.leaf (certificateNat [0x4965324aa7524d26, 0x1d8938ec26092342, 0xec8d89289c3b198, 0x457280c95b11d952, 0x5c021d9db0ecc5, 0x8921]))) (.branch (.leaf (certificateNat [0x222c013211088c7c, 0xab4643a82042104, 0xa998b04a83a23111, 0xa4998aa65b653299, 0x415715133a9899b3, 0x4220])) (.leaf (certificateNat [0xddc2c6e456164aa3, 0xf109fd7c8e95d562, 0x73c7179618ab3b42, 0x8c45a660b4bedce4, 0x2175098178400060, 0x6e42])))) (.branch (.branch (.leaf (certificateNat [0x14e4b4a664253af8, 0xa086432c082803c, 0x250eb02853a14191, 0xc2866c942334ded8, 0xa146150a29705127, 0x28d8])) (.leaf (certificateNat [0x5762c12d8f34fe74, 0x2bada55d4d1ae768, 0x137d096517ed76be, 0x83cf9025ba712e0f, 0x4d40111a84401ee0, 0x4b92]))) (.leaf (certificateNat [0xbd239de69b6e44c3, 0xdec9f2f5cf87a775, 0x8e610b72885318bf, 0xf79b91bbdc59cca2, 0x23dc531ed676f552, 0x2ba1]))))
def rootEdgesPart34 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x8328c3f53e13a93, 0xc14986244b111a58, 0xe214db0a26783031, 0x913b7c0973ac499c, 0x90a989c5204c284f, 0x1921])) (.leaf (certificateNat [0x506ac24252294c55, 0x284c5541d38a0e7c, 0x3428b06803a06b91, 0xa15a648548560da, 0x2d0c1d1a04881b02, 0x51d4]))) (.leaf (certificateNat [0x2ea4856ce2ab0309, 0x14ec883de205e460, 0xaa10c15ba582c61d, 0x15628aaecbe170dc, 0x42f053173a5ab572, 0x5e90]))) (.branch (.branch (.leaf (certificateNat [0x9e52c4f216078ca3, 0xce2d86700c13025b, 0x796e73c76d9dbb3, 0x3bf721de4b0f31f, 0x81c81d0c2c8836a2, 0x3c15])) (.leaf (certificateNat [0x88d882e59f3720f8, 0x9b14885b83323810, 0x8f42634032ddce93, 0x14c342d529d68b4e, 0x1dd22eabe53b01e9, 0x52a6]))) (.leaf (certificateNat [0x3f0259c4524fa844, 0xa041f0902c180458, 0x103024816a63fe45, 0x109d1040d311fae3, 0x93ea911f246a4d23, 0x7124]))))
def rootEdgesPart35 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4295831c4018c11, 0x8328e811a620c82d, 0x192c60cc5804c21, 0xd0cb90832bf4339f, 0x786882433e7219b2, 0xd20])) (.leaf (certificateNat [0xccabe264d613249e, 0x8d78993292d9908a, 0x131d2d98d5c24f21, 0x44a05acc712527d8, 0x84cbdd1df4c13145, 0x99b6]))) (.leaf (certificateNat [0x2a633153e58a9d14, 0x9544403ca0854d9c, 0xcabc7453f3129e95, 0x555f582a72495290, 0x52b0be1581caa00b, 0x5538]))) (.branch (.branch (.leaf (certificateNat [0x99f18ccb0b665657, 0xcd1cea6887433f33, 0x665e872f93f97a9e, 0x34a519a427cd092, 0x980adcd3962698b, 0x3316])) (.leaf (certificateNat [0x59bbe2a596166259, 0x2d0062d682010b04, 0x221808b385854b9d, 0x96b51016a83c8bc1, 0x9b940c6d30576842, 0xb4e1]))) (.leaf (certificateNat [0x47821d7ee8e0a48, 0x5e44e857c2570010, 0x6f26b071f44a3a9e, 0x8794733c93795157, 0x63c0459d8228f2af, 0x796a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x8fb454645fa3f6f8, 0x7cca83f52d1f890, 0x833e661572d0c554, 0x1ce490b5a187f8e, 0x90ee3385e98c3feb, 0x1e46])) (.leaf (certificateNat [0x5373129b29923115, 0x27b1b14dc78a6f72, 0xc1d22064c07538e3, 0xa673d3491126e04, 0xcdd4569e1f14ecb, 0xa759]))) (.leaf (certificateNat [0xb3abf5991f08a8c2, 0x19ca72cc32d64490, 0xcf1506288633b83, 0x43051b8fe8841a44, 0x1a2f15da3c8acf44, 0x69b3]))) (.branch (.branch (.leaf (certificateNat [0xa2dc2d155fe898fe, 0x930646937174878a, 0x89bd3b4d597a67cb, 0x24151308e0813829, 0xa20b9390708854e3, 0x41f3])) (.leaf (certificateNat [0x2672168fce8dac44, 0x6f6e2b7a909be67c, 0xe4800912f045f1c8, 0x340815b6b880b901, 0x4d5691690088f543, 0x44c2]))) (.leaf (certificateNat [0x45003a261f111eb0, 0x618862154208a109, 0x51487e8a33d4370d, 0x7414f455a5a2a92, 0x945633a29d6d164b, 0x8ae6])))))
def rootEdgesPart36 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x83798c0e0b606257, 0xc1dcea0e87407033, 0xe0e4930554582621, 0x107b5803ca8c1e13, 0xd839b3c191860fab, 0x7a6])) (.leaf (certificateNat [0xbbb2423f6192b521, 0xc860421862095d07, 0x90fa3786c19caf09, 0xb95f3dc5a1162748, 0xf469a5e3092670e8, 0x7774]))) (.branch (.leaf (certificateNat [0x2719393fc883c420, 0x54019aa0ab05033a, 0x8a05155067c28236, 0xc50190280c814229, 0x6283841390f89ce4, 0x50a8])) (.leaf (certificateNat [0xa7021eadceb4aa74, 0x2ca1476169f81b49, 0xea5ec3bbb58dcdac, 0x7b3e6dc1e33d79d8, 0xce183e2fadd7798e, 0xc457])))) (.branch (.branch (.leaf (certificateNat [0x1583389a18458cb0, 0xba29853b0a2da7c, 0x5d8b82798617503, 0x2c14f0ce1109644, 0xc158b389a58458eb, 0x2db7])) (.leaf (certificateNat [0x578a76a24e87525a, 0x9951fd620f8b0f5d, 0x16234c92e8ab2ac2, 0x5b13101678344001, 0x558a3e2a28e85a22, 0x9c18]))) (.leaf (certificateNat [0xaa02ed4456eee0b1, 0xdd65a6eaacf72761, 0xeeaeb77273bb5b6, 0xc609143bcbe5dddf, 0xe39b401cd570e687, 0x7384]))))
def rootEdgesPart37 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xcc9d0660c42a825, 0x866960326861693d, 0x832b0a19b7c0ca31, 0x8197620cb1606729, 0xa0d811067c4029a4, 0x1a32])) (.leaf (certificateNat [0xd192c68a1610089f, 0x59299f446c3a4a5b, 0x148ae79b56dc8936, 0x868b580711d292df, 0x50719129344d452f, 0xa4e2]))) (.leaf (certificateNat [0x30f2d155188c4509, 0x17f4b43ea445f010, 0xcc5cb0450433161d, 0xd62d90b183e18818, 0x414b1218c850c5f2, 0x633b]))) (.branch (.branch (.leaf (certificateNat [0x18a9106fc407e8a0, 0xfa5606b69139a3a, 0x862c201c0041f8be, 0xe3f93a1ae954e6c8, 0xc1fd378fed607a49, 0x3fd7])) (.leaf (certificateNat [0x26412a8d888d9a20, 0x6efd2377c85bac3a, 0xd2a309bc05822327, 0x125045e1532f065, 0x23d30c501452d9c2, 0xaa92]))) (.leaf (certificateNat [0x423b1a1296108a86, 0x2119890869084b7c, 0x10a05484e80426ae, 0x860948304211cd0c, 0xa39a98a148404220, 0x8543]))))
def rootEdgesPart38 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x88a13c1d08802233, 0x240c60525b01c2b, 0xe22a7f0ef3a86d1d, 0xf0a14982da2c1410, 0x188c2c4459602129, 0x676])) (.leaf (certificateNat [0x3c298a77e993bd32, 0x235c90e9ccc86560, 0xa53a319e11286708, 0x672f494c31125dc6, 0x74daac1e193d32a9, 0x7fc6]))) (.leaf (certificateNat [0x2c9a49168f6b2074, 0x54116ab4eb05974f, 0x2b54f85a872ad034, 0x25a48cad1c595ce1, 0xc2cfbf16ae98b4d2, 0x5a18]))) (.branch (.branch (.leaf (certificateNat [0x1bc390d89206ee78, 0xded386c66037996, 0x86c89c359481bda2, 0x1ae041bfcb0df9c, 0x81bf1d0c74c46f02, 0x3815])) (.leaf (certificateNat [0x54f2c2d58e8e5e61, 0x5986136d4f8aed6d, 0x76cb24b74244e6c5, 0x323310889082dd82, 0xddbe13daf0885ae3, 0x3ff2]))) (.leaf (certificateNat [0x103821eec690374c, 0x5f18e8f7c627bd22, 0x4f8eb04843d23c1e, 0x57bf8a3e43e152da, 0x43e4d31f162cf891, 0x2080])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa89589144a4880d, 0x8585144007419b31, 0xc2dec2221580e125, 0x618f8511b3e07599, 0x6123530862423f71, 0x2480])) (.leaf (certificateNat [0x3c7274e7d2ad3474, 0x2a41d5508e6a6c61, 0x15654ca96975523e, 0x2cb079120243c81, 0x8d628aeae452d362, 0x7071]))) (.leaf (certificateNat [0xa9aa5d43526d7e7f, 0xdb0962d80b06b24f, 0xd86e76ba6db1733, 0x86845803a9d1b11f, 0xc342ac01d8e8d82f, 0x6c17]))) (.branch (.branch (.leaf (certificateNat [0x23c0d473c4083a08, 0x11b9248f64447a1b, 0xc902f847c692402c, 0x8479902415311f62, 0x42420d11fda08fc2, 0x4861])) (.leaf (certificateNat [0x60c83f0466182e78, 0xf0744e4862113510, 0x78464b6dd221730c, 0x5a463a3d718d024b, 0x9a6ba1f0a4f75607, 0x8144]))) (.leaf (certificateNat [0xc702163a0e8ea262, 0xa3a9b31cab58e94e, 0x8ea49e8eba647343, 0x8754483a9a4239e5, 0x54579123b4221600, 0x8ee4])))))
def rootEdgesPart39 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1b5300ca2a05efe, 0x40f888070200305c, 0x8076850403081d15, 0x203c848233e010dc, 0x20245301165c0852, 0x397])) (.leaf (certificateNat [0xc8fac643160eda9e, 0xd5d58ea30c39435d, 0x127ae78fb69c7a33, 0x876e4e4a33e6515f, 0xa05f11251241284d, 0x8983]))) (.branch (.leaf (certificateNat [0x8ec88136a9899d3e, 0x942c88568331e110, 0x8a1e632f42da7113, 0x345643a901d546ce, 0x829228d4893ea249, 0x5275])) (.leaf (certificateNat [0x3739127904c28220, 0x305cf54a074b7425, 0x93cb1567884dcaac, 0x6142226198cb1110, 0x861ea19ba0e98705, 0xa515])))) (.branch (.branch (.leaf (certificateNat [0x159a1caa10c57a74, 0x8b01f057eb02be4f, 0x573142c1a614b3f, 0x12c306954a10aed2, 0x30cc910958405881, 0x2664])) (.leaf (certificateNat [0x581a82b7231602a0, 0x6c1492d4c440fc10, 0x35a47471130d6196, 0x94ba60d41ac1e552, 0x1496456bedf15e8e, 0xaed9]))) (.leaf (certificateNat [0xb8ada1c5ee8e2cd0, 0x5c7d38e2c8471508, 0x8e37687219c38cad, 0x871a5ab8e271c6ae, 0x238ea71c75c8e3d3, 0x7207]))))
def rootEdgesPart40 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xa8be052d742a0b0, 0x550c02a54c14c7f, 0xa2ba44158188ab88, 0x8160580af278568a, 0x60afc88572122c2f, 0x162a])) (.leaf (certificateNat [0x51704a8a5f0d0ab0, 0x68190ad0c740dd22, 0xd45eba8034ea53a4, 0xe90e90d193e28c1c, 0x206f0828ce994632, 0x6872]))) (.leaf (certificateNat [0xc55417ac90bd714, 0x17ee00bf4b85f93e, 0x8c18445fd100f902, 0x460a2b3039557f8a, 0x830827983524c1e7, 0x6115]))) (.branch (.branch (.leaf (certificateNat [0x9c630ce1182606b7, 0xf79f07bae73b867, 0xa72a74310220dd08, 0x41bb101edbe0e159, 0x41edbe0e58e86224, 0x1bc0])) (.leaf (certificateNat [0x4a6c556f98b75aa1, 0x4804175eb8baea6, 0x28a685a313a36491, 0x1aec4ebfda46ec51, 0x4dda3e2ecdd5764a, 0x6678]))) (.leaf (certificateNat [0x41da220e60107028, 0x20a56104a350a210, 0xe418090a30441b3e, 0x187e1043684e0f81, 0xdc5a95cdd49f13e2, 0x8c32]))))
def rootEdgesPart41 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x874bf83c1f01dada, 0x3c6981dd220b68a, 0x202c2506f1007639, 0x50f4220420c43cc5, 0x8201f43a8e811e5, 0xf85])) (.leaf (certificateNat [0x3c02426f4b0e1854, 0x26fe48f02309beba, 0x9387389c2664e0b0, 0x89a5864e31627131, 0x6cc1880a641a1960, 0x9c82]))) (.leaf (certificateNat [0x2b94e150920ab320, 0x14f8c0ae858571c0, 0xab520571732a1a4, 0x45726cabc2855dd1, 0x22a218957240ab71, 0x57d6]))) (.branch (.branch (.leaf (certificateNat [0x1a6be0d196067874, 0x89744a6a6201aa04, 0x46aa863693a15c18, 0x8360671b52c0d7d2, 0x51ae424d5a106d6f, 0x35d8])) (.leaf (certificateNat [0x1f0cb272582cb8b5, 0x1976a169ae4b4772, 0xc21c20b50091dce0, 0xb523d35c112d444, 0xedab3e2d4d756aab, 0xb547]))) (.leaf (certificateNat [0xb81111ebc4a12220, 0x9e3560f60792c02a, 0xcf3ef879573388b3, 0xc786913bbc81cbe2, 0xc3d9891de258f634, 0x7b43])))) (.branch (.branch (.branch (.leaf (certificateNat [0xff1d0664c429e56, 0x8881603a29216d43, 0x3d0d21de670bf31, 0x11f78b0c6c28885f, 0x400a8a088a9842d2, 0x15d4])) (.leaf (certificateNat [0x77082a5cf952d4c, 0x9cb4c35345969722, 0x1538dea9d5853fa7, 0x564e84d3d3f6a79f, 0x8d3ad42a6d393771, 0xaa10]))) (.leaf (certificateNat [0x3489e8c18ca0dc44, 0x9a6160d28a26934f, 0x4d24fe6997c34b36, 0x6957234d531a5e4, 0xa34f111a706a0de2, 0x6933]))) (.branch (.branch (.leaf (certificateNat [0xa243e1119b2886cd, 0x112a988933a44184, 0xc39a2044d0421e2d, 0x444e2722811098c4, 0xc227ae914d608a47, 0x4547])) (.leaf (certificateNat [0x5fda82fe218cdf50, 0x1b644026208bfa8c, 0x376474b033155791, 0x8bff585ff216ff4f, 0x3a745277213800f, 0xbfb3]))) (.leaf (certificateNat [0x4388a234e991970e, 0x923d84e8a9c37b3e, 0xe8c608c58046333, 0x149142463c612418, 0x62492d6318f31921, 0x8ca8])))))
def rootEdgesPart42 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4e3e025d8c136b0, 0x42658813b4c09885, 0x2142b00a03a04f84, 0x30a4078515301597, 0x58550842984014a1, 0x1a2])) (.leaf (certificateNat [0x4cf30d5f176a32b7, 0xe715b735ac79a263, 0x33c0f89d775ceab9, 0xd9c790b1e3f678df, 0xe4b58d279a733b52, 0x9683]))) (.leaf (certificateNat [0x8f182142232a52f8, 0xd4c84056a0f1f004, 0xab044453c1997c0a, 0x35492ba2b92d6348, 0xaada1d166cceb226, 0x5bb3]))) (.branch (.branch (.leaf (certificateNat [0x17e270be8a85f4cc, 0xbf6285f8cc2fd90, 0x6072c30272180a4, 0xc306220cf880c130, 0xc18bac0c393c6149, 0x30f6])) (.leaf (certificateNat [0x5913e24d59b51e74, 0x4184164cb4b2284, 0x35ea9da903a35791, 0xcb1a9c58ab36c458, 0x791602441c116494, 0x2d30]))) (.leaf (certificateNat [0x3b3be1d95ccec6de, 0x1db0c8ed5387664a, 0xae7e746fd2204588, 0x875d583a4a85db8f, 0xa3b2391dc4f8edef, 0x7734])))) (.branch (.branch (.branch (.leaf (certificateNat [0xd424070cf037d2c, 0x6a52037f2c1b672, 0x838c901bb960dbb9, 0x1c9c00e44b071dc, 0x20c98c85384c2382, 0x1ce2])) (.leaf (certificateNat [0xd331e9e3cc6f1261, 0xd2b10f4e07fa6d3d, 0x550a9fa7b4f40324, 0x1aa058548a8ea214, 0x1d39aee9c96f54ab, 0x5206]))) (.leaf (certificateNat [0x32be3195a70caac0, 0x87e040be60865926, 0xc6084d62d2214c89, 0x165d2d32d964ee49, 0xf30b1f5978e8c666, 0x60e3]))) (.branch (.branch (.leaf (certificateNat [0x1fb4b0e1e2a800f8, 0x70c4081b4c3fd97, 0xa802b039e3a18c91, 0x840b60205be0e219, 0x82079e0f267069ad, 0x34e4])) (.leaf (certificateNat [0x1710c8b844c47e20, 0xa8ece97a44e6d222, 0xd7a6f85c5632e3ae, 0x8bd4a64ac4559adf, 0x5eb044b841a2540, 0xbd91]))) (.leaf (certificateNat [0x438a421bdb10fb4c, 0x1ce1210e25887266, 0x90de208600690a02, 0x7394943922a1d8e, 0x643bb921e1f10eeb, 0x8789])))))
def rootEdgesPart43 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x8991d04c4ca1ec61, 0x4cdbc240b00423e, 0x226c0f0cd8489a3e, 0x40121989b89c0204, 0xd80e95c4e0960f64, 0x2a2])) (.leaf (certificateNat [0x4f627a7acf41a220, 0x574113dcf89ed58, 0x93e0562c32510f11, 0x89f1582519e99ece, 0x6481485919fd3e4f, 0x9f3a]))) (.leaf (certificateNat [0x29b8807b010b8f38, 0x564cc2a945558822, 0x2a9e855ca3a2e499, 0xa5c76f2dfac16692, 0x12bcc25735f0b8ce, 0x5cb9]))) (.branch (.branch (.leaf (certificateNat [0x1ccac0e60e86b261, 0xe55c86749c39a7c, 0x86769c39e3c1cccb, 0x433c4e1cd4b0e45c, 0x219ea40e5a58724e, 0x3a17])) (.leaf (certificateNat [0xdc2b356d98b708c1, 0xa50e2b710f8b866c, 0xf28920b8aa65c4ce, 0x5116225bd0dee304, 0xa16d18ee349646c4, 0x6c03]))) (.leaf (certificateNat [0x93183426010fc8c0, 0x9c30acfe4207f108, 0x8fa797fa3a3f996, 0x67f862bfa311fed6, 0x831c3f5ff1f0ff2c, 0x47e4])))) (.branch (.branch (.branch (.leaf (certificateNat [0x9724bcb564656d0b, 0x893c4a5db4c2eb9d, 0xc4a07a2563a12a98, 0x82515d12bac09510, 0xc12cd3094dfc4b0f, 0x2526])) (.leaf (certificateNat [0x11382248e115894c, 0x248cab4fa4469d10, 0x157cb04b23cd5e9d, 0xcabe961de392afdf, 0x1d2b912cd6957f2, 0xac6c]))) (.leaf (certificateNat [0xb602c1ab546d4c9f, 0xd8c19edc2b76ca58, 0x8dc4f86dc73b5db6, 0x66c17c345ac01f0e, 0xa3729281f488dc82, 0x68c3]))) (.branch (.branch (.leaf (certificateNat [0x1331587448883e20, 0x5294fa8be742aa31, 0x4884c64a75824027, 0x1452852553e12a1d, 0x6255d312a65c92d2, 0x4a69])) (.leaf (certificateNat [0x613453095998514c, 0x30a8549b026ba804, 0x9842568152509c91, 0xc27435829e9b80e, 0xf5db3e13659b492b, 0xc157]))) (.leaf (certificateNat [0xc841fe41cf716445, 0x23a12f1c29349643, 0x7214b790e58c862c, 0xf56f63a8bb0e42d7, 0x5c87b9e3e1a71e6c, 0x9117])))))
def rootEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch rootEdgesPart0 rootEdgesPart1) rootEdgesPart2) (.branch (.branch rootEdgesPart3 rootEdgesPart4) rootEdgesPart5)) (.branch (.branch (.branch rootEdgesPart6 rootEdgesPart7) rootEdgesPart8) (.branch rootEdgesPart9 rootEdgesPart10))) (.branch (.branch (.branch (.branch rootEdgesPart11 rootEdgesPart12) rootEdgesPart13) (.branch (.branch rootEdgesPart14 rootEdgesPart15) rootEdgesPart16)) (.branch (.branch (.branch rootEdgesPart17 rootEdgesPart18) rootEdgesPart19) (.branch rootEdgesPart20 rootEdgesPart21)))) (.branch (.branch (.branch (.branch (.branch rootEdgesPart22 rootEdgesPart23) rootEdgesPart24) (.branch (.branch rootEdgesPart25 rootEdgesPart26) rootEdgesPart27)) (.branch (.branch (.branch rootEdgesPart28 rootEdgesPart29) rootEdgesPart30) (.branch rootEdgesPart31 rootEdgesPart32))) (.branch (.branch (.branch (.branch rootEdgesPart33 rootEdgesPart34) rootEdgesPart35) (.branch (.branch rootEdgesPart36 rootEdgesPart37) rootEdgesPart38)) (.branch (.branch (.branch rootEdgesPart39 rootEdgesPart40) rootEdgesPart41) (.branch rootEdgesPart42 rootEdgesPart43))))) 21)
def rootLinks := directLinks rootOffsets rootEdges 9
def rootSample : Nat × Nat := ((certificateNat [0x8340c070281c0607, 0xc160f06034120d02, 0x816090580c160703, 0x9048642a170985c2, 0x986c161b0c064221, 0x78381d0a874341b0, 0x6230e078341e070, 0x271289c44231088c, 0x150ac522b058ac4c, 0xb8582d148b44a2d, 0xc582e150b84c2e07, 0xc36190cc6233098c, 0x91a8dc6836190d84, 0xd0ec7039188e4523, 0xf8743e1e0f46a3d1, 0x8070101c02071e0, 0x70981c1c070581c, 0x8344c071281c2a, 0x34160d04034080d, 0x44a0d0e0342a0d07, 0xa0f0183c580d1483, 0xf0503c120f0303c0, 0x7058081601058180, 0x582a160985820160, 0x64161305838160d0, 0x170285c06171a058, 0xa05c24170885c0c]), 96)
def rootTags := dagTraceTags rootMask 96 (dagTagBases rootStock (certificateNat [0xffcfe387ff1ff8ff, 0xffe71fc7fc007fff, 0xfffffe007ff23ff8, 0xfffc3c7f18f81fff, 0xe0ffe0f8ffffffff, 0x7fff803fc07f, 0x3fff8000ffff00, 0xff000000ffff8000, 0x3fffff]) (certificateNat [0xba44e1836b0b785b, 0xb5670bc52c1816d4, 0x55aaaa0c4e920eb8, 0x752c345d18b815ae, 0xe0f5a0f09ad34d79, 0x6271ae063b406e, 0x183fbb8000dede00, 0xde000000e37c0030, 0x38001c0603fff77]) 96) 10 rootData
def rootCutsForPart0 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3f43e3, 0x100000000000f00])) (.leaf (certificateNat [0x0, 0xf0000000a010000]))) (.branch (.leaf (certificateNat [0x100c081a14060004, 0x18020000103110])) (.leaf (certificateNat [0x8000f0200, 0x430000060000])))) (.branch (.branch (.leaf (certificateNat [0x100042000310000, 0xad01000800])) (.leaf (certificateNat [0x4f00, 0x400002c00]))) (.leaf (certificateNat [0x0, 0x100001000000000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x4f00000000000d00, 0xf00000200])) (.leaf (certificateNat [0x101004000018100, 0x100010000]))) (.leaf (certificateNat [0x0, 0x80000000f000200]))) (.branch (.branch (.leaf (certificateNat [0x1390000000000, 0x900000000010000])) (.leaf (certificateNat [0x800002f0002004e, 0x2f6f2f000800]))) (.leaf (certificateNat [0x2b01010100000000, 0x10]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4300000000004f, 0x100020000000000])) (.leaf (certificateNat [0x20000, 0x30000000000]))) (.leaf (certificateNat [0xa9010c0005010101, 0x10001000000]))) (.branch (.branch (.leaf (certificateNat [0x300, 0x10000000])) (.leaf (certificateNat [0x40000400000, 0xd00000d]))) (.leaf (certificateNat [0x200000001000000, 0x6f01000000010000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1f01080000000000, 0x100010000])) (.leaf (certificateNat [0x0, 0x30000025f000003]))) (.leaf (certificateNat [0xf0100, 0x480000000000]))) (.branch (.branch (.leaf (certificateNat [0x4000900000001, 0x139010000001000])) (.leaf (certificateNat [0x2000447000000, 0x2f000000]))) (.leaf (certificateNat [0x2000202030000, 0x100000000017f00]))))))
def rootCutsForPart1 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc000000, 0x820080820000cb00])) (.leaf 0x100)) (.branch (.leaf (certificateNat [0x22000000, 0x2b04000000])) (.leaf (certificateNat [0x1faf4b00084f0000, 0x281e00002000])))) (.branch (.branch (.leaf (certificateNat [0x8000000af060006, 0x3fffaf00000800])) (.leaf (certificateNat [0xcb00000006040b, 0x4a03000000]))) (.leaf (certificateNat [0xf0101010000, 0x2010000022000400])))) (.branch (.branch (.branch (.leaf (certificateNat [0xef4300000f000000, 0x1000000001f])) (.leaf 0x8500010000000000)) (.leaf (certificateNat [0x21000020000040, 0x104000005000000]))) (.branch (.branch (.leaf (certificateNat [0x2100020000, 0x2100000002])) (.leaf (certificateNat [0x204003fef00, 0x2f01002010140000]))) (.leaf (certificateNat [0x4000000200, 0x200000000]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x10f0001000000, 0x100010001000103])) (.leaf (certificateNat [0x5f000000, 0x201000002020002]))) (.leaf (certificateNat [0xa000000af002000, 0x200000000000c00]))) (.branch (.branch (.leaf (certificateNat [0xf1010, 0x404000020000031])) (.leaf (certificateNat [0x100201210000000, 0x2f]))) (.leaf (certificateNat [0x870100000001, 0x44000f00000002])))) (.branch (.branch (.branch (.leaf (certificateNat [0x30300200000400, 0x1000000182f0000])) (.leaf (certificateNat [0x2d010a0100020004, 0x10f010100000000]))) (.leaf (certificateNat [0x40000400c, 0x880000020000148f]))) (.branch (.branch (.leaf (certificateNat [0x200000010, 0x108f0300000001])) (.leaf (certificateNat [0x8002a5e000000, 0x6f00080f00024400]))) (.leaf (certificateNat [0x1000100000000, 0x200000f00010301]))))))
def rootCutsForPart2 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x8b00000000])) (.leaf (certificateNat [0x10f010100010000, 0xc08000801480000]))) (.branch (.leaf (certificateNat [0x7e01040000000000, 0x4000081818000018])) (.leaf (certificateNat [0x4000004066000100, 0x8470000084b00])))) (.branch (.branch (.leaf (certificateNat [0x10002430000000, 0x2208000a00000004])) (.leaf (certificateNat [0x700040000, 0x870300000001]))) (.leaf (certificateNat [0x200002200000000, 0x40010002f020000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x44040f000000, 0xb0000000000040d])) (.leaf (certificateNat [0x40000000102d01, 0xd0000400000]))) (.leaf (certificateNat [0xf00080c08080048, 0xf000008000c0000]))) (.branch (.branch (.leaf (certificateNat [0x30f20000, 0x100000200])) (.leaf (certificateNat [0xc000c0000000405, 0x22017fef0f]))) (.leaf (certificateNat [0x4200004040420000, 0x102f]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3000041000000, 0x200020000])) (.leaf (certificateNat [0x802000000, 0x2000000]))) (.leaf (certificateNat [0x8b0200, 0x1000002400000200]))) (.branch (.branch (.leaf (certificateNat [0x5000000000000, 0x100010000])) (.leaf (certificateNat [0x4e0004000000006f, 0x4020000044400]))) (.leaf (certificateNat [0x400000000000, 0xd000d])))) (.branch (.branch (.branch (.leaf 0x11000000) (.leaf (certificateNat [0x1020001004f0000, 0xf00010001020000]))) (.leaf (certificateNat [0x2202000020000000, 0x2000620020020000]))) (.branch (.branch (.leaf (certificateNat [0x30, 0x8180000000004])) (.leaf (certificateNat [0x200044f00000000, 0x4000f000000]))) (.leaf (certificateNat [0x440040b00000400, 0x3f000000060104]))))))
def rootCutsForPart3 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x10000000f00, 0x14300])) (.leaf (certificateNat [0x0, 0x1d0800000000]))) (.leaf (certificateNat [0x1920000002000010, 0x2010000000000001]))) (.branch (.branch (.leaf (certificateNat [0x0, 0x100000000])) (.leaf (certificateNat [0x5e01000000007f, 0x100040000000100]))) (.leaf (certificateNat [0x4000600002f1010, 0x284040004020a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x9f30000000, 0x10000])) (.leaf (certificateNat [0xef010000004901, 0x302041f00000000]))) (.leaf (certificateNat [0x4d0001000000, 0x204000000]))) (.branch (.branch (.leaf (certificateNat [0x200000000003110, 0x1100200000000])) (.leaf (certificateNat [0x200000000, 0x4020a000400002f]))) (.leaf (certificateNat [0x400040000021, 0x630040000000]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x7f030000000100, 0x20000000000])) (.leaf (certificateNat [0x4050d08000000, 0xd00000d00000000]))) (.leaf (certificateNat [0x7eafab, 0x8]))) (.branch (.branch (.leaf (certificateNat [0x43f040004010004, 0xfb3f0008040800])) (.leaf (certificateNat [0x208002b00404000, 0x202080000000000]))) (.leaf (certificateNat [0x4b010000, 0x2121ffe300000f00])))) (.branch (.branch (.branch (.leaf (certificateNat [0x4f000800, 0x2200])) (.leaf (certificateNat [0xd01000a01000f, 0x6f000000007f8300]))) (.leaf (certificateNat [0x4f02000010070800, 0x2fef]))) (.branch (.branch (.leaf 0x10000000000000) (.leaf (certificateNat [0x700000d00000800, 0x1f00006f0f000006]))) (.leaf (certificateNat [0x430202000000, 0x20000]))))))
def rootCutsForPart4 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2f00000000, 0x7e00000000000000])) (.leaf (certificateNat [0x800000b03030000, 0x2a005fef0b000800]))) (.branch (.leaf 0xafef3b0818) (.leaf (certificateNat [0x8000b00000002, 0x1470040016fab])))) (.branch (.branch (.leaf (certificateNat [0x0, 0xbf0001010200])) (.leaf (certificateNat [0x660000004f0200, 0x4f00000000000000]))) (.leaf (certificateNat [0x2010001000, 0x4700000000008000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1000000470000, 0x200000007030000])) (.leaf (certificateNat [0x144006d00010000, 0x100000000000001]))) (.leaf (certificateNat [0xd00080008, 0xf010a00]))) (.branch (.branch (.leaf (certificateNat [0x500000000010000, 0x30001])) (.leaf (certificateNat [0xa0000005f0000, 0x60f0f2f00]))) (.leaf (certificateNat [0x0, 0x1000001]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xb000000, 0x4f000000000000])) (.leaf (certificateNat [0x300000000000001, 0xf00030000000000]))) (.leaf (certificateNat [0x1001000000000000, 0x103010001]))) (.branch (.branch (.leaf (certificateNat [0x400000000000003, 0x2020c0400001000])) (.leaf (certificateNat [0x2084f040400, 0x200000000102f4a]))) (.leaf (certificateNat [0x2000000000000, 0x400000102f000000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x400003f0102, 0x139010000000010])) (.leaf (certificateNat [0x3030203000002, 0x100000000]))) (.leaf (certificateNat [0x400001422600022, 0x6f040c104000]))) (.branch (.branch (.leaf (certificateNat [0x100000900000000, 0x200000400000000])) (.leaf (certificateNat [0xf00000000004f03, 0x5ee767000000]))) (.leaf (certificateNat [0x501014001400025, 0x7f03430000]))))))
def rootCutsForPart5 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf 0x6f00800002) (.leaf (certificateNat [0x500, 0x1]))) (.branch (.leaf (certificateNat [0xc0c020000000100, 0xab000606000000])) (.leaf 0xe300))) (.branch (.branch (.leaf (certificateNat [0x0, 0x2b00000020010000])) (.leaf (certificateNat [0x30ef8300000f0000, 0x300000000000003e]))) (.leaf (certificateNat [0x400020004000000, 0x10020a])))) (.branch (.branch (.branch (.leaf 0x7e300101000000) (.leaf (certificateNat [0xd004400000d000d, 0xa900000400]))) (.leaf (certificateNat [0x420004000057, 0x20000000000]))) (.branch (.branch (.leaf (certificateNat [0x10000026f2300, 0x400000000000000])) (.leaf (certificateNat [0x200000000000000, 0x2007000000000000]))) (.leaf (certificateNat [0x2, 0x100000000634200]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc30023, 0x2000000010000])) (.leaf (certificateNat [0x8000d02020001, 0x500]))) (.leaf (certificateNat [0xab00020200000004, 0xc080008000800]))) (.branch (.branch (.leaf (certificateNat [0x3f1020000a040401, 0xe008400000000])) (.leaf (certificateNat [0x4f02020400000000, 0x80002000a0020]))) (.leaf (certificateNat [0xb00000000000d00, 0xab0000000006])))) (.branch (.branch (.branch (.leaf (certificateNat [0x20000100001, 0x80f84])) (.leaf (certificateNat [0x4010a0101060100, 0x1000000020d0104]))) (.leaf (certificateNat [0x1f0400000600, 0x5f0000]))) (.branch (.branch (.leaf (certificateNat [0x2001200001000, 0xf10b00000009bb00])) (.leaf (certificateNat [0x547000010002f, 0x146f00000000]))) (.leaf (certificateNat [0x5000000000000, 0x5b00]))))))
def rootCutsForPart6 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf 0xac00000000000000) (.leaf (certificateNat [0xc0000004f000008, 0x282de14f00080000]))) (.branch (.leaf (certificateNat [0x20180010080000, 0x4f0000000300])) (.leaf (certificateNat [0x4f006febab, 0x84f000000006e00])))) (.branch (.branch (.leaf (certificateNat [0x2f001000, 0x40400040a0084])) (.leaf (certificateNat [0xf00000002, 0xd00]))) (.leaf (certificateNat [0x10102000, 0x2d000a0000])))) (.branch (.branch (.branch (.leaf (certificateNat [0xb0000000000, 0x4b03000000])) (.leaf (certificateNat [0x84d00000d000007, 0x65000000000900]))) (.leaf (certificateNat [0x22004f02eb, 0x50022e5000000000]))) (.branch (.branch (.leaf (certificateNat [0x2000, 0x1100])) (.leaf (certificateNat [0x4f00020808, 0x84f020a00000e00]))) (.leaf (certificateNat [0x200000000e20202, 0x63030200]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1000001000000, 0x10000000000])) (.leaf (certificateNat [0x2d0202020000, 0x200000000000000]))) (.leaf (certificateNat [0x18, 0x80e003410100000]))) (.branch (.branch (.leaf (certificateNat [0x7003000100850101, 0x1000100000000000])) (.leaf (certificateNat [0x6f0000084800006f, 0x2003f6f]))) (.leaf (certificateNat [0x102f000002084f, 0x6700000000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x100000000, 0x100000900])) (.leaf (certificateNat [0x301000100010144, 0x1010601010144]))) (.leaf (certificateNat [0x44f10000012, 0x404000000]))) (.branch (.branch (.leaf (certificateNat [0x20a0800, 0x730000])) (.leaf (certificateNat [0x8f000000040f, 0x22001f2f87000c0c]))) (.leaf (certificateNat [0x80100480001, 0x100021b00006f7f]))))))
def rootCutsForPart7 : Packed := (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x100020000, 0x100000001000002])) (.leaf (certificateNat [0x10004020002, 0xe3000400010000]))) (.leaf 0x100000000000000)) (.branch (.branch (.leaf (certificateNat [0x200220000470000, 0x282f000000000000])) (.leaf (certificateNat [0x400015e48480004, 0x4000102f010200]))) (.leaf (certificateNat [0xa08002f040000, 0x83e308])))) (.branch (.branch (.branch (.leaf (certificateNat [0x6f008a0080018400, 0x100])) (.leaf (certificateNat [0x105010001000000, 0x80000000f0001]))) (.leaf (certificateNat [0x220000000, 0x3000201000000]))) (.branch (.branch (.leaf 0x390000081800) (.leaf (certificateNat [0x1f670008002f00, 0x5e00000002]))) (.leaf (certificateNat [0x2300004000000000, 0x201000062004000]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4000000f0000, 0xd000040000000])) (.leaf (certificateNat [0x4d000000000000, 0x400000000]))) (.leaf (certificateNat [0x8040800080008, 0x8080c02080800]))) (.branch (.branch (.leaf (certificateNat [0x800000000, 0x18])) (.leaf (certificateNat [0xe00000008000c, 0x4004480000002f06]))) (.leaf (certificateNat [0x7f0000000000, 0x200000000006300])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1000000102f08, 0xaf0200040010])) (.leaf (certificateNat [0x3e00000001, 0x1014f000000]))) (.leaf (certificateNat [0x200000000000000, 0x62117f00000001]))) (.branch (.branch (.leaf (certificateNat [0x1000000000001, 0x3d1000040010000f])) (.leaf (certificateNat [0x106060200000200, 0x25a00000000]))) (.leaf (certificateNat [0x30008000b, 0xb02020800000000]))))))
def rootCutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch rootCutsForPart0 rootCutsForPart1) (.branch rootCutsForPart2 rootCutsForPart3)) (.branch (.branch rootCutsForPart4 rootCutsForPart5) (.branch rootCutsForPart6 rootCutsForPart7))) 8) i) rootCuts
theorem rootCutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ rootCutsFor i) : x ∈ rootCuts := by
  exact selectCuts_subset rootCuts _ x hx
def rootCheck (i : Nat) := dagCheckNode rootMask rootGoal rootChart (dagKnownCloses rootGoal (rootCutsFor i)) 3154 rootStates noMoves rootLinks rootSample rootTags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootAutos : DagMovesOK rootMask rootGoal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootRoots : dagCheckRoots rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) rootWitnesses (dagRef 3154 rootStates noMoves rootLinks 0) rootStock 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock0 : treeBlock 0 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock13 : treeBlock 13 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock26 : treeBlock 26 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock39 : treeBlock 39 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock52 : treeBlock 52 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock65 : treeBlock 65 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock78 : treeBlock 78 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock91 : treeBlock 91 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock104 : treeBlock 104 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock117 : treeBlock 117 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock130 : treeBlock 130 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock143 : treeBlock 143 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock156 : treeBlock 156 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock169 : treeBlock 169 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock182 : treeBlock 182 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock195 : treeBlock 195 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock208 : treeBlock 208 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock221 : treeBlock 221 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock234 : treeBlock 234 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock247 : treeBlock 247 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock260 : treeBlock 260 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock273 : treeBlock 273 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock286 : treeBlock 286 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock299 : treeBlock 299 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock312 : treeBlock 312 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock325 : treeBlock 325 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock338 : treeBlock 338 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock351 : treeBlock 351 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock364 : treeBlock 364 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock377 : treeBlock 377 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock390 : treeBlock 390 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock403 : treeBlock 403 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock416 : treeBlock 416 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock429 : treeBlock 429 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock442 : treeBlock 442 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock455 : treeBlock 455 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock468 : treeBlock 468 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock481 : treeBlock 481 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock494 : treeBlock 494 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock507 : treeBlock 507 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock520 : treeBlock 520 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock533 : treeBlock 533 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock546 : treeBlock 546 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock559 : treeBlock 559 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock572 : treeBlock 572 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock585 : treeBlock 585 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock598 : treeBlock 598 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock611 : treeBlock 611 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock624 : treeBlock 624 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock637 : treeBlock 637 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock650 : treeBlock 650 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock663 : treeBlock 663 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock676 : treeBlock 676 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock689 : treeBlock 689 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock702 : treeBlock 702 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock715 : treeBlock 715 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock728 : treeBlock 728 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock741 : treeBlock 741 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock754 : treeBlock 754 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock767 : treeBlock 767 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock780 : treeBlock 780 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock793 : treeBlock 793 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock806 : treeBlock 806 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock819 : treeBlock 819 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock832 : treeBlock 832 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock845 : treeBlock 845 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock858 : treeBlock 858 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock871 : treeBlock 871 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock884 : treeBlock 884 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock897 : treeBlock 897 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock910 : treeBlock 910 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock923 : treeBlock 923 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock936 : treeBlock 936 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock949 : treeBlock 949 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock962 : treeBlock 962 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock975 : treeBlock 975 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock988 : treeBlock 988 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1001 : treeBlock 1001 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1014 : treeBlock 1014 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1027 : treeBlock 1027 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1040 : treeBlock 1040 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1053 : treeBlock 1053 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1066 : treeBlock 1066 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1079 : treeBlock 1079 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1092 : treeBlock 1092 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1105 : treeBlock 1105 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1118 : treeBlock 1118 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1131 : treeBlock 1131 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1144 : treeBlock 1144 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1157 : treeBlock 1157 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1170 : treeBlock 1170 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1183 : treeBlock 1183 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1196 : treeBlock 1196 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1209 : treeBlock 1209 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1222 : treeBlock 1222 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1235 : treeBlock 1235 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1248 : treeBlock 1248 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1261 : treeBlock 1261 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1274 : treeBlock 1274 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1287 : treeBlock 1287 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1300 : treeBlock 1300 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1313 : treeBlock 1313 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1326 : treeBlock 1326 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1339 : treeBlock 1339 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1352 : treeBlock 1352 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1365 : treeBlock 1365 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1378 : treeBlock 1378 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1391 : treeBlock 1391 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1404 : treeBlock 1404 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1417 : treeBlock 1417 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1430 : treeBlock 1430 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1443 : treeBlock 1443 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1456 : treeBlock 1456 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1469 : treeBlock 1469 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1482 : treeBlock 1482 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1495 : treeBlock 1495 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1508 : treeBlock 1508 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1521 : treeBlock 1521 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1534 : treeBlock 1534 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1547 : treeBlock 1547 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1560 : treeBlock 1560 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1573 : treeBlock 1573 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1586 : treeBlock 1586 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1599 : treeBlock 1599 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1612 : treeBlock 1612 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1625 : treeBlock 1625 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1638 : treeBlock 1638 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1651 : treeBlock 1651 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1664 : treeBlock 1664 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1677 : treeBlock 1677 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1690 : treeBlock 1690 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1703 : treeBlock 1703 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1716 : treeBlock 1716 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1729 : treeBlock 1729 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1742 : treeBlock 1742 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1755 : treeBlock 1755 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1768 : treeBlock 1768 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1781 : treeBlock 1781 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1794 : treeBlock 1794 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1807 : treeBlock 1807 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1820 : treeBlock 1820 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1833 : treeBlock 1833 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1846 : treeBlock 1846 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1859 : treeBlock 1859 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1872 : treeBlock 1872 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1885 : treeBlock 1885 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1898 : treeBlock 1898 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1911 : treeBlock 1911 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1924 : treeBlock 1924 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1937 : treeBlock 1937 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1950 : treeBlock 1950 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1963 : treeBlock 1963 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1976 : treeBlock 1976 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1989 : treeBlock 1989 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2002 : treeBlock 2002 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2015 : treeBlock 2015 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2028 : treeBlock 2028 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2041 : treeBlock 2041 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2054 : treeBlock 2054 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2067 : treeBlock 2067 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2080 : treeBlock 2080 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2093 : treeBlock 2093 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2106 : treeBlock 2106 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2119 : treeBlock 2119 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2132 : treeBlock 2132 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2145 : treeBlock 2145 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2158 : treeBlock 2158 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2171 : treeBlock 2171 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2184 : treeBlock 2184 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2197 : treeBlock 2197 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2210 : treeBlock 2210 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2223 : treeBlock 2223 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2236 : treeBlock 2236 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2249 : treeBlock 2249 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2262 : treeBlock 2262 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2275 : treeBlock 2275 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2288 : treeBlock 2288 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2301 : treeBlock 2301 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2314 : treeBlock 2314 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2327 : treeBlock 2327 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2340 : treeBlock 2340 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2353 : treeBlock 2353 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2366 : treeBlock 2366 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2379 : treeBlock 2379 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2392 : treeBlock 2392 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2405 : treeBlock 2405 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2418 : treeBlock 2418 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2431 : treeBlock 2431 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2444 : treeBlock 2444 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2457 : treeBlock 2457 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2470 : treeBlock 2470 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2483 : treeBlock 2483 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2496 : treeBlock 2496 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2509 : treeBlock 2509 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2522 : treeBlock 2522 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2535 : treeBlock 2535 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2548 : treeBlock 2548 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2561 : treeBlock 2561 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2574 : treeBlock 2574 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2587 : treeBlock 2587 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2600 : treeBlock 2600 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2613 : treeBlock 2613 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2626 : treeBlock 2626 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2639 : treeBlock 2639 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2652 : treeBlock 2652 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2665 : treeBlock 2665 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2678 : treeBlock 2678 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2691 : treeBlock 2691 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2704 : treeBlock 2704 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2717 : treeBlock 2717 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2730 : treeBlock 2730 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2743 : treeBlock 2743 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2756 : treeBlock 2756 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2769 : treeBlock 2769 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2782 : treeBlock 2782 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2795 : treeBlock 2795 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2808 : treeBlock 2808 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2821 : treeBlock 2821 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2834 : treeBlock 2834 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2847 : treeBlock 2847 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2860 : treeBlock 2860 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2873 : treeBlock 2873 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2886 : treeBlock 2886 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2899 : treeBlock 2899 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2912 : treeBlock 2912 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2925 : treeBlock 2925 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2938 : treeBlock 2938 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2951 : treeBlock 2951 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2964 : treeBlock 2964 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2977 : treeBlock 2977 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2990 : treeBlock 2990 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3003 : treeBlock 3003 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3016 : treeBlock 3016 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3029 : treeBlock 3029 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3042 : treeBlock 3042 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3055 : treeBlock 3055 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3068 : treeBlock 3068 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3081 : treeBlock 3081 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3094 : treeBlock 3094 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3107 : treeBlock 3107 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3120 : treeBlock 3120 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3133 : treeBlock 3133 13 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3146 : treeBlock 3146 8 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def rootBlocks : treeBlock 0 3154 rootCheck = true := (@treeBlock_merge 0 1573 1581 rootCheck (@treeBlock_merge 0 780 793 rootCheck (@treeBlock_merge 0 390 390 rootCheck (@treeBlock_merge 0 195 195 rootCheck (@treeBlock_merge 0 91 104 rootCheck (@treeBlock_merge 0 39 52 rootCheck (@treeBlock_merge 0 13 26 rootCheck rootBlock0 (@treeBlock_merge 13 13 13 rootCheck rootBlock13 rootBlock26)) (@treeBlock_merge 39 26 26 rootCheck (@treeBlock_merge 39 13 13 rootCheck rootBlock39 rootBlock52) (@treeBlock_merge 65 13 13 rootCheck rootBlock65 rootBlock78))) (@treeBlock_merge 91 52 52 rootCheck (@treeBlock_merge 91 26 26 rootCheck (@treeBlock_merge 91 13 13 rootCheck rootBlock91 rootBlock104) (@treeBlock_merge 117 13 13 rootCheck rootBlock117 rootBlock130)) (@treeBlock_merge 143 26 26 rootCheck (@treeBlock_merge 143 13 13 rootCheck rootBlock143 rootBlock156) (@treeBlock_merge 169 13 13 rootCheck rootBlock169 rootBlock182)))) (@treeBlock_merge 195 91 104 rootCheck (@treeBlock_merge 195 39 52 rootCheck (@treeBlock_merge 195 13 26 rootCheck rootBlock195 (@treeBlock_merge 208 13 13 rootCheck rootBlock208 rootBlock221)) (@treeBlock_merge 234 26 26 rootCheck (@treeBlock_merge 234 13 13 rootCheck rootBlock234 rootBlock247) (@treeBlock_merge 260 13 13 rootCheck rootBlock260 rootBlock273))) (@treeBlock_merge 286 52 52 rootCheck (@treeBlock_merge 286 26 26 rootCheck (@treeBlock_merge 286 13 13 rootCheck rootBlock286 rootBlock299) (@treeBlock_merge 312 13 13 rootCheck rootBlock312 rootBlock325)) (@treeBlock_merge 338 26 26 rootCheck (@treeBlock_merge 338 13 13 rootCheck rootBlock338 rootBlock351) (@treeBlock_merge 364 13 13 rootCheck rootBlock364 rootBlock377))))) (@treeBlock_merge 390 195 195 rootCheck (@treeBlock_merge 390 91 104 rootCheck (@treeBlock_merge 390 39 52 rootCheck (@treeBlock_merge 390 13 26 rootCheck rootBlock390 (@treeBlock_merge 403 13 13 rootCheck rootBlock403 rootBlock416)) (@treeBlock_merge 429 26 26 rootCheck (@treeBlock_merge 429 13 13 rootCheck rootBlock429 rootBlock442) (@treeBlock_merge 455 13 13 rootCheck rootBlock455 rootBlock468))) (@treeBlock_merge 481 52 52 rootCheck (@treeBlock_merge 481 26 26 rootCheck (@treeBlock_merge 481 13 13 rootCheck rootBlock481 rootBlock494) (@treeBlock_merge 507 13 13 rootCheck rootBlock507 rootBlock520)) (@treeBlock_merge 533 26 26 rootCheck (@treeBlock_merge 533 13 13 rootCheck rootBlock533 rootBlock546) (@treeBlock_merge 559 13 13 rootCheck rootBlock559 rootBlock572)))) (@treeBlock_merge 585 91 104 rootCheck (@treeBlock_merge 585 39 52 rootCheck (@treeBlock_merge 585 13 26 rootCheck rootBlock585 (@treeBlock_merge 598 13 13 rootCheck rootBlock598 rootBlock611)) (@treeBlock_merge 624 26 26 rootCheck (@treeBlock_merge 624 13 13 rootCheck rootBlock624 rootBlock637) (@treeBlock_merge 650 13 13 rootCheck rootBlock650 rootBlock663))) (@treeBlock_merge 676 52 52 rootCheck (@treeBlock_merge 676 26 26 rootCheck (@treeBlock_merge 676 13 13 rootCheck rootBlock676 rootBlock689) (@treeBlock_merge 702 13 13 rootCheck rootBlock702 rootBlock715)) (@treeBlock_merge 728 26 26 rootCheck (@treeBlock_merge 728 13 13 rootCheck rootBlock728 rootBlock741) (@treeBlock_merge 754 13 13 rootCheck rootBlock754 rootBlock767)))))) (@treeBlock_merge 780 390 403 rootCheck (@treeBlock_merge 780 195 195 rootCheck (@treeBlock_merge 780 91 104 rootCheck (@treeBlock_merge 780 39 52 rootCheck (@treeBlock_merge 780 13 26 rootCheck rootBlock780 (@treeBlock_merge 793 13 13 rootCheck rootBlock793 rootBlock806)) (@treeBlock_merge 819 26 26 rootCheck (@treeBlock_merge 819 13 13 rootCheck rootBlock819 rootBlock832) (@treeBlock_merge 845 13 13 rootCheck rootBlock845 rootBlock858))) (@treeBlock_merge 871 52 52 rootCheck (@treeBlock_merge 871 26 26 rootCheck (@treeBlock_merge 871 13 13 rootCheck rootBlock871 rootBlock884) (@treeBlock_merge 897 13 13 rootCheck rootBlock897 rootBlock910)) (@treeBlock_merge 923 26 26 rootCheck (@treeBlock_merge 923 13 13 rootCheck rootBlock923 rootBlock936) (@treeBlock_merge 949 13 13 rootCheck rootBlock949 rootBlock962)))) (@treeBlock_merge 975 91 104 rootCheck (@treeBlock_merge 975 39 52 rootCheck (@treeBlock_merge 975 13 26 rootCheck rootBlock975 (@treeBlock_merge 988 13 13 rootCheck rootBlock988 rootBlock1001)) (@treeBlock_merge 1014 26 26 rootCheck (@treeBlock_merge 1014 13 13 rootCheck rootBlock1014 rootBlock1027) (@treeBlock_merge 1040 13 13 rootCheck rootBlock1040 rootBlock1053))) (@treeBlock_merge 1066 52 52 rootCheck (@treeBlock_merge 1066 26 26 rootCheck (@treeBlock_merge 1066 13 13 rootCheck rootBlock1066 rootBlock1079) (@treeBlock_merge 1092 13 13 rootCheck rootBlock1092 rootBlock1105)) (@treeBlock_merge 1118 26 26 rootCheck (@treeBlock_merge 1118 13 13 rootCheck rootBlock1118 rootBlock1131) (@treeBlock_merge 1144 13 13 rootCheck rootBlock1144 rootBlock1157))))) (@treeBlock_merge 1170 195 208 rootCheck (@treeBlock_merge 1170 91 104 rootCheck (@treeBlock_merge 1170 39 52 rootCheck (@treeBlock_merge 1170 13 26 rootCheck rootBlock1170 (@treeBlock_merge 1183 13 13 rootCheck rootBlock1183 rootBlock1196)) (@treeBlock_merge 1209 26 26 rootCheck (@treeBlock_merge 1209 13 13 rootCheck rootBlock1209 rootBlock1222) (@treeBlock_merge 1235 13 13 rootCheck rootBlock1235 rootBlock1248))) (@treeBlock_merge 1261 52 52 rootCheck (@treeBlock_merge 1261 26 26 rootCheck (@treeBlock_merge 1261 13 13 rootCheck rootBlock1261 rootBlock1274) (@treeBlock_merge 1287 13 13 rootCheck rootBlock1287 rootBlock1300)) (@treeBlock_merge 1313 26 26 rootCheck (@treeBlock_merge 1313 13 13 rootCheck rootBlock1313 rootBlock1326) (@treeBlock_merge 1339 13 13 rootCheck rootBlock1339 rootBlock1352)))) (@treeBlock_merge 1365 104 104 rootCheck (@treeBlock_merge 1365 52 52 rootCheck (@treeBlock_merge 1365 26 26 rootCheck (@treeBlock_merge 1365 13 13 rootCheck rootBlock1365 rootBlock1378) (@treeBlock_merge 1391 13 13 rootCheck rootBlock1391 rootBlock1404)) (@treeBlock_merge 1417 26 26 rootCheck (@treeBlock_merge 1417 13 13 rootCheck rootBlock1417 rootBlock1430) (@treeBlock_merge 1443 13 13 rootCheck rootBlock1443 rootBlock1456))) (@treeBlock_merge 1469 52 52 rootCheck (@treeBlock_merge 1469 26 26 rootCheck (@treeBlock_merge 1469 13 13 rootCheck rootBlock1469 rootBlock1482) (@treeBlock_merge 1495 13 13 rootCheck rootBlock1495 rootBlock1508)) (@treeBlock_merge 1521 26 26 rootCheck (@treeBlock_merge 1521 13 13 rootCheck rootBlock1521 rootBlock1534) (@treeBlock_merge 1547 13 13 rootCheck rootBlock1547 rootBlock1560))))))) (@treeBlock_merge 1573 780 801 rootCheck (@treeBlock_merge 1573 390 390 rootCheck (@treeBlock_merge 1573 195 195 rootCheck (@treeBlock_merge 1573 91 104 rootCheck (@treeBlock_merge 1573 39 52 rootCheck (@treeBlock_merge 1573 13 26 rootCheck rootBlock1573 (@treeBlock_merge 1586 13 13 rootCheck rootBlock1586 rootBlock1599)) (@treeBlock_merge 1612 26 26 rootCheck (@treeBlock_merge 1612 13 13 rootCheck rootBlock1612 rootBlock1625) (@treeBlock_merge 1638 13 13 rootCheck rootBlock1638 rootBlock1651))) (@treeBlock_merge 1664 52 52 rootCheck (@treeBlock_merge 1664 26 26 rootCheck (@treeBlock_merge 1664 13 13 rootCheck rootBlock1664 rootBlock1677) (@treeBlock_merge 1690 13 13 rootCheck rootBlock1690 rootBlock1703)) (@treeBlock_merge 1716 26 26 rootCheck (@treeBlock_merge 1716 13 13 rootCheck rootBlock1716 rootBlock1729) (@treeBlock_merge 1742 13 13 rootCheck rootBlock1742 rootBlock1755)))) (@treeBlock_merge 1768 91 104 rootCheck (@treeBlock_merge 1768 39 52 rootCheck (@treeBlock_merge 1768 13 26 rootCheck rootBlock1768 (@treeBlock_merge 1781 13 13 rootCheck rootBlock1781 rootBlock1794)) (@treeBlock_merge 1807 26 26 rootCheck (@treeBlock_merge 1807 13 13 rootCheck rootBlock1807 rootBlock1820) (@treeBlock_merge 1833 13 13 rootCheck rootBlock1833 rootBlock1846))) (@treeBlock_merge 1859 52 52 rootCheck (@treeBlock_merge 1859 26 26 rootCheck (@treeBlock_merge 1859 13 13 rootCheck rootBlock1859 rootBlock1872) (@treeBlock_merge 1885 13 13 rootCheck rootBlock1885 rootBlock1898)) (@treeBlock_merge 1911 26 26 rootCheck (@treeBlock_merge 1911 13 13 rootCheck rootBlock1911 rootBlock1924) (@treeBlock_merge 1937 13 13 rootCheck rootBlock1937 rootBlock1950))))) (@treeBlock_merge 1963 195 195 rootCheck (@treeBlock_merge 1963 91 104 rootCheck (@treeBlock_merge 1963 39 52 rootCheck (@treeBlock_merge 1963 13 26 rootCheck rootBlock1963 (@treeBlock_merge 1976 13 13 rootCheck rootBlock1976 rootBlock1989)) (@treeBlock_merge 2002 26 26 rootCheck (@treeBlock_merge 2002 13 13 rootCheck rootBlock2002 rootBlock2015) (@treeBlock_merge 2028 13 13 rootCheck rootBlock2028 rootBlock2041))) (@treeBlock_merge 2054 52 52 rootCheck (@treeBlock_merge 2054 26 26 rootCheck (@treeBlock_merge 2054 13 13 rootCheck rootBlock2054 rootBlock2067) (@treeBlock_merge 2080 13 13 rootCheck rootBlock2080 rootBlock2093)) (@treeBlock_merge 2106 26 26 rootCheck (@treeBlock_merge 2106 13 13 rootCheck rootBlock2106 rootBlock2119) (@treeBlock_merge 2132 13 13 rootCheck rootBlock2132 rootBlock2145)))) (@treeBlock_merge 2158 91 104 rootCheck (@treeBlock_merge 2158 39 52 rootCheck (@treeBlock_merge 2158 13 26 rootCheck rootBlock2158 (@treeBlock_merge 2171 13 13 rootCheck rootBlock2171 rootBlock2184)) (@treeBlock_merge 2197 26 26 rootCheck (@treeBlock_merge 2197 13 13 rootCheck rootBlock2197 rootBlock2210) (@treeBlock_merge 2223 13 13 rootCheck rootBlock2223 rootBlock2236))) (@treeBlock_merge 2249 52 52 rootCheck (@treeBlock_merge 2249 26 26 rootCheck (@treeBlock_merge 2249 13 13 rootCheck rootBlock2249 rootBlock2262) (@treeBlock_merge 2275 13 13 rootCheck rootBlock2275 rootBlock2288)) (@treeBlock_merge 2301 26 26 rootCheck (@treeBlock_merge 2301 13 13 rootCheck rootBlock2301 rootBlock2314) (@treeBlock_merge 2327 13 13 rootCheck rootBlock2327 rootBlock2340)))))) (@treeBlock_merge 2353 390 411 rootCheck (@treeBlock_merge 2353 195 195 rootCheck (@treeBlock_merge 2353 91 104 rootCheck (@treeBlock_merge 2353 39 52 rootCheck (@treeBlock_merge 2353 13 26 rootCheck rootBlock2353 (@treeBlock_merge 2366 13 13 rootCheck rootBlock2366 rootBlock2379)) (@treeBlock_merge 2392 26 26 rootCheck (@treeBlock_merge 2392 13 13 rootCheck rootBlock2392 rootBlock2405) (@treeBlock_merge 2418 13 13 rootCheck rootBlock2418 rootBlock2431))) (@treeBlock_merge 2444 52 52 rootCheck (@treeBlock_merge 2444 26 26 rootCheck (@treeBlock_merge 2444 13 13 rootCheck rootBlock2444 rootBlock2457) (@treeBlock_merge 2470 13 13 rootCheck rootBlock2470 rootBlock2483)) (@treeBlock_merge 2496 26 26 rootCheck (@treeBlock_merge 2496 13 13 rootCheck rootBlock2496 rootBlock2509) (@treeBlock_merge 2522 13 13 rootCheck rootBlock2522 rootBlock2535)))) (@treeBlock_merge 2548 91 104 rootCheck (@treeBlock_merge 2548 39 52 rootCheck (@treeBlock_merge 2548 13 26 rootCheck rootBlock2548 (@treeBlock_merge 2561 13 13 rootCheck rootBlock2561 rootBlock2574)) (@treeBlock_merge 2587 26 26 rootCheck (@treeBlock_merge 2587 13 13 rootCheck rootBlock2587 rootBlock2600) (@treeBlock_merge 2613 13 13 rootCheck rootBlock2613 rootBlock2626))) (@treeBlock_merge 2639 52 52 rootCheck (@treeBlock_merge 2639 26 26 rootCheck (@treeBlock_merge 2639 13 13 rootCheck rootBlock2639 rootBlock2652) (@treeBlock_merge 2665 13 13 rootCheck rootBlock2665 rootBlock2678)) (@treeBlock_merge 2691 26 26 rootCheck (@treeBlock_merge 2691 13 13 rootCheck rootBlock2691 rootBlock2704) (@treeBlock_merge 2717 13 13 rootCheck rootBlock2717 rootBlock2730))))) (@treeBlock_merge 2743 195 216 rootCheck (@treeBlock_merge 2743 91 104 rootCheck (@treeBlock_merge 2743 39 52 rootCheck (@treeBlock_merge 2743 13 26 rootCheck rootBlock2743 (@treeBlock_merge 2756 13 13 rootCheck rootBlock2756 rootBlock2769)) (@treeBlock_merge 2782 26 26 rootCheck (@treeBlock_merge 2782 13 13 rootCheck rootBlock2782 rootBlock2795) (@treeBlock_merge 2808 13 13 rootCheck rootBlock2808 rootBlock2821))) (@treeBlock_merge 2834 52 52 rootCheck (@treeBlock_merge 2834 26 26 rootCheck (@treeBlock_merge 2834 13 13 rootCheck rootBlock2834 rootBlock2847) (@treeBlock_merge 2860 13 13 rootCheck rootBlock2860 rootBlock2873)) (@treeBlock_merge 2886 26 26 rootCheck (@treeBlock_merge 2886 13 13 rootCheck rootBlock2886 rootBlock2899) (@treeBlock_merge 2912 13 13 rootCheck rootBlock2912 rootBlock2925)))) (@treeBlock_merge 2938 104 112 rootCheck (@treeBlock_merge 2938 52 52 rootCheck (@treeBlock_merge 2938 26 26 rootCheck (@treeBlock_merge 2938 13 13 rootCheck rootBlock2938 rootBlock2951) (@treeBlock_merge 2964 13 13 rootCheck rootBlock2964 rootBlock2977)) (@treeBlock_merge 2990 26 26 rootCheck (@treeBlock_merge 2990 13 13 rootCheck rootBlock2990 rootBlock3003) (@treeBlock_merge 3016 13 13 rootCheck rootBlock3016 rootBlock3029))) (@treeBlock_merge 3042 52 60 rootCheck (@treeBlock_merge 3042 26 26 rootCheck (@treeBlock_merge 3042 13 13 rootCheck rootBlock3042 rootBlock3055) (@treeBlock_merge 3068 13 13 rootCheck rootBlock3068 rootBlock3081)) (@treeBlock_merge 3094 26 34 rootCheck (@treeBlock_merge 3094 13 13 rootCheck rootBlock3094 rootBlock3107) (@treeBlock_merge 3120 13 21 rootCheck rootBlock3120 (@treeBlock_merge 3133 13 8 rootCheck rootBlock3133 rootBlock3146)))))))))
def rootKnown : Known rootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d18422818335611355050Bound) d18229657326799601856Bound) d6872316419617283935Bound) d16782920098433788136Bound) d281470681808895Bound) d18374966859414961920Bound) d18446744069414584320Bound) d14757395258967641292Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBound : Lower rootMask rootStock rootGoal 11 := by
  apply lowerDag _ _ _ _ rootAutos _ _ _ rootKnown _ rootRoots rootBlocks rootCutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold rootStock; decide +kernel
  · decide +kernel
  · simp only [rootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def valueFunction (x : Fin 6 → Bool) := (16918027674968957056 : Nat).testBit (tableIndex x)
def valueCircuit : Circuit := ⟨[⟨.and,[0,5]⟩,⟨.or,[2,6]⟩,⟨.and,[1,7]⟩,⟨.or,[2,4]⟩,⟨.and,[0,9]⟩,⟨.and,[3,10]⟩,⟨.or,[8,11]⟩,⟨.and,[3,5]⟩,⟨.or,[0,13]⟩,⟨.or,[4,14]⟩,⟨.and,[12,15]⟩],16⟩
def valueRow (bit0 bit1 bit2 bit3 bit4 bit5 : Bool) : Fin 6 → Bool := ![bit0,bit1,bit2,bit3,bit4,bit5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem valueTable : ∀ bit0 bit1 bit2 bit3 bit4 bit5, valueCircuit.eval (List.ofFn (valueRow bit0 bit1 bit2 bit3 bit4 bit5)) = valueFunction (valueRow bit0 bit1 bit2 bit3 bit4 bit5) := by
  decide +kernel

theorem valueUpper : HasCircuitSize 6 valueFunction 11 := by
  refine ⟨valueCircuit,?_,by decide,?_⟩
  · simp [FanInTwo,valueCircuit]
  · intro x
    have hx : x = valueRow (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ valueTable (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem valueLower (t : Nat) (h : HasCircuitSize 6 valueFunction t) : 11 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec 64 := 16918027674968957056
  have hb : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rootBound
  exact hcsLower (n:=6) raw goal 11 valueFunction (by decide +kernel) (by decide +kernel) hb t h

end PEqualNP.Outside.V_meta_77243__k11

theorem PEqualNP.Outside.V_meta_77243__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674968957056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674968957056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77243__k11.valueUpper,PEqualNP.Outside.V_meta_77243__k11.valueLower⟩
