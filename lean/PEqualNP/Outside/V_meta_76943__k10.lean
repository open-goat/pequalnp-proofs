import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76943__k10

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

def b0Mask : Nat := 0xa500a50000a500a5
def b0Goal : Nat := 0xa400a00000a00080
def b0Stock : List Nat := [0x8400840000840084, 0xa000a00000a000a0, 0xa500000000a50000, 0xa500a50000000000]
def b0Witnesses : List (Nat × Nat × Nat) := [(0x8400840000840084, 7, 5), (0xa000a00000a000a0, 21, 16), (0xa500000000a50000, 21, 5), (0xa500a50000000000, 45, 5)]
def b0Fact : (Nat × List Nat × Nat × Nat) := (b0Mask, b0Stock, 6, b0Goal)
def b0Cuts : List (Nat × List Nat × Nat × Nat) := []
def b0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[21, 7, 23, 45, 47, 58, 61, 63, 21, 21, 21, 21, 42, 0, 2, 5, 16, 18, 40, 56, 42, 42, 42, 42], rfl⟩
def b0Data : Nat → Nat × Nat := compactNode (packedAt (.leaf ([0x4880680084008f01, 0x740].foldr (fun a b : Nat => a + 2^64 * b) 0)) 15) (packedAt (.leaf 0x0) 1) 3 0 1
def b0States := dagTrace b0Mask b0Stock 5 b0Data
def b0Offsets : Nat → Nat := (packedAt (.leaf 0x16db48) 3)
def b0Edges : Nat → Nat := (packedAt (.leaf 0x274711202200f) 10)
def b0Links := directLinks b0Offsets b0Edges 7
def b0Sample : Nat × Nat := (([0xe8543a028540a07, 0xc0a170805404071c, 0x42f140b40a2d0905, 0x71c0f4503a090e85, 0x905400150901c000, 0xb4542d0805c04170, 0x43a140bc0a2f1c0, 0x3f140f40a3d080e8, 0x1501c20071c0fc54, 0xb400171c0540415, 0x4003a1c0bc042f00, 0x43f028fc543d080f, 0x7140545007140fc2, 0x80b4042d1c05c541, 0xf4003d090bc002f0, 0x7007080fc043f090, 0x2f090b4501715054, 0xfc043d028e820].foldr (fun a b : Nat => a + 2^64 * b) 0), 64)
def b0Tags := dagTraceTags b0Mask 64 (dagTagBases b0Stock ([0xb5ccde74f3ccdcdd, 0xdfffffbffcffe7f3, 0xe6f0efc73f0f38ee, 0xf8ff0ff83ff03f0c].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x4a69451191168c94, 0x2000020004400143, 0x19aa84a2622aa8a8, 0x700f922b8b0360c].foldr (fun a b : Nat => a + 2^64 * b) 0) 64) 5 b0Data
def b0Check := dagCheckNode b0Mask b0Goal b0Chart (dagKnownCloses b0Goal b0Cuts) 5 b0States noMoves b0Links b0Sample b0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Autos : DagMovesOK b0Mask b0Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Roots : dagCheckRoots b0Mask b0Goal b0Chart (dagKnownCloses b0Goal b0Cuts) b0Witnesses (dagRef 5 b0States noMoves b0Links 0) b0Stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Block0 : treeBlock 0 2 b0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Block2 : treeBlock 2 2 b0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Block4 : treeBlock 4 1 b0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b0Blocks : treeBlock 0 5 b0Check = true := (@treeBlock_merge 0 2 3 b0Check b0Block0 (@treeBlock_merge 2 2 1 b0Check b0Block2 b0Block4))
def b0Known : Known b0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Bound : Lower b0Mask b0Stock b0Goal 6 := by
  apply lowerDag _ _ _ _ b0Autos _ _ _ b0Known _ b0Roots b0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b0Stock; decide +kernel
  · decide +kernel
  · simp only [b0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b1Mask : Nat := 0xff00ff0000ff00ff
def b1Goal : Nat := 0xee00ea0000e800c0
def b1Stock : List Nat := [0xaa00aa0000aa00aa, 0xcc00cc0000cc00cc, 0xf000f00000f000f0, 0xff00000000ff0000, 0xff00ff0000000000]
def b1Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa0000aa00aa, 19, 18), (0xcc00cc0000cc00cc, 6, 4), (0xf000f00000f000f0, 6, 2), (0xff00000000ff0000, 19, 3), (0xff00ff0000000000, 41, 1)]
def b1Fact : (Nat × List Nat × Nat × Nat) := (b1Mask, b1Stock, 8, b1Goal)
def b1Cuts : List (Nat × List Nat × Nat × Nat) := [b0Fact]
def b1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 19, 21, 41, 7, 22, 23, 43, 45, 46, 47, 57, 42, 60, 0, 1, 2, 3, 4, 5, 16, 17, 18, 20], rfl⟩
def b1Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf ([0x4402200108012b01, 0xf070906b0047403, 0x270bcc0290011308, 0x9003600154012a01].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x95018b4287419001, 0x4547b00274014444, 0x674bd00235016348, 0x974f9401934d8401].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x2123b00374024401, 0xb8027c0112013324, 0xc507c40689058804, 0x9c01920a9c016508].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x2a014b122b116105, 0x9105600360018401, 0x28017b1ae4014f18, 0x201fd8017f1d7c02].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9f537552b0017450, 0xb057b401a3556401, 0xb158].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xde0fdc019e0da001, 0x9e039d029c013734, 0x5a01573ad801de04, 0x5b3fdc019d039c01].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def b1States := dagTrace b1Mask b1Stock 7 b1Data
def b1Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0xa3468d1a3467c080, 0x54a53a54a951].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x66cd9b162c18305f, 0xdfbb76dd7ab3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xc78f15dbb76eddb7, 0x952a4c8911e3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0xb262c582e58b15aa, 0x6ed9b3668d19].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x78f1dfbf6eddb96f, 0x1f3e].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xd5ab527cf9d3264b, 0xbd6eddaad5aa].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 7)
def b1Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x30e1e1824084001f, 0x2b164e8c84f90081, 0x7458888d0dd21991, 0x74ae613c925c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe578aab118cf2e92, 0x104c209ee133e33d, 0xf906140be716ce27, 0x5862c18196e2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc132016c023a0344, 0x901aa841846150ac, 0x32a1a9839507300f, 0x29085980bc89].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x440880c81c68c395, 0x8562ab24d6358457, 0xe556462f2725683d, 0x66633a526423].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x5a0e92d9e431bf5b, 0x8b830e75fcd3dd27, 0x5a3a73f3e5e6c9c2, 0x44162c6bd85].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x171bcde79b4eb59c, 0x795cc4ed69cec2d3, 0xf9078b0f271ece97, 0x8120c181f6e2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x833c85130aaa1560, 0x4404407b60e3e1b2, 0x494a248ac10ba20, 0x5312a2216329].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x442881081c62c389, 0x20ad6951928d8457, 0xa36119d112205].foldr (fun a b : Nat => a + 2^64 * b) 0))))) 15)
def b1Links := directLinks b1Offsets b1Edges 8
def b1Sample : Nat × Nat := (([0x81c0607020180406, 0x424130884c061302, 0x4160a05422150285, 0xd150ac50290a0582, 0xc0e4582e150b8582, 0xf8783d1c0e8543a1, 0xa060181800061e0, 0x70081c280609018, 0x104c02130201c04, 0x540815008542013, 0xc201602058041608, 0x4170885c0a170185, 0x9150a402290a05c2, 0x40ac062b1c0a4582, 0xb8782d140b40a2d1, 0x582f150bc782e140, 0x3a1e0e45039088e4, 0x150ec783a140e824, 0xf8703d160f4703b, 0x8783f1c0f8583e15, 0x8061501820060081, 0x70901c22070001c5, 0xa04c0a130004c280, 0x5424150185400150, 0xa160185800161e0, 0x170085c781608858, 0xa420170205c04].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def b1Tags := dagTraceTags b1Mask 96 (dagTagBases b1Stock ([0x8f9fff8ff81273fc, 0xffedac7ff83ff847, 0x7fc3fff9f1e30ff1, 0x1fc0ffe3ff1cf8f, 0xc03e0ff07ffc7ffe, 0x7fff807ffe000fff, 0xfffff000003ff000, 0x8000007f].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x2051382498001bc, 0x9284a4550b891080, 0x1098220890812490, 0x4954492425314a8a, 0x63a0f6025234452, 0x463271655a508e49, 0xedfae000003ff000, 0x420067f].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 b1Data
def b1Check := dagCheckNode b1Mask b1Goal b1Chart (dagKnownCloses b1Goal b1Cuts) 89 b1States noMoves b1Links b1Sample b1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Autos : DagMovesOK b1Mask b1Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Roots : dagCheckRoots b1Mask b1Goal b1Chart (dagKnownCloses b1Goal b1Cuts) b1Witnesses (dagRef 89 b1States noMoves b1Links 0) b1Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block0 : treeBlock 0 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block2 : treeBlock 2 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block4 : treeBlock 4 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block6 : treeBlock 6 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block8 : treeBlock 8 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block10 : treeBlock 10 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block12 : treeBlock 12 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block14 : treeBlock 14 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block16 : treeBlock 16 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block18 : treeBlock 18 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block20 : treeBlock 20 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block22 : treeBlock 22 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block24 : treeBlock 24 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block26 : treeBlock 26 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block28 : treeBlock 28 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block30 : treeBlock 30 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block32 : treeBlock 32 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block34 : treeBlock 34 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block36 : treeBlock 36 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block38 : treeBlock 38 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block40 : treeBlock 40 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block42 : treeBlock 42 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block44 : treeBlock 44 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block46 : treeBlock 46 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block48 : treeBlock 48 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block50 : treeBlock 50 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block52 : treeBlock 52 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block54 : treeBlock 54 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block56 : treeBlock 56 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block58 : treeBlock 58 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block60 : treeBlock 60 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block62 : treeBlock 62 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block64 : treeBlock 64 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block66 : treeBlock 66 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block68 : treeBlock 68 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block70 : treeBlock 70 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block72 : treeBlock 72 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block74 : treeBlock 74 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block76 : treeBlock 76 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block78 : treeBlock 78 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block80 : treeBlock 80 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block82 : treeBlock 82 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block84 : treeBlock 84 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block86 : treeBlock 86 2 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Block88 : treeBlock 88 1 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b1Blocks : treeBlock 0 89 b1Check = true := (@treeBlock_merge 0 44 45 b1Check (@treeBlock_merge 0 22 22 b1Check (@treeBlock_merge 0 10 12 b1Check (@treeBlock_merge 0 4 6 b1Check (@treeBlock_merge 0 2 2 b1Check b1Block0 b1Block2) (@treeBlock_merge 4 2 4 b1Check b1Block4 (@treeBlock_merge 6 2 2 b1Check b1Block6 b1Block8))) (@treeBlock_merge 10 6 6 b1Check (@treeBlock_merge 10 2 4 b1Check b1Block10 (@treeBlock_merge 12 2 2 b1Check b1Block12 b1Block14)) (@treeBlock_merge 16 2 4 b1Check b1Block16 (@treeBlock_merge 18 2 2 b1Check b1Block18 b1Block20)))) (@treeBlock_merge 22 10 12 b1Check (@treeBlock_merge 22 4 6 b1Check (@treeBlock_merge 22 2 2 b1Check b1Block22 b1Block24) (@treeBlock_merge 26 2 4 b1Check b1Block26 (@treeBlock_merge 28 2 2 b1Check b1Block28 b1Block30))) (@treeBlock_merge 32 6 6 b1Check (@treeBlock_merge 32 2 4 b1Check b1Block32 (@treeBlock_merge 34 2 2 b1Check b1Block34 b1Block36)) (@treeBlock_merge 38 2 4 b1Check b1Block38 (@treeBlock_merge 40 2 2 b1Check b1Block40 b1Block42))))) (@treeBlock_merge 44 22 23 b1Check (@treeBlock_merge 44 10 12 b1Check (@treeBlock_merge 44 4 6 b1Check (@treeBlock_merge 44 2 2 b1Check b1Block44 b1Block46) (@treeBlock_merge 48 2 4 b1Check b1Block48 (@treeBlock_merge 50 2 2 b1Check b1Block50 b1Block52))) (@treeBlock_merge 54 6 6 b1Check (@treeBlock_merge 54 2 4 b1Check b1Block54 (@treeBlock_merge 56 2 2 b1Check b1Block56 b1Block58)) (@treeBlock_merge 60 2 4 b1Check b1Block60 (@treeBlock_merge 62 2 2 b1Check b1Block62 b1Block64)))) (@treeBlock_merge 66 10 13 b1Check (@treeBlock_merge 66 4 6 b1Check (@treeBlock_merge 66 2 2 b1Check b1Block66 b1Block68) (@treeBlock_merge 70 2 4 b1Check b1Block70 (@treeBlock_merge 72 2 2 b1Check b1Block72 b1Block74))) (@treeBlock_merge 76 6 7 b1Check (@treeBlock_merge 76 2 4 b1Check b1Block76 (@treeBlock_merge 78 2 2 b1Check b1Block78 b1Block80)) (@treeBlock_merge 82 2 5 b1Check b1Block82 (@treeBlock_merge 84 2 3 b1Check b1Block84 (@treeBlock_merge 86 2 1 b1Check b1Block86 b1Block88)))))))
def b1Known : Known b1Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b0Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Bound : Lower b1Mask b1Stock b1Goal 8 := by
  apply lowerDag _ _ _ _ b1Autos _ _ _ b1Known _ b1Roots b1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b1Stock; decide +kernel
  · decide +kernel
  · simp only [b1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl <;> decide +kernel

def rootMask : Nat := 0xffffffffffffffff
def rootGoal : Nat := 0xeee8eae0ece8c0c0
def rootStock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rootWitnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 19, 18), (0xcccccccccccccccc, 6, 4), (0xf0f0f0f0f0f0f0f0, 6, 2), (0xff00ff00ff00ff00, 26, 18), (0xffff0000ffff0000, 19, 3), (0xffffffff00000000, 37, 5)]
def rootFact : (Nat × List Nat × Nat × Nat) := (rootMask, rootStock, 10, rootGoal)
def rootCuts : List (Nat × List Nat × Nat × Nat) := [b1Fact]
def rootChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 19, 21, 26, 37, 41, 7, 14, 15, 22, 23, 27, 11, 13, 25, 35, 42, 49, 50, 60, 0, 1, 2, 3], rfl⟩
set_option maxHeartbeats 2000000 in
def rootData : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0x824041002b701, 0x83400041e0908028, 0x1ae008f802270709, 0x13c3496182b0b800, 0x3d87].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa00a500630029310, 0xa5c590802dc042, 0xdb4c69a002cf1860, 0x2c00d72044d013a0, 0x7c02].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x392c6011a0063402, 0xa4ca2580484013, 0xb3cb12e56cc011a, 0xba411b8029602140, 0x6998].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x62812005f09c4801, 0x820044ffe4801a, 0x333008c0022a033c, 0x880096a027c073d0, 0x2201].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x700ac7fdf2202601, 0x289812100212020, 0x493820f8024a0615, 0xc0831fc167e0a3d0, 0x9d06].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x2011e00544129e08, 0xb7408e802d80c7, 0x9b6449f00ab0045a, 0xb7859680324016d0, 0x910b].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x31448004b44c8801, 0x16308adc8028a294, 0xc20be7004d80163, 0xac01142067402220, 0x7c02].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa0134405a010d001, 0x873e0156008d9033, 0x9498464a20d20f68, 0xbe0565a284c01580, 0x2600].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xf959d4a9f006b002, 0x17b7cb9b65aa32c4, 0x9b9cc96262f80158, 0x89805f06b0801759, 0x7c9b].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc0fcb006643b2d1c, 0xffad0069842b4017, 0x8a80e100208013d, 0x9f81c9c0ccc02600, 0x7200].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa053400928031507, 0x748835b218fc013, 0x94e009f802e90f58, 0x9f0069828f813968, 0x227f].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xc01250052680673f, 0xb3d15800297438, 0x113804e890d34768, 0x27d34ea98f803580, 0x51a7].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x2020d40e40022901, 0xa501df80478012, 0xa542df006b0023a, 0xc603e2c1c960d8c0, 0x5a80].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x200c844942227410, 0x8bcb459602b25149, 0xdcf46a7232f81898, 0xc24084002bbffa60, 0x2201].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x8c3e00d60047401, 0xe2c06e4c3522199, 0x92ffcf0034c1d7c, 0x9381120022a02040, 0x9000].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7049f004940ecc01, 0x2e8309c02b60a2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa80c302e14148a09, 0x2b6004ca0644025, 0xa3e021600eda063a, 0x3485da22d0e15868, 0x3a0c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x22e00cf8044c01, 0x8191008540260118, 0xc3e019600a740432, 0x4800db0049c01308, 0x310e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x506b983174170001, 0x8be042641f2e0e7, 0x934053fff4d12a6, 0x1d014ca085903960, 0x9103].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa019e0081802200f, 0x1040050c28fc045, 0x19d0088802881762, 0x310051238f804580, 0x8601].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc009942a7004d801, 0x7a50059a1b38026, 0xb604a7004b4013a, 0xbe01160067402328, 0x6c8b].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x68102004f0129001, 0x87be015600874032, 0x9ad848fc227a103c, 0xc0859fc2ad8015d0, 0x4f0b].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0x913e01560087403, 0x1a2008200233231, 0x5360046e510c0462, 0x430050e585b2b2b9, 0x4597].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x599a5005ce62b130, 0xbe0da4004fc017, 0x99ffdf2727a0207, 0xb6810e80685023c8, 0x6f02].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x400b7d11b8044c01, 0x11f805608f14028, 0xbad31ce96b14a7c, 0xbe5405202f84e840, 0x1400].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x20f42474b438591b, 0x1128484e840611f2, 0xfd3095f048100158, 0x480044004fd0115f, 0x2a82].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x483c8005fc0afd04, 0x5c8829280315088, 0xf9f00820034c0c7c, 0x1f4041c0409017c7, 0x782].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xb062542e1414c609, 0x82c03d421c740d4, 0x96ffe9824f81197, 0xa7004ca0644023c8, 0x4882].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0xb049f820f40e4e06, 0x6c000cf8044c015, 0x88d442041efe0e5d, 0x9d050882709121b0, 0x508a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x583c00044e0b1401, 0x12c0049c124b081, 0x7c0004f61a4f0c7c, 0xac449f002b0103f8, 0x7389].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x309c6011a0069402, 0xba5859242ad8013, 0xdc5869a433180167, 0xac079423a741c8d0, 0x7c0f].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x861d02dd208dc01, 0x882c03d9802dd0d5, 0x24288e1244f81172, 0xb70052c02cd25221, 0x7481].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc009fc4cf6244f11, 0x9d05d762cb7156, 0xe1d46df006b00207, 0x37c7db63ca31d4f8, 0x5810].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x7044000d70047c01, 0xad82cfc147a092, 0x83f83d741d080280, 0x2d80d6a040801800, 0x1002].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x281080058004b501, 0xba815600874036, 0x6430058214f8075a, 0x2c03db21c740d610, 0x9908].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xf859ec289e124b08, 0x7aec397002b70c3, 0x22c00ce804490122, 0xa8008f00245147c0, 0x318b].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x60cbe061cc2eb016, 0x1ce005fa024fffa, 0x910190a0ae40110, 0xa7004f0026508720, 0x4e01].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc01250059a10e402, 0x72c035b218740b8, 0x13f0067c213a0f7c, 0x440587ff4c138a0, 0x1001].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x618390092002962d, 0x22840ce80444016, 0xc480059a6cf80558, 0xb60099802d239671, 0x9c01].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa021940cb2044d01, 0xcf41df00cde053, 0x13f405bfff4c097e, 0x4b41560091503848, 0x7c03].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x6193100820030a2f, 0x21940c8804b5018, 0xd434e5f00cb0053a, 0x36004cc78653b871, 0x671f].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x821d00c88040d01, 0x82421f00cb0055, 0x6b60045616270a12, 0x93c4200044c01258, 0x6e00].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x48098ffe9852f828, 0x2910106a0720011, 0x4b40062c0ed20667, 0xbe0316016a20a508, 0xa606].foldr (fun a b : Nat => a + 2^64 * b) 0))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0xc892dc44fe210001, 0x9940c880420015, 0x42c01db40c74056c, 0x110044038bb1b7c0, 0x3281].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x601c000898027520, 0xa8c9a58029f249, 0x11d005b252c0025a, 0xac0b9be5adb2c7c0, 0x7c00].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x8011e404e8670801, 0x12d004ea6ef8035, 0x11e80542769f3a74, 0xad005467ef803580, 0x6da0].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x803b6418e80a6504, 0x91f844fa20f8085, 0xb4000cf80428015b, 0x2e0085002fe175d0, 0x810d].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x3ffd304210033e0e, 0x22540d12047d017, 0x44f81df8033d0558, 0x2005f802ebffa60, 0x7c01].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x80dcb009f8032618, 0xffd3078f002f81c5, 0x245009980211012b, 0x4005840c5a05100, 0x2c01].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x21c438de146d0935, 0x1e2c0ed427474392, 0x83e6820034c3d7c, 0xae008f8024a02040, 0x8001].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4813f405a7ff4c17, 0xba415600874038, 0x53e0265a1138027e, 0x83c08120274ffa60, 0x981].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x400848081c0221ff, 0x393818f8024a048, 0x5ae8296c127e083d, 0x9883a041ab8017f0, 0x1a00].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x2863f0060414fe09, 0x84e0058c1ce4016, 0xb140c4004120184, 0xd0059a0c4405720, 0x4b01].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x78228008f0020901, 0x1b3009200213050, 0x627004561427098a, 0x3e00d60040801248, 0x2588].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xc00ac145bea0db4f, 0xbad55cea8b1537, 0xdbe5642402f8577e, 0xa80e0002260104a, 0x2502].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8029d01108029502, 0x8c4685e322cf8065, 0xac06dbc34c0016e, 0x93006983cf81d260, 0x4bff].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa03a50062a0a6504, 0x5be02a5a12b0083, 0x183c08120220ffa6, 0x9f0044e0b1401098, 0x1583].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xf04b6005740eb606, 0x86ae00c980428017, 0x8c2441141ee40144, 0x9d05068029112220, 0x508a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x80e49005b234a119, 0x103f0067c3cf81d5, 0x12d40517fe2801a6, 0xa541598026503220, 0x6000].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0xe009987d40049401, 0xa408e4006d8024, 0x2ac010e806660222, 0x48009b00291297c0, 0x4916].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7053a825d2106401, 0x80a8ffe9818f80b9, 0x2ac0119a06c1025a, 0xd3021f8033e067c0, 0x6dff].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4010400584408a1f, 0x12180588490c034, 0x32c014e808650322, 0xb18b61802c52b7c0, 0x6000].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc00ac06a7002da18, 0xfc0008f802f81c9, 0x1ce88a7242f8019c, 0xad7fdf8034c249f1, 0x400].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc01ac009b202a018, 0xb6879443aa11c7, 0x1b3005bc43240250, 0xac09a4c4adc01911, 0x600].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0x480910c58e60c32f, 0x9b3e011600674022, 0xd18ce54004780122, 0x2c00db2047401329, 0x7c02].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x600c9822440ed801, 0x6b98320002b00aa, 0x8cb4418004b40175, 0xad0069826f812990, 0x49ff].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x8008a8081002b7ff, 0x1250049c0b14024, 0x5ce009b002ba0890, 0xc5438881b0e0c868, 0x8c87].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0xa541e40024405, 0x62782e000274099, 0x83683dc804840151, 0x4e00db004c0016f0, 0x900a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x58409c1c260cb801, 0x862e004961520011, 0xbe7fd761cb70d27, 0x8981024067c01070, 0x1502].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x504b9821600e7406, 0xffd3031f017320a7, 0x2450092002110143, 0x25004b40cfc01100, 0x6c01].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x9d9d3061f02eb016, 0xbf40ca8024e010, 0x8801e4006d8024e, 0x4501198069002300, 0x2206].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc0bc2009f802eb14, 0x9d7fdf23226017, 0x898121002120207, 0x93820940e2a06800, 0x5b04].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x8400467ff4c20, 0x2994108806c1021, 0x84425f00eb0063a, 0xae008f802120b8a0, 0x8001].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x600b74ad42547429, 0x183e0bdca5cb02d6, 0x1cb005fa027fffa6, 0xb041a7004d801100, 0x2203].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x59239c8d6244f801, 0x9409805f04d08017, 0x848081c0245ff7c, 0x8981a1006c002420, 0x1503].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xa0436004ca0c4405, 0x8e3e02d6014da093, 0x8d87c643d021d80, 0x4501198069002300, 0x2b12].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x400be04e5804fc01, 0x13f0067c2d3a151, 0x10a4059fff4c1984, 0x2d008f00244031a8, 0x4a83].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x801b6408e8026518, 0xa4c78ce3af8045, 0x1ad0052e4318024a, 0x9d099a64ad001679, 0x2700].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x2009d039221ad804, 0xac049c80322107, 0x12c005c82b00025c, 0xb986a7002e5187c0, 0x750d].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd03464158c085a03, 0x52c025421074078, 0x13f4058fff4c0b7c, 0xb441640026503220, 0x9c00].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x819d0088803143d, 0x224550df00ab0045, 0x44b00a28031a458b, 0x24005429448013a2, 0x5826].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7810240561ff4c07, 0x8309c16280213030, 0x513c2570024b0715, 0x2ec356e187f0b3d8, 0x7c07].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x400ac1054280743f, 0xd31145002f8431, 0x91008920237ff14, 0x9d019b00295046c0, 0x5c00].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x19f00898027b12, 0xaec616e2e7f168, 0x1a8408e802441a96, 0x98c808a3ef804580, 0x1400].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa00a2004960265ff, 0xa10049e0a9c022, 0x5b9015c80320036c, 0x1e004b61b2c012b8, 0x7201].foldr (fun a b : Nat => a + 2^64 * b) 0)))))))) 17) (packedAt (.branch (.branch (.leaf ([0xa514a2564ac82905, 0x706e0c39872c8590, 0x624c4608c0ef1de3, 0x2ac5482904b09612, 0x32a62ec5d7c2f856, 0x66ecdd95].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x78cf19d33a66fcdf, 0x3947289d13a0540a, 0xa754ea95d2ba].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xbcb796dadb5acb59, 0xc4f89dc3b871ee3d, 0xfc3f8550a9f83f07, 0x32463cc798bf17e1, 0xcc996d2da4e49c92, 0x9ad35a64].foldr (fun a b : Nat => a + 2^64 * b) 0))) 22) 11 40 6
def rootStates := dagTrace rootMask rootStock 9 rootData
set_option maxHeartbeats 2000000 in
def rootOffsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0xa05a05802d001000, 0x5e05b05b05b05a05, 0x5e05e05e05e05e0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6626625624622622, 0x2d62c62b62962862, 0x63763763762d62d6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x92f72f72f72f72f7, 0xfb2fb2fa2f92f92f, 0x3033023002ff2fb2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0xc178178174174170, 0x9519319319217c17, 0x19e19e1951951951].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x84082582582581f, 0x4384284284284284, 0x8438438438438438].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4474474472472472, 0x7f47f47f47e47e47, 0x48148148047f47f4].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x20d20d20d10d10d0, 0xd50d50d30d30d30d, 0xdf0df0df0df0d50].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x771771770d70d70c, 0x1871871771771771, 0x71c71b71b7197197].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x93b93b93b93b93b9, 0xbf3bf3b93b93b93b, 0x3c63c03c03bf3bf3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x5224224223222222, 0x4023f22722722522, 0x2422422422422402].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe53d53d53d53a53a, 0x4053e53e53e53e53, 0x5425415415405405].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x6086086084084084, 0x8808808808708708, 0x8e08e08e08e08e0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc69a699699698680, 0xa46a46a469c69c69, 0x6a56a56a56a56a46].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa35a358357357357, 0x5a35a35a35a35a35, 0x36e36e35d35c35b3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x21d21d21d21d21ca, 0xd51d41d31d21d21d, 0x1ea1ea1e91e91d51].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe8de8de8dd8dd8dc, 0x8df8df8df8d].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x44e44db4db4db4db, 0xe54e54e54e54e44e, 0x4e54e54e54e54e54].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0xe12e12e12e12e12a, 0x3713713713713712, 0x13a13a13a1371371].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6796796796796795, 0x9679679679679679, 0x7af7ae7ae7ae7ab7].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa41a41a41a416416, 0x2441c41c41c41a41, 0x4274244244244244].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xe28e28c28c28c28a, 0x9129128f28f28e28, 0x29a29a29a29a2912].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x95b95b95b05b05af, 0xbb5ba5b95b95b95b, 0x5bc5bc5bc5bb5bb5].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0xe06e06e06e06e06e, 0x7207207207207206, 0x740730730730730].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x265065064f64f64f, 0x5a65a65a65265265, 0x67967867767465a6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x32031d31d31d31b, 0x2932932932932132, 0x33333332b32b32a3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x51a41a31a31a31a3, 0xa81a81a71a71a61a, 0x1c11c01c01aa1a91].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5884884883881881, 0x8c88a88988888888, 0x8bd8b58b588c88c8].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x34a34a34a34a34a3, 0xa34a34a34a34a34a, 0x4b64b54b54b54a34].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x6103103103103103, 0x610610610610610, 0x1061061061061061].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x2762762761761760, 0x6976976976976276, 0x77077076a76a76a7].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x93e83e83e83e83e8, 0xea3ea3e93e93e93e, 0x3ea3ea3ea3ea3ea3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x9258258257257256, 0x5a25a25a25a25a25, 0x26326125c25b25a2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb57b57a57a57a57a, 0x8158158157b57b57, 0x5815815815815815].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xd0bd0bd0bd0bd0ba, 0xbf0bf0bf0bd0bd0b, 0xc90c90c90bf0bf0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x46e46e46d76d66be, 0xe56e56e56e46e46e, 0x6e96e96e86e86e86].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xe39e39e39e39e39e, 0xa53a539f39f39f39, 0x3a73a73a53a53a53].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x41f41f41f31f31f3, 0xc20c20b20b20a1f, 0x21121020d20d20c2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc50c50c508508508, 0xc50c50c50c50c50, 0x52050e50e50e50e5].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x514d14d14d14b14b, 0x5515515515515515, 0x15b15b1581581581].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd7dd7dc7dc7dc7c5, 0xde7de7de7dd7dd7d, 0x7f07f07f07f07ef7].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x1439439439437437, 0x4144144144144144, 0x4454444444444414].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xf2df2df2df2df2d5, 0xe02e02e02df2df2d, 0x2e32e32e32e12e12].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x45e35d25d05ce5ce, 0xe55e55e55e45e45e, 0x5e75e65e65e65e65].foldr (fun a b : Nat => a + 2^64 * b) 0))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0x705f05f05f05f05e, 0x6806806806706706, 0x6e0680680680680].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa63a63a63a637637, 0x3d63d63d63b63b63, 0x6476476476476476].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xe30e30e306306305, 0x1031031031030e30, 0x31b31a31a31a31a3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0xe19e19e19e19e19e, 0xa11a119e19e19e19, 0x1a31a31a11a11a11].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6844844844843843, 0x5985885885785785, 0x8818738598598598].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4483483483481481, 0x9f49a48648548548, 0x4a34a14a04a04a04].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x30e10e10e00df0df, 0xed0eb0e90e70e50e, 0x1031031001000ed0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x473373271e71d71d, 0x3673673673473473, 0x7607607377377377].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x23e23e13e13c63c6, 0xe33e33e33e33e33e, 0x3e43e43e43e33e33].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x5244244243243243, 0x5225224624624524, 0x2562532532532522].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf56f56f56f56d542, 0x7257257257257256, 0x57a57a57a5735735].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x409408e08e08e08e, 0x9b09509509409409, 0xba0ba0b909b09b0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x26b26b26b16af6af, 0xb86b66b36b36b26b, 0x6be6bc6ba6ba6b86].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xf36f36f36e36e36e, 0x9c37137036f36f36, 0x39e39d39d39c39c3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x1ed1ed1ec1ec1ec, 0xf11f11f01f01f01f, 0x1f31f31f11f11f11].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd4ec4ec4ea4e64e5, 0xf04f04ef4ef4ee4e, 0x5065065055055044].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x14013d13d13d13a, 0x4814814814014014, 0x14b14b1481481481].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7b07b07b07b07af, 0xc37c37c27b07b07b, 0x7c57c57c47c47c47].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xa42a42a427427427, 0x3343343343342a42, 0x4364364334334334].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xd29d29b29b29a29a, 0xa82a829f29f29f29, 0x2ab2ab2a92a92a92].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x65c65c65c65bc5bc, 0xca5ca5ca5c85c75c, 0x5cc5cc5cc5cb5cb5].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0xa07a074074074074, 0x7c07c07a07a07a07, 0x8408408407c07c0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb67b67a67a67a679, 0x7f67f67d67c67c67, 0x68067f67f67f67f6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x135134f34f335335, 0x5635335335335135, 0x3563563563563563].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.branch (.leaf ([0x41c41c31c31c21c1, 0xc71c71c51c51c51c, 0x1ca1ca1ca1c71c71].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf8be8be8be8be8bd, 0xc08c08c08c08bf8b, 0x8dc8db8db8d98c08].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x74b74b74b74b74b6, 0xd34d04b74b74b74b, 0x4d94d44d44d34d34].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x2106106106106106, 0x2612612612312312, 0x12a12a12a12a1261].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8772772772770770, 0x9279179177877877, 0x7947937937937927].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4104073ea3ea3ea, 0x1041041041041041, 0x4164164134134104].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc26b269267266264, 0x8727027026f26d26, 0x28a28a28a2882882].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8587587587587581, 0xac58e58e58e58858, 0x5af5af5af5af5ac5].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xa0ca0ca0c90c90c9, 0xcc0cb0ca0ca0ca0c, 0xd00d00d00d00cc0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf6ef6ee6ee6ed6ea, 0xf36f26f26f26f06e, 0x70c70c70a70a7096].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xf3af3af3af3a73a7, 0xb13b13b13af3af3a, 0x3b33b33b33b23b23].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4214213212211211, 0x1721721721521521, 0x2222222212212212].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x1521521521521521, 0x2152152152152152, 0x5395395385385375].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.branch (.leaf ([0x316316316315b15b, 0x6816616616316316, 0x17016c16c1681681].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc81c81c7f17f07f0, 0x1f81e81e81e81e81, 0x81f81f81f81f81f8].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x145144d44a446445, 0x6e45945945545545, 0x47147147047046f4].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x72e72e72e72e42e4, 0xf32eb2ea2e72e72e, 0x2f32f32f32f32f32].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x56156136115e75e7, 0x1d61b61b61961561, 0x62262062061f61d6].foldr (fun a b : Nat => a + 2^64 * b) 0)))))))) 12)
set_option maxHeartbeats 2000000 in
def rootEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0xf0b609002080003f, 0x214b020166131340, 0x2332562b20a27520, 0x704571e445f03756, 0x62e572c84f2944b7].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x575e74628675e863, 0x879f87f9f67b7c07, 0xa97650933068b2c4, 0x78a383ca17dc9f66, 0x9fab798cb1958b08].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xc5c10a3fcfd5e8f8, 0x4c5d70e5d50d5c70, 0xa315662053e085ed, 0x6e7456c6556a4418, 0x572f8568c1570b05].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa2fce62f8e52f2e4, 0x222cafd306f82fee, 0xb4c303323012d2e9, 0xd6e42d0e42cd3830, 0x2e0d82de9c2da782].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5840b183cb082ca3, 0xc34a0bb482b7432b, 0x4d3810cf6f8c76ea, 0x3adf838db832d981, 0x84cf8846eb842e78].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc13f0013cb813a7c, 0x814d0014a7c1484, 0x4201560e1540d0f4, 0x88601684e17e4417, 0x1a46619e62196611].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc6d33e6d13a41efd, 0xc06bacc421086d94, 0xaa06c4946c0e46be, 0xd4fc6c7186c0d06b, 0x1500d060086d7146].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4340c033f0841adc, 0x8421083430841a9, 0x274118443c4200da, 0x44ce426b0424793f, 0x42ee842cb4428f83].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8910d290ed1902d0, 0x2691325484fd91cf, 0xf209214c91b2d915, 0xd08fcb48fa7846, 0x7b8444f82008e089].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x807ad902cb907cb0, 0xc0087180849407ef, 0x44e0404408ed008a, 0x30c5096b00687409, 0x6a7404244098f80].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x331080dafca3ef8, 0xd0a4a947150ca452, 0xf08a44fc931188e2, 0x5809a547ca5210a3, 0xa6213a5e0fa5a0ea].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x46252c622fc61ab4, 0x86132c62a78610e, 0x620630111420d056, 0x385a58a5654a4463, 0x644952b879648746].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x93af38372fd3a8f8, 0x4c3b73e3b53a3b33, 0xb38378d83752c3b9, 0x86d838338380d837, 0x390b438c94389383].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x922e254ec2008208, 0x44884355a2318802, 0xc947ce927ac74886, 0xa1898968949588, 0x8aedd6a2c18b4b08].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x12425a2405924644, 0x7c2167a24a742486, 0xca122c7e22a7d218, 0x36ba22eb624eb024, 0x23f02238fe252f82].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x54d47406a44752f8, 0xf8428cd750b073a8, 0xc4476c2676908760, 0x52b073c854d67406, 0x774127720e760f87].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x44ea674e0654de63, 0x7f4c47b504754fc7, 0xc933768b356874c6, 0x8a35069f4f2974e, 0x4c8b7512b150eb05].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x12e4892c08575474, 0xa17da9d6609564c9, 0x4e6982ba97eb685a, 0x510998cf8986ea98, 0x98f4c98b329892e4].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0x70227f01e7b09a75, 0x970829305e8b05a8, 0x4b009ea309c9f088, 0x26b9024b70a8b10a, 0x62c7060c3038bb0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8a127ca0b0845efc, 0x44514200aa08a230, 0x7995e7484265764, 0x2a8968285a287d32, 0x99e9da2c9589a91a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x459e8857e105d2f8, 0x345be345dcd85bac, 0xb185aed05929456a, 0xcd0c5b0c456c105c, 0x5b2d056e345e6285].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc31ee4318cc316c0, 0x832d38328e4324f, 0x8443322033012312, 0x4cb0346a13447433, 0x348dd33acd334c53].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x57f07d8347443449, 0xf882ae6826b07f88, 0x64407c2022008836, 0x38c181cb07a4744e, 0x8449483ef8836e54].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x61ae44178200f808, 0xb51b4b01b2741b06, 0xad81989c1b6f8170, 0xc4e41c2901bd201b, 0x1c84417a200fa081].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf7200971c7c71530, 0x2106420728137260, 0xc337322b73027128, 0x58454ce441f63715, 0x7404f73e4b736495].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x8354c2470ba320b6, 0x154790e4770d490f, 0x9254852147f1947d, 0x933948f3148d2d48, 0x466904974c4953d4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe9484b55c454fc44, 0x5b24e579504f94a4, 0xc74626675e46328c, 0x567f9527b7bc7574, 0x6a69338e8b368879].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x40e2650e0440de20, 0xb60dab50eab00e67, 0x4d80ecf80e8da0dc, 0xf6600dcb4009080e, 0xfd140facc0f8900].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x60b420a7a12a760e, 0x4a51e44a7e2aa7c2, 0x2a176e74a864ea82, 0x88b6990b196ab085, 0x49709a02f8a8cbaa].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x6a0a16808a63a86, 0xd269ad1358b56a6b, 0x4fd6a8f86a2d969c, 0x970d6850c6830a41, 0x6af4c6ab3e6990e6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xf4129740c932ca8b, 0xb043aa3432a14309, 0xcbb3eab7450b144a, 0x72c7352c332ec23e, 0x43edb41ed3414cf3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x98d87480c657b244, 0x928ae916bc893647, 0x6b98c0b58dcb08b2, 0xd6c28d2c18c2c027, 0x86edd8dad961cc58].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x2632016a1025d20, 0xe42708426b002672, 0xd3827ad8278c0272, 0x624425c201040827, 0x26695280740da492].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x17a4b074e747864a, 0x787a6f87a2d942ec, 0x1247aea078648722, 0xbe0c7b8dc7b4cc7b, 0x7a4e878ac07387c7].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x14d6740444451c26, 0xe510f8502b04e8a, 0xa310462052412522, 0x2c4e5284a1743515, 0x558745466653c625].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4457089bd4c9b93e, 0x200a0089bafc8609, 0x4d2a64975a4450a, 0xd2619c259642559c, 0x2e87d9c6749c4657].foldr (fun a b : Nat => a + 2^64 * b) 0))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0x3498bb460b73bcb5, 0xd38f2cf6f2c76dac, 0x6e79d2df9bedb922, 0x74f9a56f8a38eba2, 0xe1300a0f00409a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x9760b0510740a644, 0x12a060e95af883ee, 0xe2aa0c260a820a08, 0x144ea104a51244a0, 0xa187ea167a76274a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x8402b5596b059474, 0xc59cc457a10598f, 0x90c5a6885a41059f, 0xae445422004e085a, 0x5ac865b2745b0655].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc2fb382fb382f6f8, 0x3830cb4308b43052, 0x62610c20310082f7, 0x2e4a356443142a14, 0x2a07a3607431a4e2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8808dc7fee47fc78, 0x8480654804948031, 0x89080694804d080a, 0x12d080a9080ec080, 0x4e24407820220088].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc16a542074c1f11a, 0x6017320170d816e9, 0xd1417acc17890176, 0x84b81827c1804c17, 0x176200f608187001].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4556200620846914, 0xb0706746f8656f64, 0x6c26e4c147eb570e, 0x10e970ad96fcd16e, 0x1f1016f4fd718f87].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x43c8200da0834ac0, 0xb044c7e3f67411c4, 0xf0844ef834cce426, 0xca200da084570834, 0x3f87411e4445a293].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x92874814657ba44, 0xcd6fcc5488b592ab, 0x4f892ce9914ce912, 0x270928b01924fd93, 0x9332d877256210d9].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0xa0fe560c64e0be4a, 0x7e0c87a128741025, 0xaa11088a106860ca, 0xd2ba0ccb612cb012, 0x12ef810ec610cc20].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x76529330a8b2c687, 0xa384ca17de9f66c9, 0xb798eb1966b087a, 0xb8c736ec3a72bba7, 0x8badb6d8d36aecf3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x863e5863c10220a0, 0x556584454c200580, 0x7465a6564656644, 0x5e911c07d6567966, 0x664e6662b0602956].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4388653824437a20, 0xb53a6b032c7a3927, 0xafc3a3203b0f80da, 0xcc093be0839d2c3b, 0x3d02712021114203].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8442b5890b088e74, 0x200860889718892f, 0x474802657b0444f0, 0xa6b08a0956a4858a, 0x804648a8f889eb58].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x823cb823a2823500, 0x882122821c8821ab, 0x8c4226c42501021e, 0x5a20168121020822, 0x2604424226240252].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa796ba794b67bcb0, 0xfe7c0f87b2de7acd, 0x72242b0979d0279a, 0x76847c34c7bb267b, 0x7809077b08778c07].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xd4d4b04d2744d049, 0xa04da784d6f83f2c, 0xc4403e20220084dc, 0xf4c14e6b04e2744d, 0x4ee944e8f84e4d93].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5984b085c952c279, 0xf89a4ea9a2e936ab, 0x72e99f22452fd9a8, 0x1ee42a49c9ab4c9a, 0x9a064220a09972c3].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0x402c6502a4402820, 0xf8032da034b00307, 0xe6503c4402ed8036, 0x28c5042b00407403, 0x4c8804a10044f80].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x1710c5494b5a20b0, 0xe6a30e59ccd992cd, 0xfda3afca4ef8a34, 0x47093b701a42fea4, 0x8eb19a49156d30da].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x26009e5f8955fc74, 0xd9608d8626b0602a, 0x8f861cde616da614, 0x212661f22406fd62, 0x5f6d84090862d4c6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x33f0835cdc33b08, 0x143430835c94340c, 0x6cc3470835ecd345, 0x4d1434ac03490836, 0x3511434f0831e7c3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x47d8627d66165a59, 0x8526e7d8567985a7, 0xcda868b060289858, 0x6eea86ce685ede85, 0x8632243afd878f88].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc1eaf81e8b01e6a1, 0x141d5201bcd819c9, 0x29c1f8481f52c1f3, 0xa2601e5201cad81b, 0x1e7141cccc1fc901].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x3422c174abb748b7, 0xd36e8cf49ec7480c, 0x4e775cdf75adb6f6, 0x6ef976af8766eb76, 0x72a90724a0722787].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x54a8b04a6744a065, 0x94acf8478b6476b, 0xb194a3151f10d49d, 0xb7314ab2d3032528, 0xecfc4a4944af4c3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x94089450094114, 0xb072274738444fe2, 0x50094ef844cb594c, 0x4c8a500740964495, 0x95af844ecd750b09].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xc117140df0c0dd00, 0x80e300119140e10, 0xb0c11d140e70c11b, 0x36241321011f140e, 0x154350f220136080].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8690da686b5692b0, 0x586891868cd8694f, 0xb0c41cfd35eb567c, 0x8f186a52467e5868, 0x6b0286acfc693186].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc3db003d84c3d4d8, 0x3e47c3e24c3ded, 0xf2c33108334c03e7, 0xc2200da08336c03e, 0x3f4a13f274116443].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x88ccea8c6c5448b5, 0xd06c0c48ceb48d0f, 0xacc8c8cc8d50c6be, 0xe32c8e0fc8cc848c, 0x8e2e88e6288ce848].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xa2a0b62c0b02bea1, 0xfe2c4f82c2e62a2b, 0xa902c74c2b5092a6, 0xa4d829f20220a029, 0x2acb82aa4c2a8282].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7df4c7d316430fd, 0x4c7d4d0722787c92, 0xe0f12a0907608784, 0x5a214e0201fa1315, 0x5e2332642b24c275].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x852a7c527085614c, 0xd05409453e34538b, 0x118548d854518542, 0x64101380d0480855, 0x5802057812574115].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x98a748646575c44, 0xfd9def848eb59dab, 0x90d9d709303019d4, 0xdd2d877199d91566, 0xdafc9e14c9b9319].foldr (fun a b : Nat => a + 2^64 * b) 0)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0x77e0657c4636545b, 0x7b96c75938748546, 0x28b66e873707f30e, 0x929f8be9787e936b, 0xa04b19e2b09aca39].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7490c3458c19fcbb, 0xdb70ed36eecf4a8c, 0xaeb9cae792adf91c, 0x5b08a02f99fef89d, 0xa00269f2b89eb144].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xc57714400fc21260, 0xc57f0057cb857a7, 0x8fc586b458478582, 0x4c0858ec458c1058, 0x2206559244540200].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x42de942dc782dc9c, 0x2eeb82eae42e6e, 0x6442d02010a082f1, 0xe6742e0652b0492d, 0x2eada2ccb52f4b02].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4434fc7e488852f9, 0x847e4487e89c7e65, 0x6487f1207f4e47ec, 0xf2e47ee847eed87e, 0x7f92c7f2d87e8487].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x21b8911ac901f674, 0xb01faa11c0961be9, 0x6ce1d2cd1c6cc1fe, 0x6cfd202f81d8d21d, 0x1ef161ed151e1141].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6554446de206dc11, 0x866e8746e05a5c05, 0x2c26ecb06eaa1642, 0x7cfd6eef86e2c668, 0x6f14c6e71a6e5194].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xd3f44411a203c608, 0xb04347a42e743de4, 0x8f841ccf346c2436, 0x42dc4404c43cb443, 0x4491444708348c04].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x590ab09067481265, 0xf8908d9904d1486b, 0x84c904d09009490c, 0x1e4c90918906dc91, 0x4fa200900890d249].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x8034c5096b007ca1, 0x440b2120aefc0a6f, 0x8b007ea106c74044, 0xbc2a0b8260a6f809, 0x126440f4360f2320].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xba6427130210b020, 0x442063716433a662, 0xe4fa6a4b5604551a, 0xec632905b25457a6, 0x7c27576a7462c675].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x264cb064aa164696, 0xfd650f8640c663ac, 0x34c64f2e6430a40c, 0x32cc29a902ba7865, 0x410b46351440efc6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4378201100839338, 0x7939874396653804, 0xcf8374b539ab0328, 0xa73839ae43a33839, 0x112083ad003aa7c3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x643efd8b8f88b2de, 0x1a8ab1989d1889b1, 0xed8883208bb4c8ad, 0x840888afc8887867, 0x220657ae444ee200].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x20e782554c24509, 0x2010008214cc2126, 0x2742206521e4421c, 0x24d921ab5226b022, 0x2327c23028228f82].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x477e2a77c2606e20, 0x612605924a554d84, 0xe79782785f4655e0, 0x9e9e7927e7907a78, 0x7aaa27a8a17a0a07].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x747ac33f0c14ccbb, 0xdb4fad34f6cf49ac, 0x6eb514e750cdf50a, 0xb91451ef951af851, 0x3c444cab84bc7c4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc97700973089914d, 0x898100822942207, 0x49756445062009c, 0x985963a559944d2a, 0x99c7499a657ce619].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0xf0a0db090d308ccf, 0xf80aceb0aae70a2d, 0x908007000b4f90b0, 0x14b80127c00d0000, 0x60802100017000].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd492fda1ef8a2eb0, 0x38a374ca353ea313, 0xc08a32fc84464475, 0x466576644516200a, 0x8de956aa85960748].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x570345ea285cf18, 0x345ee285d118596d, 0x2085b718598d0572, 0xda325d8315462005, 0x1a44d5f2495f4445].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x4336e4350f834ee5, 0xdc342e933e9633c3, 0xacc342cd34094340, 0x1828339143241034, 0x35ee935a963164c3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe2200884b20848fc, 0x744e84407e2084e0, 0xef881eb08507a7a6, 0xaa444ea200800883, 0x64a552d84d2be497].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x51ceb01cca11ca74, 0xd819a9c1d0f8172b, 0xcd81dacc1d5201ba, 0x7c200fc081df381d, 0x1e4741e2440da251].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x7648632d45b2bc57, 0x7b7547574c746586, 0xe8b360877447f742, 0x569f6b69769e9337, 0x762b175eb0758a37].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x446f2046c9446914, 0x2847538472d8324b, 0x72446e4c46c4c468, 0xce2433108474b848, 0x49e4449a20124083].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8d8a38b49f6c897, 0xc344ac195cb1958b, 0x6d36eccf4a6c748a, 0x5ee7928df916db70, 0x96af9966f8960eb9].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x810ae41052010088, 0x110da0811338110d, 0x6440b2200dc120d8, 0x1cb011aa11187411, 0x61011ef80d0b61].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x1719196f1154ad0d, 0x319d12d935259212, 0x87ca4f3da37399df, 0x80cc0db083cf08a7, 0xa8a4ea847ca].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0xc67514318cc67290, 0xb567c945be54678f, 0xc79418fd67ed835a, 0x502005c0841ab535, 0x68e7468a65688445].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x8454eb452e7444df, 0xd0da0845cf9458f, 0x2440b2200ec0e3c0, 0xc8b03c6a13c4743c, 0x3ce243caf8332c23].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa8df32444fd8e4f8, 0x88f14c8eb3e8e93, 0x4448c42008a08447, 0x66798c87480e657b, 0x8cab08b0915ac893].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc2832c284f8282b0, 0x2029608292782852, 0x6442982a14226106, 0xbc7429c4e2164a2b, 0x2b8912b28a2ae892].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x74087a6e878cc0, 0x317c629216254de2, 0xe747cc447ca3558a, 0xdab07d8a27d6a179, 0x7dcf87d0d27cece7].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x654a925307e52e7a, 0xb655cb055aa154c9, 0x2d254ece534ba532, 0x3b02536fe55ef855, 0x5571a555163fb095].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xa988b08629564e85, 0xf89a6e69c8de99ed, 0xb1570b0d48cfd9ca, 0x20a09d14c9cd3d91, 0x50c200a2089cefc2].foldr (fun a b : Nat => a + 2^64 * b) 0))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf ([0xb010270462103a20, 0x4405237048330182, 0xc4f01a4b06e45064, 0x74630585b0565701, 0x927408067076650].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x536cc195cb0840a1, 0xd96ccd16a8cd3a4c, 0x4e99a8e58dcdd8b8, 0x5d09a1d02a1afe9b, 0xa254ca213ea1f3a4].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x5b6f8404b55b4b0, 0xc05bb0c59c8857c1, 0x85c4c45c2105be, 0xcc655ca445442005, 0x5c8b55d0b05ce745].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x5368b0362a131c7e, 0xdd358cd32ac6326c, 0xfe36cf836ae5364, 0x530932f083230232, 0x3130836f4c3550a3].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x74e747844e8184d, 0xf8436c181ab981cb, 0x72c825008224c81e, 0x30c082eb482b2c82, 0x7a2444e42007a088].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x418e6518c4418a2a, 0xf816eb5192b01907, 0xd2019ad81989c194, 0xa2a01a09416a2819, 0x1ab201a8d81a69c1].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x570d226211970115, 0x4c6d3317172d6692, 0xf386fb200dafc71b, 0xff18704d0702946f, 0x71538712fc708fc6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x844ef8438e9428b0, 0x20462083511445e2, 0xa444642a15026122, 0x807446a4e2384a47, 0x48ab0482a12a67a4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc0dafc9374c8eb31, 0x309313892efc6ff0, 0xe1393c0f93a09931, 0x422712c210922093, 0x1fe37160339462b9].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.branch (.leaf ([0x20ef010d7000d4fe, 0xa12109115080f10, 0xb001314c1250e123, 0xc5000c2b80c07c0b, 0xd8080d1080cf000].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x89bceb9aae78f0df, 0x2000608a24f99fef, 0xc7d76c7451c44036, 0xf8968b084ea1a5, 0xa6cb8a6920a60b8a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x2412fd66af8666ea, 0x9465c9c66d4c6693, 0x111460d05a0865c, 0xa25654e446762067, 0x69e745de6267a5a5].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x416c37158333d22b, 0x4f3d64b3fa453f04, 0xc632585b244573dc, 0x2a7542274406673f, 0x2b4873e87f3e07b4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x89694806648a284, 0xa08a1188b0c0808a, 0x5248b64c8a2d080a, 0xbc4c8a724890dc8a, 0x4f22008808892dc8].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x5268741a45925e55, 0xb026ea226c9e2649, 0xef8276de274da28c, 0x872127f20258fd28, 0x2914c28b26289222].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd4da440702078408, 0xb0788742204e7864, 0x47c78cf842cc178a, 0x2008798d8786a072, 0x788494dc44072202].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x44f8d04f4b44f118, 0xb04d2744fe4e0404, 0x244502f83f6cd500, 0xb04e6a14d47404, 0x51908510f83f8cd5].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5758445082009e08, 0x9e9a29d9867485e6, 0xeb99aeb59b4b09a4, 0xb2cd666c59b0c12f, 0x454fd9b6f886ed19].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.branch (.leaf ([0xc054d80510c04ec4, 0x740664903c4405d0, 0xcf802ac506ab0068, 0x2008072a00707806, 0x78740724403e202].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x8a514c9b925a4d22, 0x657684451820a3c0, 0x956ac8596474848, 0x12c5330b5a22b08e, 0xa32e59ced992ed17].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x4604785feb85fad8, 0x325482005408606e, 0xa9560a745f6445dc, 0xcdd40ab5610b05f, 0x6192460eb4612f86].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x537e443762010e08, 0x7a3267938e743846, 0x8c537cc13a4b032a, 0x94d8276d138acd1d, 0x2fedd3a0da39ed93].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc877328752d86526, 0xfc2da882de7c87b4, 0xd88224c65c8843c, 0x60a086b008674c86, 0x87cb4872c0870b48].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x1ced81909c20048, 0xd81929c204481e92, 0x49c208481eb201b4, 0xc081d1201b6d819, 0x2102a138260fe202].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x87349c72f1472ccc, 0x7406644722207380, 0xcf8424cd73ab04d0, 0x684474e0e746d873, 0x426cd750b04d2740].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x34b40f4b20900700, 0x271262103a204b61, 0xa37246334be2b4ba, 0xc04b4d8454ce4425, 0x2ce5b2b6574c24f4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x49682696508962fc, 0xb094e8a502740984, 0x1296e0e95af8752, 0x782a9742609a2097, 0x97c4e97a4a504449].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xe1384a15a4415636, 0x7e1427a15c741404, 0x6b6160b015ea1144, 0x50fe162f814eba14, 0x1654c15909153021].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x56b6445522005e08, 0x8669a856c8746b86, 0x4b56ccb06bc9569c, 0x1cd16c2cd1d8b96b, 0x6cef8666dd6cad96].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x83f8f8338ce3f6b0, 0x18402d0400343fe2, 0xe3440b2c40884405, 0x189641628410cc40, 0x33cb433b0841ce94].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x88d1148ef088ecfc, 0x29238254f62008c0, 0x8448f6355c0318f4, 0xfe957d2927b6748f, 0x89ace916b0810a18].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc2ba3429a282b0e4, 0x442ce20108082a47, 0x8652b24a2ae492d4, 0xc0892d2852e4742d, 0x2ecb026e952e2911].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb7a8457a0445f837, 0x5b7f6577ea4f7e24, 0x27b82075816747fa, 0xb88b6a0873847f36, 0x8289f80c97800936].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x65d8652484953c44, 0x8858a865e0745da6, 0x2a15a08a59a89590, 0xaac45a2c25e4b05e, 0x5dece5bcc65b8c55].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x39e60f9e409866a1, 0x2712e210a4209e81, 0x237162339ee2b9ec, 0xf04b55e4550e4420, 0x28e5b252579f44f9].foldr (fun a b : Nat => a + 2^64 * b) 0))))))))) 20)
def rootLinks := directLinks rootOffsets rootEdges 9
def rootSample : Nat × Nat := (([0x81c0607020180406, 0xc160f06038140e02, 0x4130884c06130683, 0x60a0542215028542, 0x9068141a0a058241, 0x74321b0586c301a0, 0x381e0e074321d068, 0x2612094422502894, 0x48a446271209844, 0x8ac162b140a44229, 0x8582d068b4542b11, 0x233118cc582e150b, 0x61a0d46235190cc6, 0x88e432391a0d8643, 0xe8643a150e870391, 0x61e0f8783d1c0, 0x6050180a0601818, 0x1101828060901818, 0x1c04070081c4806, 0x846070681c160702, 0x60e04038080e0103, 0xe15038380e068381, 0x483c0a0f0183c580, 0x4c02130603c140f0, 0x32130804c1613010, 0x151904c62131184c, 0x80541a150205402].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def rootTags := dagTraceTags rootMask 96 (dagTagBases rootStock ([0x473e7fcef83fcc, 0x711fc7ffffff807e, 0xfffffffffb8cf9c, 0xffc0f1e07fe0f8ff, 0x81ff00f0f00fffff, 0xfff8000ff01ff, 0xfffe0001ffff00, 0xfe000000fff00000, 0xffffff].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x603162dc6781bcc, 0x500b455557538c72, 0xa64a4d4aa184a9c, 0x54c0a1602ba0a8aa, 0x81fd00f060095929, 0x414e7e3018ed01f6, 0x60f7fc0001d6f600, 0x7c0000008d801000, 0xe00604180feffdb].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 9 rootData
def rootCheck := dagCheckNode rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) 1351 rootStates noMoves rootLinks rootSample rootTags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootAutos : DagMovesOK rootMask rootGoal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootRoots : dagCheckRoots rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) rootWitnesses (dagRef 1351 rootStates noMoves rootLinks 0) rootStock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock0 : treeBlock 0 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2 : treeBlock 2 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock4 : treeBlock 4 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock6 : treeBlock 6 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock8 : treeBlock 8 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock10 : treeBlock 10 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock12 : treeBlock 12 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock14 : treeBlock 14 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock16 : treeBlock 16 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock18 : treeBlock 18 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock20 : treeBlock 20 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock22 : treeBlock 22 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock24 : treeBlock 24 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock26 : treeBlock 26 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock28 : treeBlock 28 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock30 : treeBlock 30 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock32 : treeBlock 32 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock34 : treeBlock 34 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock36 : treeBlock 36 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock38 : treeBlock 38 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock40 : treeBlock 40 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock42 : treeBlock 42 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock44 : treeBlock 44 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock46 : treeBlock 46 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock48 : treeBlock 48 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock50 : treeBlock 50 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock52 : treeBlock 52 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock54 : treeBlock 54 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock56 : treeBlock 56 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock58 : treeBlock 58 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock60 : treeBlock 60 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock62 : treeBlock 62 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock64 : treeBlock 64 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock66 : treeBlock 66 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock68 : treeBlock 68 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock70 : treeBlock 70 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock72 : treeBlock 72 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock74 : treeBlock 74 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock76 : treeBlock 76 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock78 : treeBlock 78 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock80 : treeBlock 80 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock82 : treeBlock 82 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock84 : treeBlock 84 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock86 : treeBlock 86 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock88 : treeBlock 88 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock90 : treeBlock 90 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock92 : treeBlock 92 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock94 : treeBlock 94 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock96 : treeBlock 96 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock98 : treeBlock 98 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock100 : treeBlock 100 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock102 : treeBlock 102 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock104 : treeBlock 104 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock106 : treeBlock 106 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock108 : treeBlock 108 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock110 : treeBlock 110 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock112 : treeBlock 112 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock114 : treeBlock 114 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock116 : treeBlock 116 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock118 : treeBlock 118 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock120 : treeBlock 120 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock122 : treeBlock 122 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock124 : treeBlock 124 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock126 : treeBlock 126 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock128 : treeBlock 128 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock130 : treeBlock 130 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock132 : treeBlock 132 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock134 : treeBlock 134 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock136 : treeBlock 136 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock138 : treeBlock 138 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock140 : treeBlock 140 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock142 : treeBlock 142 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock144 : treeBlock 144 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock146 : treeBlock 146 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock148 : treeBlock 148 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock150 : treeBlock 150 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock152 : treeBlock 152 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock154 : treeBlock 154 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock156 : treeBlock 156 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock158 : treeBlock 158 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock160 : treeBlock 160 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock162 : treeBlock 162 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock164 : treeBlock 164 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock166 : treeBlock 166 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock168 : treeBlock 168 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock170 : treeBlock 170 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock172 : treeBlock 172 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock174 : treeBlock 174 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock176 : treeBlock 176 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock178 : treeBlock 178 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock180 : treeBlock 180 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock182 : treeBlock 182 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock184 : treeBlock 184 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock186 : treeBlock 186 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock188 : treeBlock 188 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock190 : treeBlock 190 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock192 : treeBlock 192 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock194 : treeBlock 194 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock196 : treeBlock 196 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock198 : treeBlock 198 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock200 : treeBlock 200 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock202 : treeBlock 202 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock204 : treeBlock 204 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock206 : treeBlock 206 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock208 : treeBlock 208 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock210 : treeBlock 210 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock212 : treeBlock 212 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock214 : treeBlock 214 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock216 : treeBlock 216 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock218 : treeBlock 218 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock220 : treeBlock 220 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock222 : treeBlock 222 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock224 : treeBlock 224 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock226 : treeBlock 226 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock228 : treeBlock 228 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock230 : treeBlock 230 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock232 : treeBlock 232 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock234 : treeBlock 234 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock236 : treeBlock 236 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock238 : treeBlock 238 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock240 : treeBlock 240 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock242 : treeBlock 242 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock244 : treeBlock 244 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock246 : treeBlock 246 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock248 : treeBlock 248 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock250 : treeBlock 250 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock252 : treeBlock 252 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock254 : treeBlock 254 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock256 : treeBlock 256 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock258 : treeBlock 258 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock260 : treeBlock 260 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock262 : treeBlock 262 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock264 : treeBlock 264 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock266 : treeBlock 266 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock268 : treeBlock 268 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock270 : treeBlock 270 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock272 : treeBlock 272 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock274 : treeBlock 274 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock276 : treeBlock 276 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock278 : treeBlock 278 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock280 : treeBlock 280 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock282 : treeBlock 282 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock284 : treeBlock 284 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock286 : treeBlock 286 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock288 : treeBlock 288 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock290 : treeBlock 290 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock292 : treeBlock 292 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock294 : treeBlock 294 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock296 : treeBlock 296 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock298 : treeBlock 298 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock300 : treeBlock 300 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock302 : treeBlock 302 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock304 : treeBlock 304 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock306 : treeBlock 306 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock308 : treeBlock 308 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock310 : treeBlock 310 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock312 : treeBlock 312 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock314 : treeBlock 314 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock316 : treeBlock 316 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock318 : treeBlock 318 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock320 : treeBlock 320 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock322 : treeBlock 322 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock324 : treeBlock 324 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock326 : treeBlock 326 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock328 : treeBlock 328 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock330 : treeBlock 330 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock332 : treeBlock 332 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock334 : treeBlock 334 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock336 : treeBlock 336 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock338 : treeBlock 338 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock340 : treeBlock 340 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock342 : treeBlock 342 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock344 : treeBlock 344 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock346 : treeBlock 346 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock348 : treeBlock 348 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock350 : treeBlock 350 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock352 : treeBlock 352 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock354 : treeBlock 354 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock356 : treeBlock 356 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock358 : treeBlock 358 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock360 : treeBlock 360 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock362 : treeBlock 362 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock364 : treeBlock 364 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock366 : treeBlock 366 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock368 : treeBlock 368 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock370 : treeBlock 370 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock372 : treeBlock 372 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock374 : treeBlock 374 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock376 : treeBlock 376 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock378 : treeBlock 378 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock380 : treeBlock 380 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock382 : treeBlock 382 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock384 : treeBlock 384 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock386 : treeBlock 386 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock388 : treeBlock 388 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock390 : treeBlock 390 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock392 : treeBlock 392 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock394 : treeBlock 394 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock396 : treeBlock 396 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock398 : treeBlock 398 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock400 : treeBlock 400 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock402 : treeBlock 402 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock404 : treeBlock 404 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock406 : treeBlock 406 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock408 : treeBlock 408 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock410 : treeBlock 410 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock412 : treeBlock 412 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock414 : treeBlock 414 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock416 : treeBlock 416 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock418 : treeBlock 418 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock420 : treeBlock 420 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock422 : treeBlock 422 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock424 : treeBlock 424 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock426 : treeBlock 426 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock428 : treeBlock 428 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock430 : treeBlock 430 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock432 : treeBlock 432 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock434 : treeBlock 434 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock436 : treeBlock 436 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock438 : treeBlock 438 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock440 : treeBlock 440 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock442 : treeBlock 442 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock444 : treeBlock 444 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock446 : treeBlock 446 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock448 : treeBlock 448 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock450 : treeBlock 450 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock452 : treeBlock 452 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock454 : treeBlock 454 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock456 : treeBlock 456 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock458 : treeBlock 458 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock460 : treeBlock 460 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock462 : treeBlock 462 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock464 : treeBlock 464 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock466 : treeBlock 466 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock468 : treeBlock 468 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock470 : treeBlock 470 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock472 : treeBlock 472 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock474 : treeBlock 474 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock476 : treeBlock 476 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock478 : treeBlock 478 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock480 : treeBlock 480 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock482 : treeBlock 482 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock484 : treeBlock 484 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock486 : treeBlock 486 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock488 : treeBlock 488 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock490 : treeBlock 490 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock492 : treeBlock 492 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock494 : treeBlock 494 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock496 : treeBlock 496 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock498 : treeBlock 498 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock500 : treeBlock 500 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock502 : treeBlock 502 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock504 : treeBlock 504 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock506 : treeBlock 506 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock508 : treeBlock 508 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock510 : treeBlock 510 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock512 : treeBlock 512 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock514 : treeBlock 514 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock516 : treeBlock 516 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock518 : treeBlock 518 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock520 : treeBlock 520 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock522 : treeBlock 522 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock524 : treeBlock 524 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock526 : treeBlock 526 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock528 : treeBlock 528 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock530 : treeBlock 530 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock532 : treeBlock 532 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock534 : treeBlock 534 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock536 : treeBlock 536 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock538 : treeBlock 538 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock540 : treeBlock 540 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock542 : treeBlock 542 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock544 : treeBlock 544 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock546 : treeBlock 546 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock548 : treeBlock 548 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock550 : treeBlock 550 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock552 : treeBlock 552 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock554 : treeBlock 554 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock556 : treeBlock 556 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock558 : treeBlock 558 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock560 : treeBlock 560 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock562 : treeBlock 562 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock564 : treeBlock 564 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock566 : treeBlock 566 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock568 : treeBlock 568 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock570 : treeBlock 570 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock572 : treeBlock 572 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock574 : treeBlock 574 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock576 : treeBlock 576 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock578 : treeBlock 578 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock580 : treeBlock 580 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock582 : treeBlock 582 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock584 : treeBlock 584 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock586 : treeBlock 586 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock588 : treeBlock 588 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock590 : treeBlock 590 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock592 : treeBlock 592 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock594 : treeBlock 594 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock596 : treeBlock 596 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock598 : treeBlock 598 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock600 : treeBlock 600 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock602 : treeBlock 602 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock604 : treeBlock 604 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock606 : treeBlock 606 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock608 : treeBlock 608 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock610 : treeBlock 610 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock612 : treeBlock 612 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock614 : treeBlock 614 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock616 : treeBlock 616 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock618 : treeBlock 618 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock620 : treeBlock 620 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock622 : treeBlock 622 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock624 : treeBlock 624 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock626 : treeBlock 626 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock628 : treeBlock 628 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock630 : treeBlock 630 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock632 : treeBlock 632 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock634 : treeBlock 634 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock636 : treeBlock 636 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock638 : treeBlock 638 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock640 : treeBlock 640 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock642 : treeBlock 642 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock644 : treeBlock 644 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock646 : treeBlock 646 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock648 : treeBlock 648 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock650 : treeBlock 650 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock652 : treeBlock 652 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock654 : treeBlock 654 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock656 : treeBlock 656 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock658 : treeBlock 658 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock660 : treeBlock 660 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock662 : treeBlock 662 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock664 : treeBlock 664 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock666 : treeBlock 666 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock668 : treeBlock 668 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock670 : treeBlock 670 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock672 : treeBlock 672 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock674 : treeBlock 674 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock676 : treeBlock 676 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock678 : treeBlock 678 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock680 : treeBlock 680 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock682 : treeBlock 682 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock684 : treeBlock 684 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock686 : treeBlock 686 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock688 : treeBlock 688 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock690 : treeBlock 690 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock692 : treeBlock 692 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock694 : treeBlock 694 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock696 : treeBlock 696 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock698 : treeBlock 698 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock700 : treeBlock 700 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock702 : treeBlock 702 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock704 : treeBlock 704 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock706 : treeBlock 706 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock708 : treeBlock 708 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock710 : treeBlock 710 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock712 : treeBlock 712 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock714 : treeBlock 714 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock716 : treeBlock 716 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock718 : treeBlock 718 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock720 : treeBlock 720 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock722 : treeBlock 722 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock724 : treeBlock 724 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock726 : treeBlock 726 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock728 : treeBlock 728 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock730 : treeBlock 730 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock732 : treeBlock 732 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock734 : treeBlock 734 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock736 : treeBlock 736 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock738 : treeBlock 738 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock740 : treeBlock 740 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock742 : treeBlock 742 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock744 : treeBlock 744 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock746 : treeBlock 746 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock748 : treeBlock 748 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock750 : treeBlock 750 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock752 : treeBlock 752 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock754 : treeBlock 754 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock756 : treeBlock 756 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock758 : treeBlock 758 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock760 : treeBlock 760 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock762 : treeBlock 762 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock764 : treeBlock 764 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock766 : treeBlock 766 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock768 : treeBlock 768 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock770 : treeBlock 770 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock772 : treeBlock 772 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock774 : treeBlock 774 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock776 : treeBlock 776 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock778 : treeBlock 778 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock780 : treeBlock 780 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock782 : treeBlock 782 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock784 : treeBlock 784 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock786 : treeBlock 786 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock788 : treeBlock 788 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock790 : treeBlock 790 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock792 : treeBlock 792 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock794 : treeBlock 794 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock796 : treeBlock 796 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock798 : treeBlock 798 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock800 : treeBlock 800 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock802 : treeBlock 802 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock804 : treeBlock 804 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock806 : treeBlock 806 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock808 : treeBlock 808 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock810 : treeBlock 810 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock812 : treeBlock 812 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock814 : treeBlock 814 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock816 : treeBlock 816 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock818 : treeBlock 818 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock820 : treeBlock 820 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock822 : treeBlock 822 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock824 : treeBlock 824 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock826 : treeBlock 826 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock828 : treeBlock 828 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock830 : treeBlock 830 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock832 : treeBlock 832 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock834 : treeBlock 834 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock836 : treeBlock 836 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock838 : treeBlock 838 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock840 : treeBlock 840 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock842 : treeBlock 842 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock844 : treeBlock 844 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock846 : treeBlock 846 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock848 : treeBlock 848 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock850 : treeBlock 850 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock852 : treeBlock 852 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock854 : treeBlock 854 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock856 : treeBlock 856 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock858 : treeBlock 858 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock860 : treeBlock 860 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock862 : treeBlock 862 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock864 : treeBlock 864 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock866 : treeBlock 866 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock868 : treeBlock 868 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock870 : treeBlock 870 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock872 : treeBlock 872 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock874 : treeBlock 874 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock876 : treeBlock 876 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock878 : treeBlock 878 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock880 : treeBlock 880 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock882 : treeBlock 882 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock884 : treeBlock 884 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock886 : treeBlock 886 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock888 : treeBlock 888 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock890 : treeBlock 890 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock892 : treeBlock 892 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock894 : treeBlock 894 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock896 : treeBlock 896 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock898 : treeBlock 898 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock900 : treeBlock 900 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock902 : treeBlock 902 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock904 : treeBlock 904 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock906 : treeBlock 906 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock908 : treeBlock 908 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock910 : treeBlock 910 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock912 : treeBlock 912 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock914 : treeBlock 914 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock916 : treeBlock 916 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock918 : treeBlock 918 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock920 : treeBlock 920 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock922 : treeBlock 922 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock924 : treeBlock 924 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock926 : treeBlock 926 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock928 : treeBlock 928 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock930 : treeBlock 930 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock932 : treeBlock 932 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock934 : treeBlock 934 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock936 : treeBlock 936 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock938 : treeBlock 938 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock940 : treeBlock 940 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock942 : treeBlock 942 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock944 : treeBlock 944 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock946 : treeBlock 946 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock948 : treeBlock 948 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock950 : treeBlock 950 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock952 : treeBlock 952 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock954 : treeBlock 954 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock956 : treeBlock 956 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock958 : treeBlock 958 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock960 : treeBlock 960 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock962 : treeBlock 962 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock964 : treeBlock 964 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock966 : treeBlock 966 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock968 : treeBlock 968 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock970 : treeBlock 970 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock972 : treeBlock 972 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock974 : treeBlock 974 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock976 : treeBlock 976 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock978 : treeBlock 978 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock980 : treeBlock 980 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock982 : treeBlock 982 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock984 : treeBlock 984 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock986 : treeBlock 986 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock988 : treeBlock 988 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock990 : treeBlock 990 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock992 : treeBlock 992 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock994 : treeBlock 994 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock996 : treeBlock 996 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock998 : treeBlock 998 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1000 : treeBlock 1000 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1002 : treeBlock 1002 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1004 : treeBlock 1004 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1006 : treeBlock 1006 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1008 : treeBlock 1008 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1010 : treeBlock 1010 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1012 : treeBlock 1012 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1014 : treeBlock 1014 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1016 : treeBlock 1016 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1018 : treeBlock 1018 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1020 : treeBlock 1020 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1022 : treeBlock 1022 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1024 : treeBlock 1024 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1026 : treeBlock 1026 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1028 : treeBlock 1028 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1030 : treeBlock 1030 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1032 : treeBlock 1032 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1034 : treeBlock 1034 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1036 : treeBlock 1036 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1038 : treeBlock 1038 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1040 : treeBlock 1040 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1042 : treeBlock 1042 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1044 : treeBlock 1044 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1046 : treeBlock 1046 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1048 : treeBlock 1048 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1050 : treeBlock 1050 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1052 : treeBlock 1052 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1054 : treeBlock 1054 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1056 : treeBlock 1056 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1058 : treeBlock 1058 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1060 : treeBlock 1060 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1062 : treeBlock 1062 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1064 : treeBlock 1064 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1066 : treeBlock 1066 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1068 : treeBlock 1068 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1070 : treeBlock 1070 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1072 : treeBlock 1072 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1074 : treeBlock 1074 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1076 : treeBlock 1076 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1078 : treeBlock 1078 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1080 : treeBlock 1080 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1082 : treeBlock 1082 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1084 : treeBlock 1084 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1086 : treeBlock 1086 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1088 : treeBlock 1088 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1090 : treeBlock 1090 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1092 : treeBlock 1092 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1094 : treeBlock 1094 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1096 : treeBlock 1096 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1098 : treeBlock 1098 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1100 : treeBlock 1100 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1102 : treeBlock 1102 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1104 : treeBlock 1104 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1106 : treeBlock 1106 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1108 : treeBlock 1108 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1110 : treeBlock 1110 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1112 : treeBlock 1112 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1114 : treeBlock 1114 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1116 : treeBlock 1116 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1118 : treeBlock 1118 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1120 : treeBlock 1120 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1122 : treeBlock 1122 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1124 : treeBlock 1124 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1126 : treeBlock 1126 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1128 : treeBlock 1128 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1130 : treeBlock 1130 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1132 : treeBlock 1132 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1134 : treeBlock 1134 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1136 : treeBlock 1136 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1138 : treeBlock 1138 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1140 : treeBlock 1140 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1142 : treeBlock 1142 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1144 : treeBlock 1144 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1146 : treeBlock 1146 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1148 : treeBlock 1148 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1150 : treeBlock 1150 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1152 : treeBlock 1152 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1154 : treeBlock 1154 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1156 : treeBlock 1156 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1158 : treeBlock 1158 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1160 : treeBlock 1160 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1162 : treeBlock 1162 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1164 : treeBlock 1164 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1166 : treeBlock 1166 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1168 : treeBlock 1168 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1170 : treeBlock 1170 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1172 : treeBlock 1172 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1174 : treeBlock 1174 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1176 : treeBlock 1176 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1178 : treeBlock 1178 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1180 : treeBlock 1180 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1182 : treeBlock 1182 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1184 : treeBlock 1184 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1186 : treeBlock 1186 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1188 : treeBlock 1188 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1190 : treeBlock 1190 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1192 : treeBlock 1192 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1194 : treeBlock 1194 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1196 : treeBlock 1196 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1198 : treeBlock 1198 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1200 : treeBlock 1200 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1202 : treeBlock 1202 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1204 : treeBlock 1204 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1206 : treeBlock 1206 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1208 : treeBlock 1208 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1210 : treeBlock 1210 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1212 : treeBlock 1212 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1214 : treeBlock 1214 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1216 : treeBlock 1216 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1218 : treeBlock 1218 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1220 : treeBlock 1220 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1222 : treeBlock 1222 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1224 : treeBlock 1224 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1226 : treeBlock 1226 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1228 : treeBlock 1228 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1230 : treeBlock 1230 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1232 : treeBlock 1232 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1234 : treeBlock 1234 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1236 : treeBlock 1236 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1238 : treeBlock 1238 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1240 : treeBlock 1240 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1242 : treeBlock 1242 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1244 : treeBlock 1244 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1246 : treeBlock 1246 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1248 : treeBlock 1248 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1250 : treeBlock 1250 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1252 : treeBlock 1252 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1254 : treeBlock 1254 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1256 : treeBlock 1256 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1258 : treeBlock 1258 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1260 : treeBlock 1260 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1262 : treeBlock 1262 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1264 : treeBlock 1264 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1266 : treeBlock 1266 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1268 : treeBlock 1268 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1270 : treeBlock 1270 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1272 : treeBlock 1272 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1274 : treeBlock 1274 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1276 : treeBlock 1276 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1278 : treeBlock 1278 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1280 : treeBlock 1280 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1282 : treeBlock 1282 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1284 : treeBlock 1284 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1286 : treeBlock 1286 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1288 : treeBlock 1288 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1290 : treeBlock 1290 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1292 : treeBlock 1292 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1294 : treeBlock 1294 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1296 : treeBlock 1296 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1298 : treeBlock 1298 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1300 : treeBlock 1300 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1302 : treeBlock 1302 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1304 : treeBlock 1304 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1306 : treeBlock 1306 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1308 : treeBlock 1308 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1310 : treeBlock 1310 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1312 : treeBlock 1312 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1314 : treeBlock 1314 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1316 : treeBlock 1316 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1318 : treeBlock 1318 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1320 : treeBlock 1320 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1322 : treeBlock 1322 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1324 : treeBlock 1324 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1326 : treeBlock 1326 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1328 : treeBlock 1328 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1330 : treeBlock 1330 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1332 : treeBlock 1332 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1334 : treeBlock 1334 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1336 : treeBlock 1336 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1338 : treeBlock 1338 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1340 : treeBlock 1340 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1342 : treeBlock 1342 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1344 : treeBlock 1344 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1346 : treeBlock 1346 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1348 : treeBlock 1348 2 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1350 : treeBlock 1350 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def rootBlocks : treeBlock 0 1351 rootCheck = true := (@treeBlock_merge 0 674 677 rootCheck (@treeBlock_merge 0 336 338 rootCheck (@treeBlock_merge 0 168 168 rootCheck (@treeBlock_merge 0 84 84 rootCheck (@treeBlock_merge 0 42 42 rootCheck (@treeBlock_merge 0 20 22 rootCheck (@treeBlock_merge 0 10 10 rootCheck (@treeBlock_merge 0 4 6 rootCheck (@treeBlock_merge 0 2 2 rootCheck rootBlock0 rootBlock2) (@treeBlock_merge 4 2 4 rootCheck rootBlock4 (@treeBlock_merge 6 2 2 rootCheck rootBlock6 rootBlock8))) (@treeBlock_merge 10 4 6 rootCheck (@treeBlock_merge 10 2 2 rootCheck rootBlock10 rootBlock12) (@treeBlock_merge 14 2 4 rootCheck rootBlock14 (@treeBlock_merge 16 2 2 rootCheck rootBlock16 rootBlock18)))) (@treeBlock_merge 20 10 12 rootCheck (@treeBlock_merge 20 4 6 rootCheck (@treeBlock_merge 20 2 2 rootCheck rootBlock20 rootBlock22) (@treeBlock_merge 24 2 4 rootCheck rootBlock24 (@treeBlock_merge 26 2 2 rootCheck rootBlock26 rootBlock28))) (@treeBlock_merge 30 6 6 rootCheck (@treeBlock_merge 30 2 4 rootCheck rootBlock30 (@treeBlock_merge 32 2 2 rootCheck rootBlock32 rootBlock34)) (@treeBlock_merge 36 2 4 rootCheck rootBlock36 (@treeBlock_merge 38 2 2 rootCheck rootBlock38 rootBlock40))))) (@treeBlock_merge 42 20 22 rootCheck (@treeBlock_merge 42 10 10 rootCheck (@treeBlock_merge 42 4 6 rootCheck (@treeBlock_merge 42 2 2 rootCheck rootBlock42 rootBlock44) (@treeBlock_merge 46 2 4 rootCheck rootBlock46 (@treeBlock_merge 48 2 2 rootCheck rootBlock48 rootBlock50))) (@treeBlock_merge 52 4 6 rootCheck (@treeBlock_merge 52 2 2 rootCheck rootBlock52 rootBlock54) (@treeBlock_merge 56 2 4 rootCheck rootBlock56 (@treeBlock_merge 58 2 2 rootCheck rootBlock58 rootBlock60)))) (@treeBlock_merge 62 10 12 rootCheck (@treeBlock_merge 62 4 6 rootCheck (@treeBlock_merge 62 2 2 rootCheck rootBlock62 rootBlock64) (@treeBlock_merge 66 2 4 rootCheck rootBlock66 (@treeBlock_merge 68 2 2 rootCheck rootBlock68 rootBlock70))) (@treeBlock_merge 72 6 6 rootCheck (@treeBlock_merge 72 2 4 rootCheck rootBlock72 (@treeBlock_merge 74 2 2 rootCheck rootBlock74 rootBlock76)) (@treeBlock_merge 78 2 4 rootCheck rootBlock78 (@treeBlock_merge 80 2 2 rootCheck rootBlock80 rootBlock82)))))) (@treeBlock_merge 84 42 42 rootCheck (@treeBlock_merge 84 20 22 rootCheck (@treeBlock_merge 84 10 10 rootCheck (@treeBlock_merge 84 4 6 rootCheck (@treeBlock_merge 84 2 2 rootCheck rootBlock84 rootBlock86) (@treeBlock_merge 88 2 4 rootCheck rootBlock88 (@treeBlock_merge 90 2 2 rootCheck rootBlock90 rootBlock92))) (@treeBlock_merge 94 4 6 rootCheck (@treeBlock_merge 94 2 2 rootCheck rootBlock94 rootBlock96) (@treeBlock_merge 98 2 4 rootCheck rootBlock98 (@treeBlock_merge 100 2 2 rootCheck rootBlock100 rootBlock102)))) (@treeBlock_merge 104 10 12 rootCheck (@treeBlock_merge 104 4 6 rootCheck (@treeBlock_merge 104 2 2 rootCheck rootBlock104 rootBlock106) (@treeBlock_merge 108 2 4 rootCheck rootBlock108 (@treeBlock_merge 110 2 2 rootCheck rootBlock110 rootBlock112))) (@treeBlock_merge 114 6 6 rootCheck (@treeBlock_merge 114 2 4 rootCheck rootBlock114 (@treeBlock_merge 116 2 2 rootCheck rootBlock116 rootBlock118)) (@treeBlock_merge 120 2 4 rootCheck rootBlock120 (@treeBlock_merge 122 2 2 rootCheck rootBlock122 rootBlock124))))) (@treeBlock_merge 126 20 22 rootCheck (@treeBlock_merge 126 10 10 rootCheck (@treeBlock_merge 126 4 6 rootCheck (@treeBlock_merge 126 2 2 rootCheck rootBlock126 rootBlock128) (@treeBlock_merge 130 2 4 rootCheck rootBlock130 (@treeBlock_merge 132 2 2 rootCheck rootBlock132 rootBlock134))) (@treeBlock_merge 136 4 6 rootCheck (@treeBlock_merge 136 2 2 rootCheck rootBlock136 rootBlock138) (@treeBlock_merge 140 2 4 rootCheck rootBlock140 (@treeBlock_merge 142 2 2 rootCheck rootBlock142 rootBlock144)))) (@treeBlock_merge 146 10 12 rootCheck (@treeBlock_merge 146 4 6 rootCheck (@treeBlock_merge 146 2 2 rootCheck rootBlock146 rootBlock148) (@treeBlock_merge 150 2 4 rootCheck rootBlock150 (@treeBlock_merge 152 2 2 rootCheck rootBlock152 rootBlock154))) (@treeBlock_merge 156 6 6 rootCheck (@treeBlock_merge 156 2 4 rootCheck rootBlock156 (@treeBlock_merge 158 2 2 rootCheck rootBlock158 rootBlock160)) (@treeBlock_merge 162 2 4 rootCheck rootBlock162 (@treeBlock_merge 164 2 2 rootCheck rootBlock164 rootBlock166))))))) (@treeBlock_merge 168 84 84 rootCheck (@treeBlock_merge 168 42 42 rootCheck (@treeBlock_merge 168 20 22 rootCheck (@treeBlock_merge 168 10 10 rootCheck (@treeBlock_merge 168 4 6 rootCheck (@treeBlock_merge 168 2 2 rootCheck rootBlock168 rootBlock170) (@treeBlock_merge 172 2 4 rootCheck rootBlock172 (@treeBlock_merge 174 2 2 rootCheck rootBlock174 rootBlock176))) (@treeBlock_merge 178 4 6 rootCheck (@treeBlock_merge 178 2 2 rootCheck rootBlock178 rootBlock180) (@treeBlock_merge 182 2 4 rootCheck rootBlock182 (@treeBlock_merge 184 2 2 rootCheck rootBlock184 rootBlock186)))) (@treeBlock_merge 188 10 12 rootCheck (@treeBlock_merge 188 4 6 rootCheck (@treeBlock_merge 188 2 2 rootCheck rootBlock188 rootBlock190) (@treeBlock_merge 192 2 4 rootCheck rootBlock192 (@treeBlock_merge 194 2 2 rootCheck rootBlock194 rootBlock196))) (@treeBlock_merge 198 6 6 rootCheck (@treeBlock_merge 198 2 4 rootCheck rootBlock198 (@treeBlock_merge 200 2 2 rootCheck rootBlock200 rootBlock202)) (@treeBlock_merge 204 2 4 rootCheck rootBlock204 (@treeBlock_merge 206 2 2 rootCheck rootBlock206 rootBlock208))))) (@treeBlock_merge 210 20 22 rootCheck (@treeBlock_merge 210 10 10 rootCheck (@treeBlock_merge 210 4 6 rootCheck (@treeBlock_merge 210 2 2 rootCheck rootBlock210 rootBlock212) (@treeBlock_merge 214 2 4 rootCheck rootBlock214 (@treeBlock_merge 216 2 2 rootCheck rootBlock216 rootBlock218))) (@treeBlock_merge 220 4 6 rootCheck (@treeBlock_merge 220 2 2 rootCheck rootBlock220 rootBlock222) (@treeBlock_merge 224 2 4 rootCheck rootBlock224 (@treeBlock_merge 226 2 2 rootCheck rootBlock226 rootBlock228)))) (@treeBlock_merge 230 10 12 rootCheck (@treeBlock_merge 230 4 6 rootCheck (@treeBlock_merge 230 2 2 rootCheck rootBlock230 rootBlock232) (@treeBlock_merge 234 2 4 rootCheck rootBlock234 (@treeBlock_merge 236 2 2 rootCheck rootBlock236 rootBlock238))) (@treeBlock_merge 240 6 6 rootCheck (@treeBlock_merge 240 2 4 rootCheck rootBlock240 (@treeBlock_merge 242 2 2 rootCheck rootBlock242 rootBlock244)) (@treeBlock_merge 246 2 4 rootCheck rootBlock246 (@treeBlock_merge 248 2 2 rootCheck rootBlock248 rootBlock250)))))) (@treeBlock_merge 252 42 42 rootCheck (@treeBlock_merge 252 20 22 rootCheck (@treeBlock_merge 252 10 10 rootCheck (@treeBlock_merge 252 4 6 rootCheck (@treeBlock_merge 252 2 2 rootCheck rootBlock252 rootBlock254) (@treeBlock_merge 256 2 4 rootCheck rootBlock256 (@treeBlock_merge 258 2 2 rootCheck rootBlock258 rootBlock260))) (@treeBlock_merge 262 4 6 rootCheck (@treeBlock_merge 262 2 2 rootCheck rootBlock262 rootBlock264) (@treeBlock_merge 266 2 4 rootCheck rootBlock266 (@treeBlock_merge 268 2 2 rootCheck rootBlock268 rootBlock270)))) (@treeBlock_merge 272 10 12 rootCheck (@treeBlock_merge 272 4 6 rootCheck (@treeBlock_merge 272 2 2 rootCheck rootBlock272 rootBlock274) (@treeBlock_merge 276 2 4 rootCheck rootBlock276 (@treeBlock_merge 278 2 2 rootCheck rootBlock278 rootBlock280))) (@treeBlock_merge 282 6 6 rootCheck (@treeBlock_merge 282 2 4 rootCheck rootBlock282 (@treeBlock_merge 284 2 2 rootCheck rootBlock284 rootBlock286)) (@treeBlock_merge 288 2 4 rootCheck rootBlock288 (@treeBlock_merge 290 2 2 rootCheck rootBlock290 rootBlock292))))) (@treeBlock_merge 294 20 22 rootCheck (@treeBlock_merge 294 10 10 rootCheck (@treeBlock_merge 294 4 6 rootCheck (@treeBlock_merge 294 2 2 rootCheck rootBlock294 rootBlock296) (@treeBlock_merge 298 2 4 rootCheck rootBlock298 (@treeBlock_merge 300 2 2 rootCheck rootBlock300 rootBlock302))) (@treeBlock_merge 304 4 6 rootCheck (@treeBlock_merge 304 2 2 rootCheck rootBlock304 rootBlock306) (@treeBlock_merge 308 2 4 rootCheck rootBlock308 (@treeBlock_merge 310 2 2 rootCheck rootBlock310 rootBlock312)))) (@treeBlock_merge 314 10 12 rootCheck (@treeBlock_merge 314 4 6 rootCheck (@treeBlock_merge 314 2 2 rootCheck rootBlock314 rootBlock316) (@treeBlock_merge 318 2 4 rootCheck rootBlock318 (@treeBlock_merge 320 2 2 rootCheck rootBlock320 rootBlock322))) (@treeBlock_merge 324 6 6 rootCheck (@treeBlock_merge 324 2 4 rootCheck rootBlock324 (@treeBlock_merge 326 2 2 rootCheck rootBlock326 rootBlock328)) (@treeBlock_merge 330 2 4 rootCheck rootBlock330 (@treeBlock_merge 332 2 2 rootCheck rootBlock332 rootBlock334)))))))) (@treeBlock_merge 336 168 170 rootCheck (@treeBlock_merge 336 84 84 rootCheck (@treeBlock_merge 336 42 42 rootCheck (@treeBlock_merge 336 20 22 rootCheck (@treeBlock_merge 336 10 10 rootCheck (@treeBlock_merge 336 4 6 rootCheck (@treeBlock_merge 336 2 2 rootCheck rootBlock336 rootBlock338) (@treeBlock_merge 340 2 4 rootCheck rootBlock340 (@treeBlock_merge 342 2 2 rootCheck rootBlock342 rootBlock344))) (@treeBlock_merge 346 4 6 rootCheck (@treeBlock_merge 346 2 2 rootCheck rootBlock346 rootBlock348) (@treeBlock_merge 350 2 4 rootCheck rootBlock350 (@treeBlock_merge 352 2 2 rootCheck rootBlock352 rootBlock354)))) (@treeBlock_merge 356 10 12 rootCheck (@treeBlock_merge 356 4 6 rootCheck (@treeBlock_merge 356 2 2 rootCheck rootBlock356 rootBlock358) (@treeBlock_merge 360 2 4 rootCheck rootBlock360 (@treeBlock_merge 362 2 2 rootCheck rootBlock362 rootBlock364))) (@treeBlock_merge 366 6 6 rootCheck (@treeBlock_merge 366 2 4 rootCheck rootBlock366 (@treeBlock_merge 368 2 2 rootCheck rootBlock368 rootBlock370)) (@treeBlock_merge 372 2 4 rootCheck rootBlock372 (@treeBlock_merge 374 2 2 rootCheck rootBlock374 rootBlock376))))) (@treeBlock_merge 378 20 22 rootCheck (@treeBlock_merge 378 10 10 rootCheck (@treeBlock_merge 378 4 6 rootCheck (@treeBlock_merge 378 2 2 rootCheck rootBlock378 rootBlock380) (@treeBlock_merge 382 2 4 rootCheck rootBlock382 (@treeBlock_merge 384 2 2 rootCheck rootBlock384 rootBlock386))) (@treeBlock_merge 388 4 6 rootCheck (@treeBlock_merge 388 2 2 rootCheck rootBlock388 rootBlock390) (@treeBlock_merge 392 2 4 rootCheck rootBlock392 (@treeBlock_merge 394 2 2 rootCheck rootBlock394 rootBlock396)))) (@treeBlock_merge 398 10 12 rootCheck (@treeBlock_merge 398 4 6 rootCheck (@treeBlock_merge 398 2 2 rootCheck rootBlock398 rootBlock400) (@treeBlock_merge 402 2 4 rootCheck rootBlock402 (@treeBlock_merge 404 2 2 rootCheck rootBlock404 rootBlock406))) (@treeBlock_merge 408 6 6 rootCheck (@treeBlock_merge 408 2 4 rootCheck rootBlock408 (@treeBlock_merge 410 2 2 rootCheck rootBlock410 rootBlock412)) (@treeBlock_merge 414 2 4 rootCheck rootBlock414 (@treeBlock_merge 416 2 2 rootCheck rootBlock416 rootBlock418)))))) (@treeBlock_merge 420 42 42 rootCheck (@treeBlock_merge 420 20 22 rootCheck (@treeBlock_merge 420 10 10 rootCheck (@treeBlock_merge 420 4 6 rootCheck (@treeBlock_merge 420 2 2 rootCheck rootBlock420 rootBlock422) (@treeBlock_merge 424 2 4 rootCheck rootBlock424 (@treeBlock_merge 426 2 2 rootCheck rootBlock426 rootBlock428))) (@treeBlock_merge 430 4 6 rootCheck (@treeBlock_merge 430 2 2 rootCheck rootBlock430 rootBlock432) (@treeBlock_merge 434 2 4 rootCheck rootBlock434 (@treeBlock_merge 436 2 2 rootCheck rootBlock436 rootBlock438)))) (@treeBlock_merge 440 10 12 rootCheck (@treeBlock_merge 440 4 6 rootCheck (@treeBlock_merge 440 2 2 rootCheck rootBlock440 rootBlock442) (@treeBlock_merge 444 2 4 rootCheck rootBlock444 (@treeBlock_merge 446 2 2 rootCheck rootBlock446 rootBlock448))) (@treeBlock_merge 450 6 6 rootCheck (@treeBlock_merge 450 2 4 rootCheck rootBlock450 (@treeBlock_merge 452 2 2 rootCheck rootBlock452 rootBlock454)) (@treeBlock_merge 456 2 4 rootCheck rootBlock456 (@treeBlock_merge 458 2 2 rootCheck rootBlock458 rootBlock460))))) (@treeBlock_merge 462 20 22 rootCheck (@treeBlock_merge 462 10 10 rootCheck (@treeBlock_merge 462 4 6 rootCheck (@treeBlock_merge 462 2 2 rootCheck rootBlock462 rootBlock464) (@treeBlock_merge 466 2 4 rootCheck rootBlock466 (@treeBlock_merge 468 2 2 rootCheck rootBlock468 rootBlock470))) (@treeBlock_merge 472 4 6 rootCheck (@treeBlock_merge 472 2 2 rootCheck rootBlock472 rootBlock474) (@treeBlock_merge 476 2 4 rootCheck rootBlock476 (@treeBlock_merge 478 2 2 rootCheck rootBlock478 rootBlock480)))) (@treeBlock_merge 482 10 12 rootCheck (@treeBlock_merge 482 4 6 rootCheck (@treeBlock_merge 482 2 2 rootCheck rootBlock482 rootBlock484) (@treeBlock_merge 486 2 4 rootCheck rootBlock486 (@treeBlock_merge 488 2 2 rootCheck rootBlock488 rootBlock490))) (@treeBlock_merge 492 6 6 rootCheck (@treeBlock_merge 492 2 4 rootCheck rootBlock492 (@treeBlock_merge 494 2 2 rootCheck rootBlock494 rootBlock496)) (@treeBlock_merge 498 2 4 rootCheck rootBlock498 (@treeBlock_merge 500 2 2 rootCheck rootBlock500 rootBlock502))))))) (@treeBlock_merge 504 84 86 rootCheck (@treeBlock_merge 504 42 42 rootCheck (@treeBlock_merge 504 20 22 rootCheck (@treeBlock_merge 504 10 10 rootCheck (@treeBlock_merge 504 4 6 rootCheck (@treeBlock_merge 504 2 2 rootCheck rootBlock504 rootBlock506) (@treeBlock_merge 508 2 4 rootCheck rootBlock508 (@treeBlock_merge 510 2 2 rootCheck rootBlock510 rootBlock512))) (@treeBlock_merge 514 4 6 rootCheck (@treeBlock_merge 514 2 2 rootCheck rootBlock514 rootBlock516) (@treeBlock_merge 518 2 4 rootCheck rootBlock518 (@treeBlock_merge 520 2 2 rootCheck rootBlock520 rootBlock522)))) (@treeBlock_merge 524 10 12 rootCheck (@treeBlock_merge 524 4 6 rootCheck (@treeBlock_merge 524 2 2 rootCheck rootBlock524 rootBlock526) (@treeBlock_merge 528 2 4 rootCheck rootBlock528 (@treeBlock_merge 530 2 2 rootCheck rootBlock530 rootBlock532))) (@treeBlock_merge 534 6 6 rootCheck (@treeBlock_merge 534 2 4 rootCheck rootBlock534 (@treeBlock_merge 536 2 2 rootCheck rootBlock536 rootBlock538)) (@treeBlock_merge 540 2 4 rootCheck rootBlock540 (@treeBlock_merge 542 2 2 rootCheck rootBlock542 rootBlock544))))) (@treeBlock_merge 546 20 22 rootCheck (@treeBlock_merge 546 10 10 rootCheck (@treeBlock_merge 546 4 6 rootCheck (@treeBlock_merge 546 2 2 rootCheck rootBlock546 rootBlock548) (@treeBlock_merge 550 2 4 rootCheck rootBlock550 (@treeBlock_merge 552 2 2 rootCheck rootBlock552 rootBlock554))) (@treeBlock_merge 556 4 6 rootCheck (@treeBlock_merge 556 2 2 rootCheck rootBlock556 rootBlock558) (@treeBlock_merge 560 2 4 rootCheck rootBlock560 (@treeBlock_merge 562 2 2 rootCheck rootBlock562 rootBlock564)))) (@treeBlock_merge 566 10 12 rootCheck (@treeBlock_merge 566 4 6 rootCheck (@treeBlock_merge 566 2 2 rootCheck rootBlock566 rootBlock568) (@treeBlock_merge 570 2 4 rootCheck rootBlock570 (@treeBlock_merge 572 2 2 rootCheck rootBlock572 rootBlock574))) (@treeBlock_merge 576 6 6 rootCheck (@treeBlock_merge 576 2 4 rootCheck rootBlock576 (@treeBlock_merge 578 2 2 rootCheck rootBlock578 rootBlock580)) (@treeBlock_merge 582 2 4 rootCheck rootBlock582 (@treeBlock_merge 584 2 2 rootCheck rootBlock584 rootBlock586)))))) (@treeBlock_merge 588 42 44 rootCheck (@treeBlock_merge 588 20 22 rootCheck (@treeBlock_merge 588 10 10 rootCheck (@treeBlock_merge 588 4 6 rootCheck (@treeBlock_merge 588 2 2 rootCheck rootBlock588 rootBlock590) (@treeBlock_merge 592 2 4 rootCheck rootBlock592 (@treeBlock_merge 594 2 2 rootCheck rootBlock594 rootBlock596))) (@treeBlock_merge 598 4 6 rootCheck (@treeBlock_merge 598 2 2 rootCheck rootBlock598 rootBlock600) (@treeBlock_merge 602 2 4 rootCheck rootBlock602 (@treeBlock_merge 604 2 2 rootCheck rootBlock604 rootBlock606)))) (@treeBlock_merge 608 10 12 rootCheck (@treeBlock_merge 608 4 6 rootCheck (@treeBlock_merge 608 2 2 rootCheck rootBlock608 rootBlock610) (@treeBlock_merge 612 2 4 rootCheck rootBlock612 (@treeBlock_merge 614 2 2 rootCheck rootBlock614 rootBlock616))) (@treeBlock_merge 618 6 6 rootCheck (@treeBlock_merge 618 2 4 rootCheck rootBlock618 (@treeBlock_merge 620 2 2 rootCheck rootBlock620 rootBlock622)) (@treeBlock_merge 624 2 4 rootCheck rootBlock624 (@treeBlock_merge 626 2 2 rootCheck rootBlock626 rootBlock628))))) (@treeBlock_merge 630 22 22 rootCheck (@treeBlock_merge 630 10 12 rootCheck (@treeBlock_merge 630 4 6 rootCheck (@treeBlock_merge 630 2 2 rootCheck rootBlock630 rootBlock632) (@treeBlock_merge 634 2 4 rootCheck rootBlock634 (@treeBlock_merge 636 2 2 rootCheck rootBlock636 rootBlock638))) (@treeBlock_merge 640 6 6 rootCheck (@treeBlock_merge 640 2 4 rootCheck rootBlock640 (@treeBlock_merge 642 2 2 rootCheck rootBlock642 rootBlock644)) (@treeBlock_merge 646 2 4 rootCheck rootBlock646 (@treeBlock_merge 648 2 2 rootCheck rootBlock648 rootBlock650)))) (@treeBlock_merge 652 10 12 rootCheck (@treeBlock_merge 652 4 6 rootCheck (@treeBlock_merge 652 2 2 rootCheck rootBlock652 rootBlock654) (@treeBlock_merge 656 2 4 rootCheck rootBlock656 (@treeBlock_merge 658 2 2 rootCheck rootBlock658 rootBlock660))) (@treeBlock_merge 662 6 6 rootCheck (@treeBlock_merge 662 2 4 rootCheck rootBlock662 (@treeBlock_merge 664 2 2 rootCheck rootBlock664 rootBlock666)) (@treeBlock_merge 668 2 4 rootCheck rootBlock668 (@treeBlock_merge 670 2 2 rootCheck rootBlock670 rootBlock672))))))))) (@treeBlock_merge 674 338 339 rootCheck (@treeBlock_merge 674 168 170 rootCheck (@treeBlock_merge 674 84 84 rootCheck (@treeBlock_merge 674 42 42 rootCheck (@treeBlock_merge 674 20 22 rootCheck (@treeBlock_merge 674 10 10 rootCheck (@treeBlock_merge 674 4 6 rootCheck (@treeBlock_merge 674 2 2 rootCheck rootBlock674 rootBlock676) (@treeBlock_merge 678 2 4 rootCheck rootBlock678 (@treeBlock_merge 680 2 2 rootCheck rootBlock680 rootBlock682))) (@treeBlock_merge 684 4 6 rootCheck (@treeBlock_merge 684 2 2 rootCheck rootBlock684 rootBlock686) (@treeBlock_merge 688 2 4 rootCheck rootBlock688 (@treeBlock_merge 690 2 2 rootCheck rootBlock690 rootBlock692)))) (@treeBlock_merge 694 10 12 rootCheck (@treeBlock_merge 694 4 6 rootCheck (@treeBlock_merge 694 2 2 rootCheck rootBlock694 rootBlock696) (@treeBlock_merge 698 2 4 rootCheck rootBlock698 (@treeBlock_merge 700 2 2 rootCheck rootBlock700 rootBlock702))) (@treeBlock_merge 704 6 6 rootCheck (@treeBlock_merge 704 2 4 rootCheck rootBlock704 (@treeBlock_merge 706 2 2 rootCheck rootBlock706 rootBlock708)) (@treeBlock_merge 710 2 4 rootCheck rootBlock710 (@treeBlock_merge 712 2 2 rootCheck rootBlock712 rootBlock714))))) (@treeBlock_merge 716 20 22 rootCheck (@treeBlock_merge 716 10 10 rootCheck (@treeBlock_merge 716 4 6 rootCheck (@treeBlock_merge 716 2 2 rootCheck rootBlock716 rootBlock718) (@treeBlock_merge 720 2 4 rootCheck rootBlock720 (@treeBlock_merge 722 2 2 rootCheck rootBlock722 rootBlock724))) (@treeBlock_merge 726 4 6 rootCheck (@treeBlock_merge 726 2 2 rootCheck rootBlock726 rootBlock728) (@treeBlock_merge 730 2 4 rootCheck rootBlock730 (@treeBlock_merge 732 2 2 rootCheck rootBlock732 rootBlock734)))) (@treeBlock_merge 736 10 12 rootCheck (@treeBlock_merge 736 4 6 rootCheck (@treeBlock_merge 736 2 2 rootCheck rootBlock736 rootBlock738) (@treeBlock_merge 740 2 4 rootCheck rootBlock740 (@treeBlock_merge 742 2 2 rootCheck rootBlock742 rootBlock744))) (@treeBlock_merge 746 6 6 rootCheck (@treeBlock_merge 746 2 4 rootCheck rootBlock746 (@treeBlock_merge 748 2 2 rootCheck rootBlock748 rootBlock750)) (@treeBlock_merge 752 2 4 rootCheck rootBlock752 (@treeBlock_merge 754 2 2 rootCheck rootBlock754 rootBlock756)))))) (@treeBlock_merge 758 42 42 rootCheck (@treeBlock_merge 758 20 22 rootCheck (@treeBlock_merge 758 10 10 rootCheck (@treeBlock_merge 758 4 6 rootCheck (@treeBlock_merge 758 2 2 rootCheck rootBlock758 rootBlock760) (@treeBlock_merge 762 2 4 rootCheck rootBlock762 (@treeBlock_merge 764 2 2 rootCheck rootBlock764 rootBlock766))) (@treeBlock_merge 768 4 6 rootCheck (@treeBlock_merge 768 2 2 rootCheck rootBlock768 rootBlock770) (@treeBlock_merge 772 2 4 rootCheck rootBlock772 (@treeBlock_merge 774 2 2 rootCheck rootBlock774 rootBlock776)))) (@treeBlock_merge 778 10 12 rootCheck (@treeBlock_merge 778 4 6 rootCheck (@treeBlock_merge 778 2 2 rootCheck rootBlock778 rootBlock780) (@treeBlock_merge 782 2 4 rootCheck rootBlock782 (@treeBlock_merge 784 2 2 rootCheck rootBlock784 rootBlock786))) (@treeBlock_merge 788 6 6 rootCheck (@treeBlock_merge 788 2 4 rootCheck rootBlock788 (@treeBlock_merge 790 2 2 rootCheck rootBlock790 rootBlock792)) (@treeBlock_merge 794 2 4 rootCheck rootBlock794 (@treeBlock_merge 796 2 2 rootCheck rootBlock796 rootBlock798))))) (@treeBlock_merge 800 20 22 rootCheck (@treeBlock_merge 800 10 10 rootCheck (@treeBlock_merge 800 4 6 rootCheck (@treeBlock_merge 800 2 2 rootCheck rootBlock800 rootBlock802) (@treeBlock_merge 804 2 4 rootCheck rootBlock804 (@treeBlock_merge 806 2 2 rootCheck rootBlock806 rootBlock808))) (@treeBlock_merge 810 4 6 rootCheck (@treeBlock_merge 810 2 2 rootCheck rootBlock810 rootBlock812) (@treeBlock_merge 814 2 4 rootCheck rootBlock814 (@treeBlock_merge 816 2 2 rootCheck rootBlock816 rootBlock818)))) (@treeBlock_merge 820 10 12 rootCheck (@treeBlock_merge 820 4 6 rootCheck (@treeBlock_merge 820 2 2 rootCheck rootBlock820 rootBlock822) (@treeBlock_merge 824 2 4 rootCheck rootBlock824 (@treeBlock_merge 826 2 2 rootCheck rootBlock826 rootBlock828))) (@treeBlock_merge 830 6 6 rootCheck (@treeBlock_merge 830 2 4 rootCheck rootBlock830 (@treeBlock_merge 832 2 2 rootCheck rootBlock832 rootBlock834)) (@treeBlock_merge 836 2 4 rootCheck rootBlock836 (@treeBlock_merge 838 2 2 rootCheck rootBlock838 rootBlock840))))))) (@treeBlock_merge 842 84 86 rootCheck (@treeBlock_merge 842 42 42 rootCheck (@treeBlock_merge 842 20 22 rootCheck (@treeBlock_merge 842 10 10 rootCheck (@treeBlock_merge 842 4 6 rootCheck (@treeBlock_merge 842 2 2 rootCheck rootBlock842 rootBlock844) (@treeBlock_merge 846 2 4 rootCheck rootBlock846 (@treeBlock_merge 848 2 2 rootCheck rootBlock848 rootBlock850))) (@treeBlock_merge 852 4 6 rootCheck (@treeBlock_merge 852 2 2 rootCheck rootBlock852 rootBlock854) (@treeBlock_merge 856 2 4 rootCheck rootBlock856 (@treeBlock_merge 858 2 2 rootCheck rootBlock858 rootBlock860)))) (@treeBlock_merge 862 10 12 rootCheck (@treeBlock_merge 862 4 6 rootCheck (@treeBlock_merge 862 2 2 rootCheck rootBlock862 rootBlock864) (@treeBlock_merge 866 2 4 rootCheck rootBlock866 (@treeBlock_merge 868 2 2 rootCheck rootBlock868 rootBlock870))) (@treeBlock_merge 872 6 6 rootCheck (@treeBlock_merge 872 2 4 rootCheck rootBlock872 (@treeBlock_merge 874 2 2 rootCheck rootBlock874 rootBlock876)) (@treeBlock_merge 878 2 4 rootCheck rootBlock878 (@treeBlock_merge 880 2 2 rootCheck rootBlock880 rootBlock882))))) (@treeBlock_merge 884 20 22 rootCheck (@treeBlock_merge 884 10 10 rootCheck (@treeBlock_merge 884 4 6 rootCheck (@treeBlock_merge 884 2 2 rootCheck rootBlock884 rootBlock886) (@treeBlock_merge 888 2 4 rootCheck rootBlock888 (@treeBlock_merge 890 2 2 rootCheck rootBlock890 rootBlock892))) (@treeBlock_merge 894 4 6 rootCheck (@treeBlock_merge 894 2 2 rootCheck rootBlock894 rootBlock896) (@treeBlock_merge 898 2 4 rootCheck rootBlock898 (@treeBlock_merge 900 2 2 rootCheck rootBlock900 rootBlock902)))) (@treeBlock_merge 904 10 12 rootCheck (@treeBlock_merge 904 4 6 rootCheck (@treeBlock_merge 904 2 2 rootCheck rootBlock904 rootBlock906) (@treeBlock_merge 908 2 4 rootCheck rootBlock908 (@treeBlock_merge 910 2 2 rootCheck rootBlock910 rootBlock912))) (@treeBlock_merge 914 6 6 rootCheck (@treeBlock_merge 914 2 4 rootCheck rootBlock914 (@treeBlock_merge 916 2 2 rootCheck rootBlock916 rootBlock918)) (@treeBlock_merge 920 2 4 rootCheck rootBlock920 (@treeBlock_merge 922 2 2 rootCheck rootBlock922 rootBlock924)))))) (@treeBlock_merge 926 42 44 rootCheck (@treeBlock_merge 926 20 22 rootCheck (@treeBlock_merge 926 10 10 rootCheck (@treeBlock_merge 926 4 6 rootCheck (@treeBlock_merge 926 2 2 rootCheck rootBlock926 rootBlock928) (@treeBlock_merge 930 2 4 rootCheck rootBlock930 (@treeBlock_merge 932 2 2 rootCheck rootBlock932 rootBlock934))) (@treeBlock_merge 936 4 6 rootCheck (@treeBlock_merge 936 2 2 rootCheck rootBlock936 rootBlock938) (@treeBlock_merge 940 2 4 rootCheck rootBlock940 (@treeBlock_merge 942 2 2 rootCheck rootBlock942 rootBlock944)))) (@treeBlock_merge 946 10 12 rootCheck (@treeBlock_merge 946 4 6 rootCheck (@treeBlock_merge 946 2 2 rootCheck rootBlock946 rootBlock948) (@treeBlock_merge 950 2 4 rootCheck rootBlock950 (@treeBlock_merge 952 2 2 rootCheck rootBlock952 rootBlock954))) (@treeBlock_merge 956 6 6 rootCheck (@treeBlock_merge 956 2 4 rootCheck rootBlock956 (@treeBlock_merge 958 2 2 rootCheck rootBlock958 rootBlock960)) (@treeBlock_merge 962 2 4 rootCheck rootBlock962 (@treeBlock_merge 964 2 2 rootCheck rootBlock964 rootBlock966))))) (@treeBlock_merge 968 22 22 rootCheck (@treeBlock_merge 968 10 12 rootCheck (@treeBlock_merge 968 4 6 rootCheck (@treeBlock_merge 968 2 2 rootCheck rootBlock968 rootBlock970) (@treeBlock_merge 972 2 4 rootCheck rootBlock972 (@treeBlock_merge 974 2 2 rootCheck rootBlock974 rootBlock976))) (@treeBlock_merge 978 6 6 rootCheck (@treeBlock_merge 978 2 4 rootCheck rootBlock978 (@treeBlock_merge 980 2 2 rootCheck rootBlock980 rootBlock982)) (@treeBlock_merge 984 2 4 rootCheck rootBlock984 (@treeBlock_merge 986 2 2 rootCheck rootBlock986 rootBlock988)))) (@treeBlock_merge 990 10 12 rootCheck (@treeBlock_merge 990 4 6 rootCheck (@treeBlock_merge 990 2 2 rootCheck rootBlock990 rootBlock992) (@treeBlock_merge 994 2 4 rootCheck rootBlock994 (@treeBlock_merge 996 2 2 rootCheck rootBlock996 rootBlock998))) (@treeBlock_merge 1000 6 6 rootCheck (@treeBlock_merge 1000 2 4 rootCheck rootBlock1000 (@treeBlock_merge 1002 2 2 rootCheck rootBlock1002 rootBlock1004)) (@treeBlock_merge 1006 2 4 rootCheck rootBlock1006 (@treeBlock_merge 1008 2 2 rootCheck rootBlock1008 rootBlock1010)))))))) (@treeBlock_merge 1012 168 171 rootCheck (@treeBlock_merge 1012 84 84 rootCheck (@treeBlock_merge 1012 42 42 rootCheck (@treeBlock_merge 1012 20 22 rootCheck (@treeBlock_merge 1012 10 10 rootCheck (@treeBlock_merge 1012 4 6 rootCheck (@treeBlock_merge 1012 2 2 rootCheck rootBlock1012 rootBlock1014) (@treeBlock_merge 1016 2 4 rootCheck rootBlock1016 (@treeBlock_merge 1018 2 2 rootCheck rootBlock1018 rootBlock1020))) (@treeBlock_merge 1022 4 6 rootCheck (@treeBlock_merge 1022 2 2 rootCheck rootBlock1022 rootBlock1024) (@treeBlock_merge 1026 2 4 rootCheck rootBlock1026 (@treeBlock_merge 1028 2 2 rootCheck rootBlock1028 rootBlock1030)))) (@treeBlock_merge 1032 10 12 rootCheck (@treeBlock_merge 1032 4 6 rootCheck (@treeBlock_merge 1032 2 2 rootCheck rootBlock1032 rootBlock1034) (@treeBlock_merge 1036 2 4 rootCheck rootBlock1036 (@treeBlock_merge 1038 2 2 rootCheck rootBlock1038 rootBlock1040))) (@treeBlock_merge 1042 6 6 rootCheck (@treeBlock_merge 1042 2 4 rootCheck rootBlock1042 (@treeBlock_merge 1044 2 2 rootCheck rootBlock1044 rootBlock1046)) (@treeBlock_merge 1048 2 4 rootCheck rootBlock1048 (@treeBlock_merge 1050 2 2 rootCheck rootBlock1050 rootBlock1052))))) (@treeBlock_merge 1054 20 22 rootCheck (@treeBlock_merge 1054 10 10 rootCheck (@treeBlock_merge 1054 4 6 rootCheck (@treeBlock_merge 1054 2 2 rootCheck rootBlock1054 rootBlock1056) (@treeBlock_merge 1058 2 4 rootCheck rootBlock1058 (@treeBlock_merge 1060 2 2 rootCheck rootBlock1060 rootBlock1062))) (@treeBlock_merge 1064 4 6 rootCheck (@treeBlock_merge 1064 2 2 rootCheck rootBlock1064 rootBlock1066) (@treeBlock_merge 1068 2 4 rootCheck rootBlock1068 (@treeBlock_merge 1070 2 2 rootCheck rootBlock1070 rootBlock1072)))) (@treeBlock_merge 1074 10 12 rootCheck (@treeBlock_merge 1074 4 6 rootCheck (@treeBlock_merge 1074 2 2 rootCheck rootBlock1074 rootBlock1076) (@treeBlock_merge 1078 2 4 rootCheck rootBlock1078 (@treeBlock_merge 1080 2 2 rootCheck rootBlock1080 rootBlock1082))) (@treeBlock_merge 1084 6 6 rootCheck (@treeBlock_merge 1084 2 4 rootCheck rootBlock1084 (@treeBlock_merge 1086 2 2 rootCheck rootBlock1086 rootBlock1088)) (@treeBlock_merge 1090 2 4 rootCheck rootBlock1090 (@treeBlock_merge 1092 2 2 rootCheck rootBlock1092 rootBlock1094)))))) (@treeBlock_merge 1096 42 42 rootCheck (@treeBlock_merge 1096 20 22 rootCheck (@treeBlock_merge 1096 10 10 rootCheck (@treeBlock_merge 1096 4 6 rootCheck (@treeBlock_merge 1096 2 2 rootCheck rootBlock1096 rootBlock1098) (@treeBlock_merge 1100 2 4 rootCheck rootBlock1100 (@treeBlock_merge 1102 2 2 rootCheck rootBlock1102 rootBlock1104))) (@treeBlock_merge 1106 4 6 rootCheck (@treeBlock_merge 1106 2 2 rootCheck rootBlock1106 rootBlock1108) (@treeBlock_merge 1110 2 4 rootCheck rootBlock1110 (@treeBlock_merge 1112 2 2 rootCheck rootBlock1112 rootBlock1114)))) (@treeBlock_merge 1116 10 12 rootCheck (@treeBlock_merge 1116 4 6 rootCheck (@treeBlock_merge 1116 2 2 rootCheck rootBlock1116 rootBlock1118) (@treeBlock_merge 1120 2 4 rootCheck rootBlock1120 (@treeBlock_merge 1122 2 2 rootCheck rootBlock1122 rootBlock1124))) (@treeBlock_merge 1126 6 6 rootCheck (@treeBlock_merge 1126 2 4 rootCheck rootBlock1126 (@treeBlock_merge 1128 2 2 rootCheck rootBlock1128 rootBlock1130)) (@treeBlock_merge 1132 2 4 rootCheck rootBlock1132 (@treeBlock_merge 1134 2 2 rootCheck rootBlock1134 rootBlock1136))))) (@treeBlock_merge 1138 20 22 rootCheck (@treeBlock_merge 1138 10 10 rootCheck (@treeBlock_merge 1138 4 6 rootCheck (@treeBlock_merge 1138 2 2 rootCheck rootBlock1138 rootBlock1140) (@treeBlock_merge 1142 2 4 rootCheck rootBlock1142 (@treeBlock_merge 1144 2 2 rootCheck rootBlock1144 rootBlock1146))) (@treeBlock_merge 1148 4 6 rootCheck (@treeBlock_merge 1148 2 2 rootCheck rootBlock1148 rootBlock1150) (@treeBlock_merge 1152 2 4 rootCheck rootBlock1152 (@treeBlock_merge 1154 2 2 rootCheck rootBlock1154 rootBlock1156)))) (@treeBlock_merge 1158 10 12 rootCheck (@treeBlock_merge 1158 4 6 rootCheck (@treeBlock_merge 1158 2 2 rootCheck rootBlock1158 rootBlock1160) (@treeBlock_merge 1162 2 4 rootCheck rootBlock1162 (@treeBlock_merge 1164 2 2 rootCheck rootBlock1164 rootBlock1166))) (@treeBlock_merge 1168 6 6 rootCheck (@treeBlock_merge 1168 2 4 rootCheck rootBlock1168 (@treeBlock_merge 1170 2 2 rootCheck rootBlock1170 rootBlock1172)) (@treeBlock_merge 1174 2 4 rootCheck rootBlock1174 (@treeBlock_merge 1176 2 2 rootCheck rootBlock1176 rootBlock1178))))))) (@treeBlock_merge 1180 84 87 rootCheck (@treeBlock_merge 1180 42 42 rootCheck (@treeBlock_merge 1180 20 22 rootCheck (@treeBlock_merge 1180 10 10 rootCheck (@treeBlock_merge 1180 4 6 rootCheck (@treeBlock_merge 1180 2 2 rootCheck rootBlock1180 rootBlock1182) (@treeBlock_merge 1184 2 4 rootCheck rootBlock1184 (@treeBlock_merge 1186 2 2 rootCheck rootBlock1186 rootBlock1188))) (@treeBlock_merge 1190 4 6 rootCheck (@treeBlock_merge 1190 2 2 rootCheck rootBlock1190 rootBlock1192) (@treeBlock_merge 1194 2 4 rootCheck rootBlock1194 (@treeBlock_merge 1196 2 2 rootCheck rootBlock1196 rootBlock1198)))) (@treeBlock_merge 1200 10 12 rootCheck (@treeBlock_merge 1200 4 6 rootCheck (@treeBlock_merge 1200 2 2 rootCheck rootBlock1200 rootBlock1202) (@treeBlock_merge 1204 2 4 rootCheck rootBlock1204 (@treeBlock_merge 1206 2 2 rootCheck rootBlock1206 rootBlock1208))) (@treeBlock_merge 1210 6 6 rootCheck (@treeBlock_merge 1210 2 4 rootCheck rootBlock1210 (@treeBlock_merge 1212 2 2 rootCheck rootBlock1212 rootBlock1214)) (@treeBlock_merge 1216 2 4 rootCheck rootBlock1216 (@treeBlock_merge 1218 2 2 rootCheck rootBlock1218 rootBlock1220))))) (@treeBlock_merge 1222 20 22 rootCheck (@treeBlock_merge 1222 10 10 rootCheck (@treeBlock_merge 1222 4 6 rootCheck (@treeBlock_merge 1222 2 2 rootCheck rootBlock1222 rootBlock1224) (@treeBlock_merge 1226 2 4 rootCheck rootBlock1226 (@treeBlock_merge 1228 2 2 rootCheck rootBlock1228 rootBlock1230))) (@treeBlock_merge 1232 4 6 rootCheck (@treeBlock_merge 1232 2 2 rootCheck rootBlock1232 rootBlock1234) (@treeBlock_merge 1236 2 4 rootCheck rootBlock1236 (@treeBlock_merge 1238 2 2 rootCheck rootBlock1238 rootBlock1240)))) (@treeBlock_merge 1242 10 12 rootCheck (@treeBlock_merge 1242 4 6 rootCheck (@treeBlock_merge 1242 2 2 rootCheck rootBlock1242 rootBlock1244) (@treeBlock_merge 1246 2 4 rootCheck rootBlock1246 (@treeBlock_merge 1248 2 2 rootCheck rootBlock1248 rootBlock1250))) (@treeBlock_merge 1252 6 6 rootCheck (@treeBlock_merge 1252 2 4 rootCheck rootBlock1252 (@treeBlock_merge 1254 2 2 rootCheck rootBlock1254 rootBlock1256)) (@treeBlock_merge 1258 2 4 rootCheck rootBlock1258 (@treeBlock_merge 1260 2 2 rootCheck rootBlock1260 rootBlock1262)))))) (@treeBlock_merge 1264 42 45 rootCheck (@treeBlock_merge 1264 20 22 rootCheck (@treeBlock_merge 1264 10 10 rootCheck (@treeBlock_merge 1264 4 6 rootCheck (@treeBlock_merge 1264 2 2 rootCheck rootBlock1264 rootBlock1266) (@treeBlock_merge 1268 2 4 rootCheck rootBlock1268 (@treeBlock_merge 1270 2 2 rootCheck rootBlock1270 rootBlock1272))) (@treeBlock_merge 1274 4 6 rootCheck (@treeBlock_merge 1274 2 2 rootCheck rootBlock1274 rootBlock1276) (@treeBlock_merge 1278 2 4 rootCheck rootBlock1278 (@treeBlock_merge 1280 2 2 rootCheck rootBlock1280 rootBlock1282)))) (@treeBlock_merge 1284 10 12 rootCheck (@treeBlock_merge 1284 4 6 rootCheck (@treeBlock_merge 1284 2 2 rootCheck rootBlock1284 rootBlock1286) (@treeBlock_merge 1288 2 4 rootCheck rootBlock1288 (@treeBlock_merge 1290 2 2 rootCheck rootBlock1290 rootBlock1292))) (@treeBlock_merge 1294 6 6 rootCheck (@treeBlock_merge 1294 2 4 rootCheck rootBlock1294 (@treeBlock_merge 1296 2 2 rootCheck rootBlock1296 rootBlock1298)) (@treeBlock_merge 1300 2 4 rootCheck rootBlock1300 (@treeBlock_merge 1302 2 2 rootCheck rootBlock1302 rootBlock1304))))) (@treeBlock_merge 1306 22 23 rootCheck (@treeBlock_merge 1306 10 12 rootCheck (@treeBlock_merge 1306 4 6 rootCheck (@treeBlock_merge 1306 2 2 rootCheck rootBlock1306 rootBlock1308) (@treeBlock_merge 1310 2 4 rootCheck rootBlock1310 (@treeBlock_merge 1312 2 2 rootCheck rootBlock1312 rootBlock1314))) (@treeBlock_merge 1316 6 6 rootCheck (@treeBlock_merge 1316 2 4 rootCheck rootBlock1316 (@treeBlock_merge 1318 2 2 rootCheck rootBlock1318 rootBlock1320)) (@treeBlock_merge 1322 2 4 rootCheck rootBlock1322 (@treeBlock_merge 1324 2 2 rootCheck rootBlock1324 rootBlock1326)))) (@treeBlock_merge 1328 10 13 rootCheck (@treeBlock_merge 1328 4 6 rootCheck (@treeBlock_merge 1328 2 2 rootCheck rootBlock1328 rootBlock1330) (@treeBlock_merge 1332 2 4 rootCheck rootBlock1332 (@treeBlock_merge 1334 2 2 rootCheck rootBlock1334 rootBlock1336))) (@treeBlock_merge 1338 6 7 rootCheck (@treeBlock_merge 1338 2 4 rootCheck rootBlock1338 (@treeBlock_merge 1340 2 2 rootCheck rootBlock1340 rootBlock1342)) (@treeBlock_merge 1344 2 5 rootCheck rootBlock1344 (@treeBlock_merge 1346 2 3 rootCheck rootBlock1346 (@treeBlock_merge 1348 2 1 rootCheck rootBlock1348 rootBlock1350)))))))))))
def rootKnown : Known rootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b1Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBound : Lower rootMask rootStock rootGoal 10 := by
  apply lowerDag _ _ _ _ rootAutos _ _ _ rootKnown _ rootRoots rootBlocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold rootStock; decide +kernel
  · decide +kernel
  · simp only [rootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl <;> decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def valueFunction (x : Fin 6 → Bool) := (17215267827391971520 : Nat).testBit (tableIndex x)
def valueCircuit : Circuit := ⟨[⟨.or,[2,4]⟩,⟨.and,[1,6]⟩,⟨.and,[0,5]⟩,⟨.or,[7,8]⟩,⟨.or,[2,3]⟩,⟨.and,[9,10]⟩,⟨.or,[1,2]⟩,⟨.and,[4,12]⟩,⟨.and,[0,13]⟩,⟨.or,[11,14]⟩],15⟩
def valueRow (bit0 bit1 bit2 bit3 bit4 bit5 : Bool) : Fin 6 → Bool := ![bit0,bit1,bit2,bit3,bit4,bit5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem valueTable : ∀ bit0 bit1 bit2 bit3 bit4 bit5, valueCircuit.eval (List.ofFn (valueRow bit0 bit1 bit2 bit3 bit4 bit5)) = valueFunction (valueRow bit0 bit1 bit2 bit3 bit4 bit5) := by
  decide +kernel

theorem valueUpper : HasCircuitSize 6 valueFunction 10 := by
  refine ⟨valueCircuit,?_,by decide,?_⟩
  · simp [FanInTwo,valueCircuit]
  · intro x
    have hx : x = valueRow (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ valueTable (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem valueLower (t : Nat) (h : HasCircuitSize 6 valueFunction t) : 10 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec 64 := 17215267827391971520
  have hb : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rootBound
  exact hcsLower (n:=6) raw goal 10 valueFunction (by decide +kernel) (by decide +kernel) hb t h

end PEqualNP.Outside.V_meta_76943__k10

theorem PEqualNP.Outside.V_meta_76943__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827391971520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267827391971520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_76943__k10.valueUpper,PEqualNP.Outside.V_meta_76943__k10.valueLower⟩
