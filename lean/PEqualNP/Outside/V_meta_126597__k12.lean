import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126597__k12_aux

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

theorem dagMask64Bit (i : Nat) : (fullMask 64).testBit i = decide (i < 64) := by
  rw [fullMask, Nat.testBit_two_pow_sub_one]

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 64) ||| (tail <<< 64)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 64)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (64*a)) ||| (if right then 0 else 1 <<< (64*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 64 && Nat.blt n 64 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 64) :
    (dagPackWords ws).testBit (64*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords ws <<< 64)).testBit (64*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [dagMask64Bit, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64*i.succ+row := by omega
      have offset : 64*i.succ+row-64 = 64*i+row := by omega
      have past : ¬ 64*i.succ+row < 64 := by omega
      simp [crossed, offset, dagMask64Bit, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (64*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 64)).testBit (64*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 64 ≤ 64*i.succ := by omega
      have offset : 64*i.succ-64 = 64*i := by omega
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
  have omitted : (dagOmitted a b left right).testBit (64*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (64*j)).testBit (64*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 64*j ≠ 64*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (64*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 64) :
      ((signal >>> j) &&& marks).testBit (64*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (64*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (64*i)) = false at h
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

abbrev GuidedState := Nat × List Nat × List (Nat × Nat × Nat)
abbrev GuidedBounds := List (Nat × List Nat × Nat × Nat)
abbrev GuidedLinks := Nat → Nat → Option (Nat × Nat)
abbrev GuidedChart := Option ({ rows : List Nat // rows.length = 24 })

def dagLookupFast (index data iw sb tb db kb trials : Nat) : GuidedLinks := fun i token =>
  dagForceWord (unpack index iw i) (fun entry =>
    dagForceWord (entry >>> sb) (fun start =>
      let size := unpack entry sb 0
      let width := tb + db + kb
      (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
        (fun _ next lo hi =>
          if Nat.blt lo hi then
            dagForceWord ((lo+hi)/2) (fun mid =>
              dagForceWord (unpack data width mid) (fun word =>
                dagForceWord (unpack word tb 0) (fun key =>
                  if Nat.beq token key then some (unpack (word >>> tb) db 0, word >>> (tb+db))
                  else if Nat.blt token key then next lo mid else next (mid+1) hi)))
          else none) trials) start (start+size)))

def dagGateSlot (token : Nat) : Nat :=
  let a := token / (12*64)
  let b := token / 12 % 64
  let op := token / 4 % 3
  4*b*(b-1) + 2*b + 8*a + (if Nat.beq op 2 then 0 else 4*op) + token % 4

def dagUnpackGuides (isolated falls both iw fw : Nat) (links : GuidedLinks) : GuidedLinks := fun i token =>
  match links i (if Nat.beq i 0 then token else dagGateSlot token) with
  | some (idx, 1) => some (unpack isolated 28 idx, 1)
  | some (idx, 2) => some (unpack falls 24 idx, 2)
  | some (idx, 3) =>
    let c := unpack both (iw + fw) idx
    some (unpack isolated 28 (unpack c iw 0) ||| (unpack falls 24 (c >>> iw) <<< 28), 3)
  | other => other

def dagSignAt (w p n : Nat) (sign : Bool) : Prop :=
  w.testBit p = sign ∧ w.testBit n = !sign

theorem dagBinPositive {a b p n : Nat} {d : Bool} (h : dagSignAt (binWord d a b) p n true) :
    dagSignAt a p n true ∨ dagSignAt b p n true := by
  cases d
  · by_cases ha : a.testBit n = false
    · exact Or.inl (and_cu a b p n h.1 h.2 (by simp [ha]))
    · exact Or.inr (and_cv a b p n h.1 h.2 (by cases e : a.testBit n <;> simp_all))
  · by_cases ha : a.testBit p = true
    · exact Or.inl (or_cu a b p n h.1 h.2 ha)
    · exact Or.inr (or_cv a b p n h.1 h.2 (by cases e : a.testBit p <;> simp_all))

theorem dagBinSigned {a b p n : Nat} {d sign : Bool} (h : dagSignAt (binWord d a b) p n sign) :
    dagSignAt a p n sign ∨ dagSignAt b p n sign := by
  cases sign
  · have swapped : dagSignAt (binWord d a b) n p true := ⟨h.2, h.1⟩
    rcases dagBinPositive swapped with ha | hb
    · exact Or.inl ⟨ha.2, ha.1⟩
    · exact Or.inr ⟨hb.2, hb.1⟩
  · exact dagBinPositive h

theorem dagNotSigned {mask a p n : Nat} {sign : Bool}
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (h : dagSignAt (mask ^^^ a) p n sign) : dagSignAt a p n (!sign) := by
  cases sign <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    simp_all [dagSignAt, Nat.testBit_xor]

theorem dagReadOnce {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, ∀ p n,
      mask.testBit p = true → mask.testBit n = true →
      goal.testBit p = true → goal.testBit n = false →
      ∃ w ∈ S, dagSignAt w p n (sign w) := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    exact ⟨fun _ => true, fun p n _ _ hp hn => ⟨goal, by simp, hp, hn⟩⟩
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,hf,tail⟩ | ⟨U,a,b,d,rfl,_,_,ab,hf,tail⟩
    · let z := mask ^^^ a
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem h)
      have size := (liveWordSize tail).2
      change (insert z U).card + u ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noA : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem noA] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + u = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a then !sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · exact ⟨a, Finset.mem_insert_self .., by simpa using dagNotSigned mp mn hit⟩
      · exact ⟨w, Finset.mem_insert_of_mem other, by
          simpa [show w ≠ a from fun h => noA (h ▸ other)] using hit⟩
    · let z := binWord d a b
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have size := (liveWordSize tail).2
      change (insert z U).card + t ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noB : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have noA : a ∉ insert b U := by
        intro h
        rw [Finset.insert_eq_of_mem h, Finset.card_insert_of_notMem noB] at tight
        omega
      rw [Finset.card_insert_of_notMem noA, Finset.card_insert_of_notMem noB] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + t = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a ∨ w = b then sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · rcases dagBinSigned hit with ha | hb
        · exact ⟨a, Finset.mem_insert_self .., by simpa using ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using hb⟩
      · have na : w ≠ a := fun h => noA (Finset.mem_insert_of_mem (h ▸ other))
        have nb : w ≠ b := fun h => noB (h ▸ other)
        exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other), by simpa [na, nb] using hit⟩

def dagRises (w p n : Nat) : Bool := !w.testBit p || w.testBit n

theorem dagRisesSpec {w p n : Nat} : dagRises w p n = true ↔ (w.testBit p = true → w.testBit n = true) := by
  cases e : w.testBit p <;> simp [dagRises, e]

theorem dagBinRises {a b p n : Nat} {d : Bool} (ha : dagRises a p n = true)
    (hb : dagRises b p n = true) : dagRises (binWord d a b) p n = true := by
  apply dagRisesSpec.mpr
  cases d
  · simp only [binWord, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨dagRisesSpec.mp ha h.1, dagRisesSpec.mp hb h.2⟩
  · simp only [binWord, ite_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (dagRisesSpec.mp ha h)) (fun h => Or.inr (dagRisesSpec.mp hb h))

theorem dagOneNotChain {mask goal p n q m k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (one : t ≤ 1)
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (mq : mask.testBit q = true) (mm : mask.testBit m = true)
    (hp : goal.testBit p = true) (hn : goal.testBit n = false)
    (hq : goal.testBit q = true) (hm : goal.testBit m = false)
    (rise : ∀ w ∈ S, dagRises w p n = true ∧ dagRises w n q = true ∧ dagRises w q m = true) : False := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    have h := (rise goal (by simp)).1
    simp [dagRises, hp, hn] at h
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,_,tail⟩ | ⟨U,a,b,d,rfl,_,_,_,_,tail⟩
    · have eq : u = 0 := by omega
      subst u
      have fall (i j : Nat) (hi : goal.testBit i = true) (hj : goal.testBit j = false)
          (other : ∀ w ∈ U, dagRises w i j = true) :
          dagSignAt (mask ^^^ a) i j true := by
        obtain ⟨w, mem, hi', hj'⟩ := liveDirected tail hi hj
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact ⟨hi', hj'⟩
        · have e := other w mem
          simp [dagRises, hi', hj'] at e
      have f₁ := dagNotSigned (sign := true) mp mn (fall p n hp hn (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).1))
      have f₂ := dagNotSigned (sign := true) mq mm (fall q m hq hm (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).2.2))
      have e := (rise a (Finset.mem_insert_self ..)).2.1
      have an : a.testBit n = true := f₁.2
      have aq : a.testBit q = false := f₂.1
      simp [dagRises, an, aq] at e
    · apply ih tail one
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl | other
      · have ha := rise a (Finset.mem_insert_self ..)
        have hb := rise b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        exact ⟨dagBinRises ha.1 hb.1, dagBinRises ha.2.1 hb.2.1, dagBinRises ha.2.2 hb.2.2⟩
      · exact rise w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other))

def dagRowsOK (mask goal p n q m : Nat) : Bool :=
  (mask.testBit p && mask.testBit n && mask.testBit q && mask.testBit m) &&
    (goal.testBit p && (goal.testBit n == false) && goal.testBit q && (goal.testBit m == false))

def dagIsolated (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))

def dagChain (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)

theorem dagIsolatedSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (noShare : t ≠ 0 → ws.toFinset.card + t = k + 1) :
    dagIsolated mask goal code ws = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  change (dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,
    ⟨⟨⟨wp,wn⟩,wq⟩,wm⟩⟩,same⟩ := checked
  have eqs (v : Nat) (hv : v ∈ ws.toFinset) (ne : v ≠ w) :
      v.testBit p = v.testBit n ∧ v.testBit q = v.testBit m := by
    have h := List.all_eq_true.mp same v (List.mem_toFinset.mp hv)
    simpa [ne] using h
  have posNot : t ≠ 0 := by
    intro zero
    subst t
    obtain ⟨v,hv,vq,vm⟩ := liveDirected live hq hm
    by_cases h : v = w
    · rw [h, wq] at vq
      contradiction
    · have e := (eqs v hv h).2
      simp [vq, vm] at e
  obtain ⟨sign, choose⟩ := dagReadOnce live (noShare posNot)
  obtain ⟨a,ha,sa⟩ := choose p n mp mn hp hn
  obtain ⟨b,hb,sb⟩ := choose q m mq mm hq hm
  have wa : a = w := by
    by_contra ne
    have e := (eqs a ha ne).1
    cases h : sign a <;> simp [dagSignAt, h, e] at sa
  have wb : b = w := by
    by_contra ne
    have e := (eqs b hb ne).2
    cases h : sign b <;> simp [dagSignAt, h, e] at sb
  rw [wa] at sa
  rw [wb] at sb
  have clash := sa.1.trans sb.1.symm
  simp [wp,wq] at clash

theorem dagChainSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (checked : dagChain mask goal code ws = true) : ¬ t ≤ 1 := by
  intro one
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  change (dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,rise⟩ := checked
  apply dagOneNotChain live one mp mn mq mm hp hn hq hm
  intro w mem
  obtain ⟨⟨a,b⟩,c⟩ := by simpa only [Bool.and_eq_true] using
    (List.all_eq_true.mp rise w (List.mem_toFinset.mp mem))
  exact ⟨a,b,c⟩

def dagSignCloses (mask goal kind code : Nat) (state : GuidedState) : Bool :=
  let fuel := state.1
  let ws := state.2.1
  if Nat.beq kind 1 then (ws.length == fuel) && dagIsolated mask goal code ws
  else if Nat.beq kind 2 then (ws.length == fuel) && dagChain mask goal code ws
  else if Nat.beq kind 3 then (ws.length + 1 == fuel) && dagChain mask goal (code >>> 28) ws &&
    dagIsolated mask goal (unpack code 28 0) ws
  else false

theorem dagSignClosesSound {mask goal kind code : Nat} {state : GuidedState}
    (viable : WordViable mask goal state) : dagSignCloses mask goal kind code state = false := by
  obtain ⟨fuel,ws,path⟩ := state
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at live
  have size := (liveWordSize live).2
  have card := List.toFinset_card_of_nodup nd
  rw [card] at size
  change k ≤ fuel at cap
  apply Bool.eq_false_iff.mpr
  intro checked
  simp only [dagSignCloses] at checked
  split at checked
  · obtain ⟨width, isolated⟩ := Bool.and_eq_true_iff.mp checked
    have wide := beq_iff_eq.mp width
    have sound := dagIsolatedSound (code := code) live (fun pos => by rw [card]; omega)
    rw [sound] at isolated
    contradiction
  · split at checked
    · obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp checked
      have wide := beq_iff_eq.mp width
      exact dagChainSound live chain (by omega)
    · split at checked
      · obtain ⟨w, isolated⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp w
        have wide := beq_iff_eq.mp width
        have two := dagChainSound live chain
        have sound := dagIsolatedSound (code := unpack code 28 0) live (fun _ => by rw [card]; omega)
        rw [sound] at isolated
        contradiction
      · contradiction

def dagActualLinks (entries : GuidedLinks) : GuidedLinks := fun i token =>
  match entries i token with
  | some (dst, 0) => some (dst, 0)
  | _ => none

def dagUsedBounds (bounds : GuidedBounds) (bits : Nat) : GuidedBounds :=
  List.rec (motive := fun _ => Nat → GuidedBounds) (fun _ => [])
    (fun b _ next bits => if Nat.beq (bits &&& 1) 0 then next (bits >>> 1)
                          else b :: next (bits >>> 1)) bounds bits

theorem dagUsedBoundsSub (bounds : GuidedBounds) (bits : Nat) : dagUsedBounds bounds bits ⊆ bounds := by
  induction bounds generalizing bits with
  | nil => simp [dagUsedBounds]
  | cons b tail ih =>
    intro x h
    change x ∈ (if Nat.beq (bits &&& 1) 0 then dagUsedBounds tail (bits >>> 1)
                else b :: dagUsedBounds tail (bits >>> 1)) at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem dagUsedBoundsSound {mask goal bits : Nat} {bounds : GuidedBounds} {state : GuidedState}
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask goal state) :
    dagKnownCloses goal (dagUsedBounds bounds bits) state = false := by
  rw [dagKnownClosesEq]
  exact knownClosesSound (fun b h => known b (dagUsedBoundsSub bounds bits h))
    (fun b h => submasks b (dagUsedBoundsSub bounds bits h)) viable

def dagGuidedRef (mask goal count : Nat) (states : Nat → Option GuidedState)
    (entries : GuidedLinks) (i token : Nat) (state : GuidedState) : Bool :=
  match entries i token with
  | some (dst, 0) => dagRef count states #[] (fun _ _ => some (dst, 0)) i token state
  | some (code, kind) => dagForceWord code (fun concrete => dagSignCloses mask goal kind concrete state)
  | _ => false

theorem dagGuidedLink {mask goal count i token : Nat}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {state : GuidedState}
    (viable : WordViable mask goal state)
    (ok : dagGuidedRef mask goal count states entries i token state = true) :
    dagRef count states #[] (dagActualLinks entries) i token state = true := by
  cases e : entries i token with
  | none => simp [dagGuidedRef, e] at ok
  | some entry =>
    obtain ⟨code, kind⟩ := entry
    cases kind with
    | zero => simpa [dagGuidedRef, dagRef, dagActualLinks, e] using ok
    | succ kind => simp [dagGuidedRef, e, dagForceWordEq, dagSignClosesSound viable] at ok

def dagForceHistory (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun step _ next k =>
      dagForceWord step.1 (fun z => dagForceWord step.2.1 (fun x => dagForceWord step.2.2 (fun y =>
        next (fun tail => k ((z,x,y)::tail)))))) history) use

theorem dagForceHistoryEq (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : dagForceHistory history use = use history := by
  induction history generalizing use with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨z,x,y⟩ := step
    change dagForceWord z (fun a => dagForceWord x (fun b => dagForceWord y (fun c =>
      dagForceHistory tail (fun rest => use ((a,b,c)::rest))))) = _
    simp only [dagForceWordEq, ih]

def dagGuidedNode (mask goal count : Nat) (chart : GuidedChart) (bounds : GuidedBounds)
    (states : Nat → Option GuidedState) (entries : GuidedLinks) (active : Nat → Nat)
    (sample : Nat × Nat) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagForceHistory history (fun recipes =>
        dagStateOK mask forced && dagCheckChildren mask goal chart (dagKnownCloses goal (dagUsedBounds bounds (active i)))
          (dagGuidedRef mask goal count states entries (i+1)) (fuel, forced, recipes) sample (tags i)))

theorem dagGuidedAll {mask goal width count : Nat} {chart : GuidedChart} {bounds : GuidedBounds}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (verified : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining,words,history⟩
    let s : GuidedState := (remaining,words,history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagGuidedNode mask goal count chart bounds states entries active sample tags i = true at checked
    simp only [dagGuidedNode, stateEq, dagForceWordsEq, dagForceHistoryEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := checked.2
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases wordProgress scanned.1.1 viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using scanned.1.2
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have accepted := dagChildAt checked.2 ha legal eval goalMask cv nd
      (dagLocalOpen goalMask chartOK cv (dagUsedBoundsSound known submasks cv))
    have r := dagGuidedLink cv accepted
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ := dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerGuided {mask goal width fuel count : Nat} {stock : List Nat} {chart : GuidedChart}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat}
    {sample : Nat × Nat} {tags : Nat → List (Nat × Nat)}
    {bounds : GuidedBounds} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count states #[] (dagActualLinks entries) 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd,k,t,fits,still⟩
  have closed : dagKnownCloses goal bounds state = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks v
  have openRoot := dagLocalOpen goalMask chartOK v closed
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count states #[] (dagActualLinks entries) 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact dagGuidedAll maskBounds goalMask chartOK known submasks nodeCheck fuel i s hi restore cap k t fits plan

theorem dagCutsSubset {mask : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => mask &&& b.1 == b.1) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0x0aa0ff88a0a08888

def s0Mask : Nat := 0x8000000080000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 1, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [15935]

def s0Cuts : GuidedBounds := []
def s0Chart : GuidedChart := none
def s0Sample : Nat × Nat := (0x7e1f, 1)
def s0RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s0Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s0RawLinks
def s0Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s0Tags := dagTraceTags s0Mask 1 (dagTagBases s0StockWords 0x0 0x1 1) 0 s0Data
def s0States := dagTrace s0Mask s0StockWords 0 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 0 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 0 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 0 s0Check = true := rfl
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0x8800000000000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 1, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [30271]

def s1Cuts : GuidedBounds := []
def s1Chart : GuidedChart := none
def s1Sample : Nat × Nat := (0x7e3b, 1)
def s1RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s1Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s1RawLinks
def s1Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s1Tags := dagTraceTags s1Mask 1 (dagTagBases s1StockWords 0x0 0x1 1) 0 s1Data
def s1States := dagTrace s1Mask s1StockWords 0 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 0 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 0 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 0 s1Check = true := rfl
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0x8800000088000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [15899, 278079]

def s2Cuts : GuidedBounds := [s0Fact, s1Fact]
def s2Chart : GuidedChart := none
def s2Sample : Nat × Nat := (0x1f8ec363b1f87c361f, 4)
def s2RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x31 0xe9003 3 2 4 1 2 2 (i - 0)
def s2Links := dagUnpackGuides 0x6fbfdf1fdf6fb 0x0 0x0 1 1 s2RawLinks
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 3 0x6 (i - 0)
def s2Tags := dagTraceTags s2Mask 4 (dagTagBases s2StockWords 0xc3 0xaa 4) 3 s2Data
def s2States := dagTrace s2Mask s2StockWords 3 s2Data
def s2Active : Nat → Nat := fun i => unpack 0x3 2 i
def s2Check := dagGuidedNode s2Mask s2Goal 1 s2Chart s2Cuts s2States s2Links s2Active s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States #[] (dagActualLinks s2Links) 0) s2StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s3Mask : Nat := 0x0000000008000800
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [4]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 1, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [5659]

def s3Cuts : GuidedBounds := []
def s3Chart : GuidedChart := none
def s3Sample : Nat × Nat := (0x360b, 1)
def s3RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s3Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s3RawLinks
def s3Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s3Tags := dagTraceTags s3Mask 1 (dagTagBases s3StockWords 0x0 0x1 1) 0 s3Data
def s3States := dagTrace s3Mask s3StockWords 0 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x0 1 i
def s3Check := dagGuidedNode s3Mask s3Goal 0 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 0 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 0 s3Check = true := rfl
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0x0000000088008800
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 4]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 2, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [267803, 15899]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 2 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel

def s5Mask : Nat := 0x0800080008000800
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [4, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 2, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [5659, 292379]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 2 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel

def s6Mask : Nat := 0x8000800080008000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [4, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 2, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [278079, 24127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 2 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s7Mask : Nat := 0x8000800000000000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [4]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 1, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [24127]

def s7Cuts : GuidedBounds := []
def s7Chart : GuidedChart := none
def s7Sample : Nat × Nat := (0x7e2f, 1)
def s7RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s7Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s7RawLinks
def s7Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s7Tags := dagTraceTags s7Mask 1 (dagTagBases s7StockWords 0x0 0x1 1) 0 s7Data
def s7States := dagTrace s7Mask s7StockWords 0 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x0 1 i
def s7Check := dagGuidedNode s7Mask s7Goal 0 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 0 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 0 s7Check = true := rfl
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0x8800880000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [2, 4]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 2, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [286271, 30271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 2 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel

def s9Mask : Nat := 0x8800880088008800
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 6, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [267803, 15899, 540223]

def s9Cuts : GuidedBounds := [s2Fact, s4Fact, s5Fact, s6Fact, s8Fact, s3Fact]
def s9Chart : GuidedChart := none
def s9Sample : Nat × Nat := (0xd8bc7e0b1f8ac362b1f83c360f1f8ec363b1f8bc7e1f0d87c360b, 12)
def s9RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x82e4701 0xca6e2f4b91387a044007 7 3 5 2 2 3 (i - 0)
def s9Links := dagUnpackGuides 0x6fbfdf1ffb6df3fdf6fb 0xfdf6cb 0x0 2 1 s9RawLinks
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4101100e (i - 0)
def s9Tags := dagTraceTags s9Mask 12 (dagTagBases s9StockWords 0xb380368ce 0x6acfff6ac 12) 5 s9Data
def s9States := dagTrace s9Mask s9StockWords 5 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x3ffc1 6 i
def s9Check := dagGuidedNode s9Mask s9Goal 3 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 3 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 3 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 3 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s8Stock) s6Stock) s5Stock) s4Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0x000000000c000c00
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 4]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 2, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [5642, 267803]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 2 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel

def s11Mask : Nat := 0x0400040000000000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [4]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 1, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [21562]

def s11Cuts : GuidedBounds := []
def s11Chart : GuidedChart := none
def s11Sample : Nat × Nat := (0x742a, 1)
def s11RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s11Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s11RawLinks
def s11Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s11Tags := dagTraceTags s11Mask 1 (dagTagBases s11StockWords 0x0 0x1 1) 0 s11Data
def s11States := dagTrace s11Mask s11StockWords 0 s11Data
def s11Active : Nat → Nat := fun i => unpack 0x0 1 i
def s11Check := dagGuidedNode s11Mask s11Goal 0 s11Chart s11Cuts s11States s11Links s11Active s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 0 s11States #[] (dagActualLinks s11Links) 0) s11StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Blocks : treeBlock 0 0 s11Check = true := rfl
theorem s11Known : Known s11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s12Mask : Nat := 0x0400040004000400
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [4, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 2, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [283658, 21562]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 2 := by
  apply essentialLift (witnesses := s12Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel

def s13Mask : Nat := 0x0c000c0000000000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 4]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 2, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [283706, 30266]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 2 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel

def s14Mask : Nat := 0x00000c0000000c00
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 1, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [5642, 283658]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 1 := by
  apply essentialLower (witnesses := s14Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s15Mask : Nat := 0x0c0000000c000000
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 5]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 1, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [292379, 30266]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 1 := by
  apply essentialLower (witnesses := s15Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s16Mask : Nat := 0x0c000c000c000c00
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 4, 5]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 5, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [5642, 267803, 545802]

def s16Cuts : GuidedBounds := [s10Fact, s12Fact, s5Fact, s13Fact, s14Fact, s15Fact]
def s16Chart : GuidedChart := none
def s16Sample : Nat × Nat := (0x50ec342b0d8a8740b0d0ec742b0d8ac142b0d0a8340b1d0ec363b1d0a8142a0d82c140b, 16)
def s16RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0xa28301 0x13c258aa0007 6 3 5 2 2 3 (i - 0)
def s16Links := dagUnpackGuides 0x0 0x6cb2aaeaa28b 0x0 1 1 s16RawLinks
def s16Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 11 0x18af1480e (i - 0)
def s16Tags := dagTraceTags s16Mask 16 (dagTagBases s16StockWords 0xefbc8830df73 0x14287efa2212 16) 4 s16Data
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
def s16Active : Nat → Nat := fun i => unpack 0x3ffcf 6 i
def s16Check := dagGuidedNode s16Mask s16Goal 3 s16Chart s16Cuts s16States s16Links s16Active s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 3 s16States #[] (dagActualLinks s16Links) 0) s16StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 3 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Blocks : treeBlock 0 3 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s14Stock) s13Stock) s5Stock) s12Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s17Mask : Nat := 0xcc000000cc000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 5]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 5, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [278043, 15902, 540223]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel

def s18Mask : Nat := 0x4000400000000000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [4]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 1, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [23614]

def s18Cuts : GuidedBounds := []
def s18Chart : GuidedChart := none
def s18Sample : Nat × Nat := (0x7c2e, 1)
def s18RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s18Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s18RawLinks
def s18Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s18Tags := dagTraceTags s18Mask 1 (dagTagBases s18StockWords 0x0 0x1 1) 0 s18Data
def s18States := dagTrace s18Mask s18StockWords 0 s18Data
def s18Active : Nat → Nat := fun i => unpack 0x0 1 i
def s18Check := dagGuidedNode s18Mask s18Goal 0 s18Chart s18Cuts s18States s18Links s18Active s18Sample s18Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 0 s18States #[] (dagActualLinks s18Links) 0) s18StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Blocks : treeBlock 0 0 s18Check = true := rfl
theorem s18Known : Known s18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s19Mask : Nat := 0x4000400040004000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [4, 5]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 2, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [285710, 23614]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 2 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel

def s20Mask : Nat := 0xc0000000c0000000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 5]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 2, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [15902, 278079]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 2 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s21Mask : Nat := 0xc000c000c000c000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 4, 5]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 4, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [7694, 540223, 285758]

def s21Cuts : GuidedBounds := [s19Fact, s6Fact, s20Fact, s18Fact]
def s21Chart : GuidedChart := none
def s21Sample : Nat × Nat := (0xf0bc7c0f1f0bc1c2f1f8b83c2e1f07c1c1f1f83c3c0f1f8bc7c2e070b87e1f0f07c1c0f, 16)
def s21RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x9 0x7 2 1 3 1 2 1 (i - 0)
def s21Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s21RawLinks
def s21Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s21Tags := dagTraceTags s21Mask 16 (dagTagBases s21StockWords 0xbc380306f3e7 0x6ab4eef608a4 16) 3 s21Data
def s21States := dagTrace s21Mask s21StockWords 3 s21Data
def s21Active : Nat → Nat := fun i => unpack 0xf 4 i
def s21Check := dagGuidedNode s21Mask s21Goal 1 s21Chart s21Cuts s21States s21Links s21Active s21Sample s21Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal s21Chart (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 1 s21States #[] (dagActualLinks s21Links) 0) s21StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block0 : treeBlock 0 1 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Blocks : treeBlock 0 1 s21Check = true := s21Block0
theorem s21Known : Known s21Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s20Stock) s6Stock) s19Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s21Known _ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s22Mask : Nat := 0xcc00000000000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 2]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 2, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [30266, 292415]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 2 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel

def s23Mask : Nat := 0xcc00cc0000000000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 2, 4]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23StockWords, 4, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [545850, 30266, 292415]

def s23Cuts : GuidedBounds := [s13Fact, s8Fact, s22Fact, s11Fact]
def s23Chart : GuidedChart := none
def s23Sample : Nat × Nat := (0x742f1f0ac7e2a1f0ec7c2f1f8b8742e1f8ac742b1f0a87e3b1d0ec7e2f1f0b8742a, 15)
def s23RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x9 0x7 2 1 3 1 2 1 (i - 0)
def s23Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s23RawLinks
def s23Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s23Tags := dagTraceTags s23Mask 15 (dagTagBases s23StockWords 0x20623836cdc 0x1fffdf5b1294 15) 3 s23Data
def s23States := dagTrace s23Mask s23StockWords 3 s23Data
def s23Active : Nat → Nat := fun i => unpack 0xf 4 i
def s23Check := dagGuidedNode s23Mask s23Goal 1 s23Chart s23Cuts s23States s23Links s23Active s23Sample s23Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 1 s23States #[] (dagActualLinks s23Links) 0) s23StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 1 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Blocks : treeBlock 0 1 s23Check = true := s23Block0
theorem s23Known : Known s23Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s22Stock) s8Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s24Mask : Nat := 0x00000000cc00cc00
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 4]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24StockWords, 3, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [5642, 529947, 278043]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 3 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel

def s25Mask : Nat := 0x00000000cc000000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 2]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25StockWords, 1, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [278043, 15902]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 1 := by
  apply essentialLower (witnesses := s25Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s26Mask : Nat := 0x0000c0000000c000
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 5]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26StockWords, 1, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [7694, 285710]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 1 := by
  apply essentialLower (witnesses := s26Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s27Mask : Nat := 0xcc00cc00cc00cc00
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 2, 4, 5]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27StockWords, 9, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [5642, 529947, 278043, 802367]

def s27Cuts : GuidedBounds := [s9Fact, s16Fact, s17Fact, s2Fact, s21Fact, s23Fact, s24Fact, s10Fact, s4Fact, s12Fact, s5Fact, s13Fact, s19Fact, s6Fact, s8Fact, s20Fact, s22Fact, s3Fact, s25Fact, s14Fact, s26Fact, s11Fact, s15Fact, s18Fact, s0Fact, s7Fact, s1Fact]
def s27Chart : GuidedChart := none
def s27Sample : Nat × Nat := (0x70ec342f0d8b83c2b1d03c7c0b0f0ec143b1d0bc3c2f0d8bc142f0d0b87c2b0d0ac1c2b1f8a83c2a0d8a8741f0507c7c0f0d03c7e0b1d02c3c0b1f0ec343b1f0bc1c2f1f8b8742e0f0b8142e1f8ac742b0d8ac142b1f0a8342a070a87c1f0d07c1c1f1f83c3c0f0d83c140f0d02c1c0b1f8ec743b0d8ec7e2f1f0b81c2e1d0a8142a1f87c3c1f0d87c1c0f0d82c140b, 64)
def s27RawLinks : GuidedLinks := fun i =>
  if Nat.blt i 24 then dagLookupFast 0xce0c83bc6b25a85a61a609e49a29819428a57c76c86635e45e05c15064843a726a032001 0x43d840d60b468359c5d882d3c64e0bbe0ab608b6c5a841a1c58a838983584049833682af081c439c41b708b6082d068a4137c5b643b643b646304437c5b64331069c060ec53709b6c4b10925079c070e0580c43643b1c3b044a1439dc31c4513808f80b68024031c80d8804e02b60406031844b7c43640b502b1401dc29c41b7c3b6802dc20a4437c336433142a1c29c400fc20ec1b704b6c131c0ad03a9021cc0170196c00b010a3fb73eb63db53cb13c2d3aa939a1339d289c281b26172196210f1b0b0c0a0a0505030080000f 12 5 7 7 2 5 (i - 0) else
  if Nat.blt i 48 then dagLookupFast 0x8eb10e18ba96c8d81b031558aac550a19420804f89c33806c4d09912e44581f003 0x47b0914919f2027244c8ed91d82399476c9edcb5b24314552909714e20171b2c581d1ec2352468434091ec14d2287c80d900e27364d469c7130526044d5c8ed921be5b646624cc119492a524398828682111c21908f6081f20361e383b211db23b64c6090df2db23311c4a36706871ab7346c64d4c5898292f425c74ace1517271e46380850f85190881261578b1c 11 4 7 6 2 4 (i - 24) else
  if Nat.blt i 72 then dagLookupFast 0xeabd0764639b535cea9505a014024bc728690c1fa3d25fc968c696226622c1a803 0x44b724b62435161c239243b64437c5b643314329161c1d8ec20a2284c83725b6c7b1252dc721231c220a0703018044d9c5d8c75242cf82cbc73a491d151c070c457645621ed8434c1cb8404940414536409c408a1ed943d840d642c24023401c401643b6463043d84352434a1d9e43d81cd24036400a43d8403620d9c5d849d720531fce1f43c6ba49371e361d3449291c20c00a1b84485544514449454147b644284420441c4416440e43b716b643b143a9c5a8482547a1c31c4397c596478f488544014536463019b84836433044584356443643274320149f131e441c4315430a43044458443643284320430a455842b6429c 11 4 7 7 2 4 (i - 48) else
  if Nat.blt i 96 then dagLookupFast 0xa8b412624c096324a48427805001f8bd26ecab52a9f63e06d09c0b807004808001 0x30d830562c232f91028a4bd84436402c448a44d8424d44b6441c2d944b4c2d3643d842562cd240ce2c4a4036401c43b64a872a944a542a1c44b72b36423529b1401d121c333731b631352f312ea92e251e1d159c0a9707952b932911020a41d9c5d8c7d2c8ca1d0a4049403982af829f271c800043d840d6274e23a28359c5d882d3c64e27c682bb26b6c00024b644a1c59cc5958393c38a44854181835840494039833682af829f241c800043b643ac43b6 11 4 7 7 2 4 (i - 72) else
  if Nat.blt i 120 then dagLookupFast 0xde4caac059f19078468408028008007657226a46815c644c2cc2c02a112c009000000000 0x82c982b9301c800083593bd882d782d33b4e82bb37b72f3682a1038044b641b041a0431c418344d9c9d841d382cf82cb2eb682b1c73044a1c7201f1d181c8293c912828f44813a0043d124d04bb943b643ac35aa448744d844b64033441c3712351036a2381043d8375282ca36c223a643af439c4cb64c274c9c460a4c5041b735b6353034a923951d8a44d9395838d242cf37cbc53e26af232e491d171c36123410455530d14bc944c51eb747b641af44ab42a4449c448e4488329043b716b643b108af43ad2b2b45253221c41c4b8f4b89448142d84041423d45363030409c40954091408a 12 5 7 7 2 5 (i - 96) else
  dagLookupFast 0xa189a37917616a654b277070003 0xcbd541d3cb51ca4d834b3bc944c3c9c144b7333641b58331c83044a941a5c820209d1a9c8317c5158313c692c18ac8043258c5bc809c393731b6c5b5c5b125b0c5a9cca5c9a1c59d1a1cc5970995cc133f0f048ac985c801c5b63e40cbb6c7b082a9498b190a44d841d644b641b341b044a7449f441c4115418a418441d9cb58c7d682c782c341bb38b6c8ab82a9c7a8c71f419d3d1c829bc9198297418fc70d200b188a8285c483c100cad842cbc94942bbc939ca3682b13b2882a1429d311cc616428f1f8ac603c08030d84511808a 12 5 7 7 2 5 (i - 120)
def s27Links := dagUnpackGuides 0x2ffb6cb3fae6fb4ffb6df2fdf3ae3ffb6cb2fdf2aa4fdf6fb5fdf2aa13aefdf06fbfdf26dfffb16cbffb2fae6fb06cbffb0ffb6df03aefdf3ffb6df16dfffb02aafdf06dfffb4fdf3ae3fdf2aa2ffb6df1ffb6df3fdf3ae4fdf2aa 0x6fbeaafcf6cb6cb2aaffbeaafdf6cb28b6fb6dffef28b6df79f6cbeaa28b 0x1e0ea9838d8aca74a8204c35128d4aa173b0956871399c8804118080200 5 4 s27RawLinks
def s27Data : Nat → Nat × Nat := fun i =>
  decodeNode 7 19 0x92d02037fa4b009987c62b02c41e989c099581c38ecc6dd8c9c08047402703871a24cb400e70633d1265b4ccb680f6892cd2c4da4c9f480e686210325b480732813e492ca4c574b0e2fc9b5f01dbec4f48c9e9015d2318b72596a4cac3195801fa52594cc62ab1054627a603b49880098f813369ac6d3a4b2698d8192c88657124b23b15c701e8ec411003a298a4431a02036070e5bc99b76366e666df0e5ec963702476c54de4c9c8133700e6e62a064b4cc961903066c566589cc9939902732c42664b16008ac62032636664c9401b2801b32c4c900ad23102401a32c40898c1081b2000f32c40798c0e8159a6203403468038c98a010362a66c5a4b0a8078192c160562e4b0819590620160342d880600d0c0081601a064b0100808327046381989c2b100231a0462808020080780 (i - 0)
def s27Tags := dagTraceTags s27Mask 64 (dagTagBases s27StockWords 0xf3ffe03fff803fc0830018300070383868f81e0fc07f073cdff71ffc3c7ffc3f 0xc8495ab324836a07eeef7fbbb6ebeba9645c56ea2dc67342020a102280a2c2a 64) 8 s27Data
def s27States := dagTrace s27Mask s27StockWords 8 s27Data
def s27Active : Nat → Nat := fun i => unpack 0x4e084009c000003800002f000005e00407fc000007800003704004ee08400dc00000380052ff000001e006003c008017885000f00a005e200436c42000f880001f10200fe20401ec42004f800003f000001f284019e008133c8102a7000004f40042dc54013bc81027750a001e000099e002817880002f000323e000277c4080afac4003f100003e00400f444081aac4003f58a003a0000034000003800001f040005e20000fc00040f800000f000005e08002bc00c05788180bf1000136000003c01033e800000f000001e000003c51057b80a00d7001216e8804b7c10045b8000a97100007a200007c01005b880103f044007e000000c51007b8000037000007e20220fc01807fa2050ff001312e006003c10005b800080f000002f080407c010059a201237100203e20043dd40281b880003f000007a000087c04011b822003f044003e000095409030c822043f040087a08000f400001e8000007000005e00480bc000407800000f000005e00002bd800057d2020af000001e00000bc000407a00207d0000016000003c000007820030f040025f08048be500117800000f000001e000003c0000068000001 27 i
def s27Check := dagGuidedNode s27Mask s27Goal 128 s27Chart s27Cuts s27States s27Links s27Active s27Sample s27Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 128 s27States #[] (dagActualLinks s27Links) 0) s27StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block16 : treeBlock 16 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block32 : treeBlock 32 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block48 : treeBlock 48 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block64 : treeBlock 64 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block80 : treeBlock 80 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block96 : treeBlock 96 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block112 : treeBlock 112 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Blocks : treeBlock 0 128 s27Check = true := (@treeBlock_merge 0 64 64 s27Check (@treeBlock_merge 0 32 32 s27Check (@treeBlock_merge 0 16 16 s27Check s27Block0 s27Block16) (@treeBlock_merge 32 16 16 s27Check s27Block32 s27Block48)) (@treeBlock_merge 64 32 32 s27Check (@treeBlock_merge 64 16 16 s27Check s27Block64 s27Block80) (@treeBlock_merge 96 16 16 s27Check s27Block96 s27Block112)))
theorem s27Known : Known s27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s7Stock) s0Stock) s18Stock) s15Stock) s11Stock) s26Stock) s14Stock) s25Stock) s3Stock) s22Stock) s20Stock) s8Stock) s6Stock) s19Stock) s13Stock) s5Stock) s12Stock) s4Stock) s10Stock) s24Stock) s23Stock) s21Stock) s2Stock) s17Stock) s16Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s28Mask : Nat := 0x2000000020000000
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [5]
def s28Fact : Nat × List Nat × Nat × Nat := (s28Mask, s28StockWords, 1, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [14909]

def s28Cuts : GuidedBounds := []
def s28Chart : GuidedChart := none
def s28Sample : Nat × Nat := (0x7a1d, 1)
def s28RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s28Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s28RawLinks
def s28Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s28Tags := dagTraceTags s28Mask 1 (dagTagBases s28StockWords 0x0 0x1 1) 0 s28Data
def s28States := dagTrace s28Mask s28StockWords 0 s28Data
def s28Active : Nat → Nat := fun i => unpack 0x0 1 i
def s28Check := dagGuidedNode s28Mask s28Goal 0 s28Chart s28Cuts s28States s28Links s28Active s28Sample s28Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Roots : dagCheckRoots s28Mask s28Goal s28Chart (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 0 s28States #[] (dagActualLinks s28Links) 0) s28StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Blocks : treeBlock 0 0 s28Check = true := rfl
theorem s28Known : Known s28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s28Known _ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s29Mask : Nat := 0x2000200000000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [4]
def s29Fact : Nat × List Nat × Nat × Nat := (s29Mask, s29StockWords, 1, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [23101]

def s29Cuts : GuidedBounds := []
def s29Chart : GuidedChart := none
def s29Sample : Nat × Nat := (0x7a2d, 1)
def s29RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s29Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s29RawLinks
def s29Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s29Tags := dagTraceTags s29Mask 1 (dagTagBases s29StockWords 0x0 0x1 1) 0 s29Data
def s29States := dagTrace s29Mask s29StockWords 0 s29Data
def s29Active : Nat → Nat := fun i => unpack 0x0 1 i
def s29Check := dagGuidedNode s29Mask s29Goal 0 s29Chart s29Cuts s29States s29Links s29Active s29Sample s29Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Roots : dagCheckRoots s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) s29Witnesses (dagRef 0 s29States #[] (dagActualLinks s29Links) 0) s29StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Blocks : treeBlock 0 0 s29Check = true := rfl
theorem s29Known : Known s29Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s29Known _ s29Roots s29Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s30Mask : Nat := 0x2000200020002000
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [4, 5]
def s30Fact : Nat × List Nat × Nat × Nat := (s30Mask, s30StockWords, 4, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [14861, 277053]

def s30Cuts : GuidedBounds := [s28Fact, s29Fact]
def s30Chart : GuidedChart := none
def s30Sample : Nat × Nat := (0x1e8b41a2d1e8741a1d, 4)
def s30RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x31 0xe9003 3 2 4 1 2 2 (i - 0)
def s30Links := dagUnpackGuides 0x36df5d1f5d36d 0x0 0x0 1 1 s30RawLinks
def s30Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 3 0x6 (i - 0)
def s30Tags := dagTraceTags s30Mask 4 (dagTagBases s30StockWords 0xc3 0xaa 4) 3 s30Data
def s30States := dagTrace s30Mask s30StockWords 3 s30Data
def s30Active : Nat → Nat := fun i => unpack 0x3 2 i
def s30Check := dagGuidedNode s30Mask s30Goal 1 s30Chart s30Cuts s30States s30Links s30Active s30Sample s30Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Roots : dagCheckRoots s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 1 s30States #[] (dagActualLinks s30Links) 0) s30StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block0 : treeBlock 0 1 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Blocks : treeBlock 0 1 s30Check = true := s30Block0
theorem s30Known : Known s30Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s29Stock) s28Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s31Mask : Nat := 0x2200220022002200
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [2, 4, 5]
def s31Fact : Nat × List Nat × Nat × Nat := (s31Mask, s31StockWords, 5, s31Goal)
def s31Witnesses := unpackWitnesses s31StockWords [277005, 14873, 539197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := by
  apply essentialLift (witnesses := s31Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel

def s32Mask : Nat := 0x3000300030003000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 4, 5]
def s32Fact : Nat × List Nat × Nat × Nat := (s32Mask, s32StockWords, 5, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [277005, 14876, 539197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel

def s33Mask : Nat := 0x2200000000000000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [2]
def s33Fact : Nat × List Nat × Nat × Nat := (s33Mask, s33StockWords, 1, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [29245]

def s33Cuts : GuidedBounds := []
def s33Chart : GuidedChart := none
def s33Sample : Nat × Nat := (0x7a39, 1)
def s33RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s33Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s33RawLinks
def s33Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s33Tags := dagTraceTags s33Mask 1 (dagTagBases s33StockWords 0x0 0x1 1) 0 s33Data
def s33States := dagTrace s33Mask s33StockWords 0 s33Data
def s33Active : Nat → Nat := fun i => unpack 0x0 1 i
def s33Check := dagGuidedNode s33Mask s33Goal 0 s33Chart s33Cuts s33States s33Links s33Active s33Sample s33Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Roots : dagCheckRoots s33Mask s33Goal s33Chart (dagKnownCloses s33Goal s33Cuts) s33Witnesses (dagRef 0 s33States #[] (dagActualLinks s33Links) 0) s33StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Blocks : treeBlock 0 0 s33Check = true := rfl
theorem s33Known : Known s33Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s33Known _ s33Roots s33Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s33StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s34Mask : Nat := 0x2200000022000000
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [2, 5]
def s34Fact : Nat × List Nat × Nat × Nat := (s34Mask, s34StockWords, 4, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [14873, 277053]

def s34Cuts : GuidedBounds := [s28Fact, s33Fact]
def s34Chart : GuidedChart := none
def s34Sample : Nat × Nat := (0x1e8e432391e874321d, 4)
def s34RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x31 0xe9003 3 2 4 1 2 2 (i - 0)
def s34Links := dagUnpackGuides 0x679f5d1f5d679 0x0 0x0 1 1 s34RawLinks
def s34Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 3 0x6 (i - 0)
def s34Tags := dagTraceTags s34Mask 4 (dagTagBases s34StockWords 0xc3 0xaa 4) 3 s34Data
def s34States := dagTrace s34Mask s34StockWords 3 s34Data
def s34Active : Nat → Nat := fun i => unpack 0x3 2 i
def s34Check := dagGuidedNode s34Mask s34Goal 1 s34Chart s34Cuts s34States s34Links s34Active s34Sample s34Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Roots : dagCheckRoots s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 1 s34States #[] (dagActualLinks s34Links) 0) s34StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block0 : treeBlock 0 1 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Blocks : treeBlock 0 1 s34Check = true := s34Block0
theorem s34Known : Known s34Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s28Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s35Mask : Nat := 0x3300000033000000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 5]
def s35Fact : Nat × List Nat × Nat × Nat := (s35Mask, s35StockWords, 5, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [277017, 14876, 539197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 5 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s34Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s34StockWords) (by decide +kernel)
  · exact s34Stock
  · decide +kernel

def s36Mask : Nat := 0x0100010000000000
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [4]
def s36Fact : Nat × List Nat × Nat × Nat := (s36Mask, s36StockWords, 1, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [20536]

def s36Cuts : GuidedBounds := []
def s36Chart : GuidedChart := none
def s36Sample : Nat × Nat := (0x7028, 1)
def s36RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s36Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s36RawLinks
def s36Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s36Tags := dagTraceTags s36Mask 1 (dagTagBases s36StockWords 0x0 0x1 1) 0 s36Data
def s36States := dagTrace s36Mask s36StockWords 0 s36Data
def s36Active : Nat → Nat := fun i => unpack 0x0 1 i
def s36Check := dagGuidedNode s36Mask s36Goal 0 s36Chart s36Cuts s36States s36Links s36Active s36Sample s36Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 0 s36States #[] (dagActualLinks s36Links) 0) s36StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Blocks : treeBlock 0 0 s36Check = true := rfl
theorem s36Known : Known s36Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s37Mask : Nat := 0x0300030000000000
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 4]
def s37Fact : Nat × List Nat × Nat × Nat := (s37Mask, s37StockWords, 2, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [282680, 29240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 2 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s36Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s36StockWords) (by decide +kernel)
  · exact s36Stock
  · decide +kernel

def s38Mask : Nat := 0x2200220000000000
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [2, 4]
def s38Fact : Nat × List Nat × Nat × Nat := (s38Mask, s38StockWords, 2, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [285245, 29245]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 2 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact s29Stock
  · decide +kernel

def s39Mask : Nat := 0x3300000000000000
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 2]
def s39Fact : Nat × List Nat × Nat × Nat := (s39Mask, s39StockWords, 2, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [29240, 291389]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 2 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s33Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s33StockWords) (by decide +kernel)
  · exact s33Stock
  · decide +kernel

def s40Mask : Nat := 0x3300330000000000
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 2, 4]
def s40Fact : Nat × List Nat × Nat × Nat := (s40Mask, s40StockWords, 4, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [544824, 29240, 291389]

def s40Cuts : GuidedBounds := [s37Fact, s38Fact, s39Fact, s36Fact]
def s40Chart : GuidedChart := none
def s40Sample : Nat × Nat := (0x702d1e0a47a281e0e4782d1e8b0702c1e8a470291e0a07a391c0e47a2d1e0b07028, 15)
def s40RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x9 0x7 2 1 3 1 2 1 (i - 0)
def s40Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s40RawLinks
def s40Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s40Tags := dagTraceTags s40Mask 15 (dagTagBases s40StockWords 0x20623836cdc 0x1fffdf5b1294 15) 3 s40Data
def s40States := dagTrace s40Mask s40StockWords 3 s40Data
def s40Active : Nat → Nat := fun i => unpack 0xf 4 i
def s40Check := dagGuidedNode s40Mask s40Goal 1 s40Chart s40Cuts s40States s40Links s40Active s40Sample s40Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Roots : dagCheckRoots s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 1 s40States #[] (dagActualLinks s40Links) 0) s40StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block0 : treeBlock 0 1 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Blocks : treeBlock 0 1 s40Check = true := s40Block0
theorem s40Known : Known s40Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s36Stock) s39Stock) s38Stock) s37Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s40Known _ s40Roots s40Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s41Mask : Nat := 0x0100010001000100
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [4, 5]
def s41Fact : Nat × List Nat × Nat × Nat := (s41Mask, s41StockWords, 2, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [282632, 20536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 2 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s36Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s36StockWords) (by decide +kernel)
  · exact s36Stock
  · decide +kernel

def s42Mask : Nat := 0x0300030003000300
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 4, 5]
def s42Fact : Nat × List Nat × Nat × Nat := (s42Mask, s42StockWords, 3, s42Goal)
def s42Witnesses := unpackWitnesses s42StockWords [544776, 282680, 29240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 3 := by
  apply essentialLift (witnesses := s42Witnesses) (cut := s41Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s41StockWords) (by decide +kernel)
  · exact s41Stock
  · decide +kernel

def s43Mask : Nat := 0x3000000030000000
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 5]
def s43Fact : Nat × List Nat × Nat × Nat := (s43Mask, s43StockWords, 2, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [14876, 277053]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 2 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s28Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s28StockWords) (by decide +kernel)
  · exact s28Stock
  · decide +kernel

def s44Mask : Nat := 0x3300330033003300
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 2, 4, 5]
def s44Fact : Nat × List Nat × Nat × Nat := (s44Mask, s44StockWords, 8, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords [539149, 277017, 14876, 801341]

def s44Cuts : GuidedBounds := [s31Fact, s32Fact, s35Fact, s30Fact, s34Fact, s40Fact, s42Fact, s37Fact, s43Fact, s36Fact]
def s44Chart : GuidedChart := none
def s44Sample : Nat × Nat := (0x60e4302d0c8b038290e0e41a39040e4702d0e0b4322d040b4302c048b078290c0a418291e8a038280c8a01a281c074101d1e0e43039048e4782d060b4122d1e8b0702c0e0b01a2c040b07a291c0a43229068a410291e0a03028060a012281e074301d06074121d1e8e470390c8e47a2d068b4782c060b012291c0a010281e874381d0c8741a1d, 60)
def s44RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0xb1e84989f7695915c9253ccd207001 0xe364f1d70d68d9cd55cca6b7e3667115c4f66305b7d76df082d82944b20a5b7d76cb082910a4f64f6570437db657115c116437d76d28437cf6c372b6cb1c29c2125cc571d618e0ca08304000f 10 4 6 4 2 4 (i - 0)
def s44Links := dagUnpackGuides 0x135de28035de28035df791f7935d2f7965d065df792e2835d0228f5d1f7965d4f5d2283e2835d 0x35d67965d32c679e2871d269f79e28 0x430ecd1842608080 4 3 s44RawLinks
def s44Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x92c16201314831a101a1620431a4314100d1008100f0 (i - 0)
def s44Tags := dagTraceTags s44Mask 60 (dagTagBases s44StockWords 0xfffff3ffffc3ff08e000f80003f80f61f80c7f803c78fdfe70ff07c3fe4f 0x1048a4c622352879d6eb4e7333d2e9c85d26b4aaa78d2448b0995846e4b 60) 7 s44Data
def s44States := dagTrace s44Mask s44StockWords 7 s44Data
def s44Active : Nat → Nat := fun i => unpack 0x3f0fdf70d4160be370bc1d0fc1f 10 i
def s44Check := dagGuidedNode s44Mask s44Goal 11 s44Chart s44Cuts s44States s44Links s44Active s44Sample s44Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Roots : dagCheckRoots s44Mask s44Goal s44Chart (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 11 s44States #[] (dagActualLinks s44Links) 0) s44StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Block0 : treeBlock 0 11 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Blocks : treeBlock 0 11 s44Check = true := s44Block0
theorem s44Known : Known s44Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s36Stock) s43Stock) s37Stock) s42Stock) s40Stock) s34Stock) s30Stock) s35Stock) s32Stock) s31Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s44Known _ s44Roots s44Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s44StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s45Mask : Nat := 0xa000a000a000a000
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [1, 4, 5]
def s45Fact : Nat × List Nat × Nat × Nat := (s45Mask, s45StockWords, 5, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [7693, 277005, 539197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 5 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel

def s46Mask : Nat := 0x000000000a000a00
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [1, 4]
def s46Fact : Nat × List Nat × Nat × Nat := (s46Mask, s46StockWords, 2, s46Goal)
def s46Witnesses := unpackWitnesses s46StockWords [5641, 267803]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 2 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel

def s47Mask : Nat := 0x00000000aa00aa00
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [1, 2, 4]
def s47Fact : Nat × List Nat × Nat × Nat := (s47Mask, s47StockWords, 4, s47Goal)
def s47Witnesses := unpackWitnesses s47StockWords [5641, 529947, 277017]

def s47Cuts : GuidedBounds := [s46Fact, s4Fact]
def s47Chart : GuidedChart := none
def s47Sample : Nat × Nat := (0x487c320f0c87c1a1f0d874121d0d83c120f0c82c1a0b0d87c321d068741a0f0d82c120b, 16)
def s47RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x9 0x7 2 1 3 1 2 1 (i - 0)
def s47Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s47RawLinks
def s47Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s47Tags := dagTraceTags s47Mask 16 (dagTagBases s47StockWords 0xbc38ff3cf3e7 0x6ab2104c0a22 16) 3 s47Data
def s47States := dagTrace s47Mask s47StockWords 3 s47Data
def s47Active : Nat → Nat := fun i => unpack 0x3 2 i
def s47Check := dagGuidedNode s47Mask s47Goal 1 s47Chart s47Cuts s47States s47Links s47Active s47Sample s47Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Roots : dagCheckRoots s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 1 s47States #[] (dagActualLinks s47Links) 0) s47StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block0 : treeBlock 0 1 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Blocks : treeBlock 0 1 s47Check = true := s47Block0
theorem s47Known : Known s47Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s46Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s48Mask : Nat := 0x0a000a000a000a00
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 4, 5]
def s48Fact : Nat × List Nat × Nat × Nat := (s48Mask, s48StockWords, 3, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [5641, 267803, 545289]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 3 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s46Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s46StockWords) (by decide +kernel)
  · exact s46Stock
  · decide +kernel

def s49Mask : Nat := 0xaa00aa00aa00aa00
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [1, 2, 4, 5]
def s49Fact : Nat × List Nat × Nat × Nat := (s49Mask, s49StockWords, 8, s49Goal)
def s49Witnesses := unpackWitnesses s49StockWords [5641, 529947, 277017, 801341]

def s49Cuts : GuidedBounds := [s9Fact, s31Fact, s45Fact, s47Fact, s30Fact, s34Fact, s48Fact, s46Fact, s38Fact, s28Fact, s29Fact, s33Fact]
def s49Chart : GuidedChart := none
def s49Sample : Nat × Nat := (0x68ec322f0d8b47a0b048ec1a390d8bc122f0c8b47a2b0c8ac1a2b1f8a436290487c7a0f0c83c7e0b1e8ec323b1f8e43639048e47a2f068bc7e2d048b47e2b0d8ac122b1e8a43229068a47a1f0c87c1a1f1f874361d048747e0f0d83c120f0c82c1a0b1f8ec363b1e8e432391f8bc7a2d068b412291f87c361f1e874321d068741a0f0d82c120b, 60)
def s49RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x20565d54504e63449406001 0x2b6660c812e24ee6cbc7783e1d38e3f41ab7e6cdc44e2f666fbda16c294164295b277d6c9c44e1f736d9c73495cc2e3582500f 10 4 6 3 2 4 (i - 0)
def s49Links := dagUnpackGuides 0x3f7965d46cb35d035d6cb2f7965d0269f5d135d6cb36cb35d4f5d269 0x35d6796cb269fdf6cb 0x125a420 3 2 s49RawLinks
def s49Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0x92d3258588098a431a2c408c508078 (i - 0)
def s49Tags := dagTraceTags s49Mask 60 (dagTagBases s49StockWords 0xeffc3fff800ff008c023e007e0f0f8638381e07fc0efcdb73f19c71fc8c7 0x10496952490aca072edfd5b6dafcf2945969d2d91aeac220c4c580d8c8c2 60) 7 s49Data
def s49States := dagTrace s49Mask s49StockWords 7 s49Data
def s49Active : Nat → Nat := fun i => unpack 0xaf02f02f3ef02bc3f037025 12 i
def s49Check := dagGuidedNode s49Mask s49Goal 8 s49Chart s49Cuts s49States s49Links s49Active s49Sample s49Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Roots : dagCheckRoots s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 8 s49States #[] (dagActualLinks s49Links) 0) s49StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block0 : treeBlock 0 8 s49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Blocks : treeBlock 0 8 s49Check = true := s49Block0
theorem s49Known : Known s49Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s29Stock) s28Stock) s38Stock) s46Stock) s48Stock) s34Stock) s30Stock) s47Stock) s45Stock) s31Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s50Mask : Nat := 0x0f000f000f000f00
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 4, 5]
def s50Fact : Nat × List Nat × Nat × Nat := (s50Mask, s50StockWords, 6, s50Goal)
def s50Witnesses := unpackWitnesses s50StockWords [267785, 5642, 529947, 806920]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply essentialLift (witnesses := s50Witnesses) (cut := s16Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s16StockWords) (by decide +kernel)
  · exact s16Stock
  · decide +kernel

def s51Mask : Nat := 0xf000f000f000f000
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 4, 5]
def s51Fact : Nat × List Nat × Nat × Nat := (s51Mask, s51StockWords, 6, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [269837, 7694, 539149, 801341]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 6 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s32Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s32StockWords) (by decide +kernel)
  · exact s32Stock
  · decide +kernel

def s52Mask : Nat := 0x00000000ff00ff00
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 4]
def s52Fact : Nat × List Nat × Nat × Nat := (s52Mask, s52StockWords, 5, s52Goal)
def s52Witnesses := unpackWitnesses s52StockWords [267785, 5642, 792091, 539161]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 5 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s47Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s47StockWords) (by decide +kernel)
  · exact s47Stock
  · decide +kernel

def s53Mask : Nat := 0x000000000f000f00
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 4]
def s53Fact : Nat × List Nat × Nat × Nat := (s53Mask, s53StockWords, 3, s53Goal)
def s53Witnesses := unpackWitnesses s53StockWords [267785, 5642, 529947]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 3 := by
  apply essentialLift (witnesses := s53Witnesses) (cut := s46Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s46StockWords) (by decide +kernel)
  · exact s46Stock
  · decide +kernel

def s54Mask : Nat := 0x00000000f000f000
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 4]
def s54Fact : Nat × List Nat × Nat × Nat := (s54Mask, s54StockWords, 2, s54Goal)
def s54Witnesses := unpackWitnesses s54StockWords [269837, 7694, 539149]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 2 := by
  apply essentialLower (witnesses := s54Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s55Mask : Nat := 0x00000f0000000f00
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 5]
def s55Fact : Nat × List Nat × Nat × Nat := (s55Mask, s55StockWords, 2, s55Goal)
def s55Witnesses := unpackWitnesses s55StockWords [267785, 5642, 544776]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 2 := by
  apply essentialLower (witnesses := s55Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s56Mask : Nat := 0x0000f0000000f000
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 1, 5]
def s56Fact : Nat × List Nat × Nat × Nat := (s56Mask, s56StockWords, 2, s56Goal)
def s56Witnesses := unpackWitnesses s56StockWords [269837, 7694, 546828]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 2 := by
  apply essentialLower (witnesses := s56Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s57Mask : Nat := 0x1000100000000000
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [4]
def s57Fact : Nat × List Nat × Nat × Nat := (s57Mask, s57StockWords, 1, s57Goal)
def s57Witnesses := unpackWitnesses s57StockWords [22588]

def s57Cuts : GuidedBounds := []
def s57Chart : GuidedChart := none
def s57Sample : Nat × Nat := (0x782c, 1)
def s57RawLinks : GuidedLinks := fun i =>
  dagLookupFast 0x0 0x0 1 1 1 1 2 1 (i - 0)
def s57Links := dagUnpackGuides 0x0 0x0 0x0 1 1 s57RawLinks
def s57Data : Nat → Nat × Nat := fun i =>
  (0, 0)
def s57Tags := dagTraceTags s57Mask 1 (dagTagBases s57StockWords 0x0 0x1 1) 0 s57Data
def s57States := dagTrace s57Mask s57StockWords 0 s57Data
def s57Active : Nat → Nat := fun i => unpack 0x0 1 i
def s57Check := dagGuidedNode s57Mask s57Goal 0 s57Chart s57Cuts s57States s57Links s57Active s57Sample s57Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Roots : dagCheckRoots s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 0 s57States #[] (dagActualLinks s57Links) 0) s57StockWords 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Blocks : treeBlock 0 0 s57Check = true := rfl
theorem s57Known : Known s57Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 1 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s58Mask : Nat := 0x1000100010001000
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [4, 5]
def s58Fact : Nat × List Nat × Nat × Nat := (s58Mask, s58StockWords, 2, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords [284684, 22588]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 2 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s57Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s57StockWords) (by decide +kernel)
  · exact s57Stock
  · decide +kernel

def s59Mask : Nat := 0x0000000000000f00
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 1]
def s59Fact : Nat × List Nat × Nat × Nat := (s59Mask, s59StockWords, 1, s59Goal)
def s59Witnesses := unpackWitnesses s59StockWords [267785, 5642]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 1 := by
  apply essentialLower (witnesses := s59Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s60Mask : Nat := 0x000000000000f000
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1]
def s60Fact : Nat × List Nat × Nat × Nat := (s60Mask, s60StockWords, 1, s60Goal)
def s60Witnesses := unpackWitnesses s60StockWords [269837, 7694]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 1 := by
  apply essentialLower (witnesses := s60Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s61Mask : Nat := 0x0000000030003000
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 4]
def s61Fact : Nat × List Nat × Nat × Nat := (s61Mask, s61StockWords, 1, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords [277005, 14876]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 1 := by
  apply essentialLower (witnesses := s61Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s62Mask : Nat := 0x0000000033000000
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 2]
def s62Fact : Nat × List Nat × Nat × Nat := (s62Mask, s62StockWords, 1, s62Goal)
def s62Witnesses := unpackWitnesses s62StockWords [277017, 14876]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 1 := by
  apply essentialLower (witnesses := s62Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s63Mask : Nat := 0x00000a0000000a00
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [1, 5]
def s63Fact : Nat × List Nat × Nat × Nat := (s63Mask, s63StockWords, 1, s63Goal)
def s63Witnesses := unpackWitnesses s63StockWords [5641, 283145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 1 := by
  apply essentialLower (witnesses := s63Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s64Mask : Nat := 0x0000a0000000a000
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 5]
def s64Fact : Nat × List Nat × Nat × Nat := (s64Mask, s64StockWords, 1, s64Goal)
def s64Witnesses := unpackWitnesses s64StockWords [7693, 285197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 1 := by
  apply essentialLower (witnesses := s64Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s65Mask : Nat := 0x0300000003000000
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 5]
def s65Fact : Nat × List Nat × Nat × Nat := (s65Mask, s65StockWords, 1, s65Goal)
def s65Witnesses := unpackWitnesses s65StockWords [291353, 29240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 1 := by
  apply essentialLower (witnesses := s65Witnesses)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel

def s66Mask : Nat := 0xff00ff00ff00ff00
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 1, 2, 4, 5]
def s66Fact : Nat × List Nat × Nat × Nat := (s66Mask, s66StockWords, 11, s66Goal)
def s66Witnesses := unpackWitnesses s66StockWords [267785, 5642, 792091, 539161, 1063485]

def s66Cuts : GuidedBounds := [s27Fact, s44Fact, s49Fact, s50Fact, s9Fact, s51Fact, s52Fact, s16Fact, s31Fact, s32Fact, s35Fact, s45Fact, s47Fact, s30Fact, s34Fact, s40Fact, s2Fact, s21Fact, s23Fact, s53Fact, s24Fact, s42Fact, s48Fact, s46Fact, s10Fact, s4Fact, s54Fact, s55Fact, s56Fact, s41Fact, s37Fact, s5Fact, s13Fact, s58Fact, s38Fact, s43Fact, s39Fact, s19Fact, s59Fact, s60Fact, s3Fact, s61Fact, s62Fact, s63Fact, s14Fact, s64Fact, s36Fact, s65Fact, s57Fact, s28Fact, s29Fact, s33Fact, s18Fact, s0Fact, s7Fact]
def s66Chart : GuidedChart := none
def s66Sample : Nat × Nat := (0x60ec1c390c0bc322e0d0b4362c0e0ac3c291c03c780b0e0ec1c3b068ec103b0f0e41839050e4702f0e0bc342f0c8bc102f0d8b8302e048b8742d0f0b4362d0c0b4142d0d0b0322c1e0ac3c2b0c0ac182b1e8a8382a0c8a81a2a1f0a438290d0a41c291f8a03c280d8a0701f0407c741d05074780f1d03c300f1f02c7a0b1c02c380b1e0ec3c3b0c0ec143b048ec7c390e0e43439068e410391e0bc742f0f0bc362f060bc142f048bc7a2e1c0b8382e0d0b81a2e040b87c2d1c0b4382d0c8b41c2d040b47e2c1d0b03c2c0c0b0142c048b07c2b1e8ac702b0d0ac322b070ac1a2b040ac7e2a1e0a83c2a0d8a8302a060a8122a1f8a478291d0a436290c0a41829050a47c281e8a038280d0a03228070a01a281e07c741f0c07c181f0507c121f1f074701d0d0741c1d040747c0f1e83c380f0d03c320f0403c7e0b1d02c3c0b0c02c180b1f0ec7a3b1c0ec343b0c8ec7e391e0e474390d8e43039048e47c2f1e8bc1c2f068bc7e2e1e0b8742e0f0b8182e050b87e2d1e0b4182d048b47c2c1e8b0702c0e0b01c2c068b0102c1f8ac742b0d8ac142b048ac7c2a1c0a8342a070a8102a1e8a470290c8a41a29040a478281d0a03028060a01428048a07c1f1e87c381f0d07c321f0707c1a1f1f874781d0f074361d0c074181d048747e0f0f03c360f0603c140f0483c340b0c82c1c0b0682c100b1f8ec743b0d8ec7a391c0e432391f8bc7c2e070b87a2d068b4782c060b0742a050a812291c0a010281f87c3c1f0d87c7a1d0e074321d068741c0f0683c360b0502c120b, 252)
def s66RawLinks : GuidedLinks := fun i =>
  if Nat.blt i 24 then dagLookupFast 0x805bc9de02e086d1b5899c8c45610b005800be15c1ab193908c83d49aa0b8e5442148a34066001 0x401a0f00f050007dc08bc0085d2000e201d70c01b6005d630006d8001cc03ac2044ed00c6f8073680212c010870201b0047200a412001ce00cb1000518002500492001c6d0001c8022c0034d802221004360060e4011620008c011440059b40120a000f0012760052c00404001aa000c2a006260035f80165481222408ace01d6001cae00a534001be018d9010b380758402a9c000ef00c6c80021c078fe0383701ab201558c0629804d3c01e9600936c000e8020710170780b8240740a02df7006e980160406ace02963000a480659c042c20191f00e848023f4061de0247d0161280a59c042c20251d0107f8061f40004e0181d00eb380758402a9e018db00ab200558c022be00d4f0027f802370021b60009400640034590192c00c15c05ea602e4f0162580a0dc0486c0233500b18801cc000c3a0021c22e2c914160888ae436532172790312c80076383371881b0c18d45746222830104108700742623810c0f0688680d40c002000001f 13 5 8 11 2 5 (i - 0) else
  if Nat.blt i 48 then dagLookupFast 0xd538a2b6551a293ca25bb96e8c954525340a6d4d09822a63606089312020438807 0xc0734259d85880574253c14a5b37ca36d130c9588057d7462b37ca3680352228c10acb828081c1782a59ca582152804fc34ac336c31cc3122d101c481b7a49722b2a88224759c7585183c782ca7c5b792a75cc60175109504d37c23629224a59c8584647c7454a3f5a3bc727d61f4a095959c7585853c6365759c7585653d53ec636d4592758ca57ca53d33fca370436d2252623250d4783c782c17c845880461f441c36801a848280701e6e1b582222847284361a1c845819361f102082806c86588051804a1e481836801c1a4c19761c44523c1a2a1950468254801b7c1878497440584036 11 4 8 6 2 4 (i - 24) else
  if Nat.blt i 72 then dagLookupFast 0x830c106004e8c7403985c82e216a3b485986ca1640b109804b274d61ec0ae44871860a102d200b 0x11dc90658419610552421671e584154c4b524152c4946118fc4536c7cb03920c8070440e10870416a419610859c7961054b100fc3f1cc7c58380e419610682405f03d4847cd90658419610552419611e4a41d671e584154c3b460e8d839300e0b05b5916960585715d4c5546148fc5037130d843300f8b03c250dc80d05933d60cb573254cc74f30d2cbf3e2d8dca836298d49d3122cc07528198905c1d0d8711081c6dff0b7b409e71877c2dcd1159c516107578194f0d52444ef1d3a42cdf053642c870320c6437165844d4f10524450f073ec24d90b29c1d642758c1d5f07530554b093fc70ef0b37014db0b25c2c84330d4416707588013f0e1cc01ac316a441671b58c694a004f8012d0e1dc10730b82c6a010271c2962004bc312b1936408d7032f42c77031c 13 5 8 8 2 5 (i - 48) else
  if Nat.blt i 96 then dagLookupFast 0xd0189ab64ca873049f1b3b624a61392433cc744b39512824c46385708204c08001 0x4341179b21ec080364018200a11707a3824740a2df4cae86468d13023564c6b061522fa5175193afe8b7b40b8685b904ce8a584429221390e84883a432c93d633ca59e4e4323e7909047e8c3b4584a196138a4596a4eac22d4917048b8040b41599912b0854a25a4215190a74823640961289902388137d09b204c4ac5e9c25270e12458761c4850212611d208288543629b9a0961388c89362318100b10cb0868244be215808aa03f4c1d20144190c328a36432c229649eb04e4e44a3a20fd00124d0740ac28118948881365016228710a1c9c1c441b280c0945c4836 11 4 8 7 2 4 (i - 72) else
  if Nat.blt i 120 then dagLookupFast 0xdc7bb1a6aa41a219c38c888288088084282176670364658642b3852c622520114614000a 0x11059cbd632e524513c774b40077201ccb5648a58cb14c8852cad3c854bca90c823e1f4db29311ecc0672417c74431cca45c79151d82b28391bcd90631c78c31e2844085061dc7871231382c3c6e361b47073381b0d8720282e0a10701acda1030840a2122017870710a444e506361b9006d141b07110591bd61144f1ad2d001d0fc7106584107d040d43d671e588411e10434002c690a43d671e584511e12434002f1f0ac9d647458c992f25471c10c6a1cc905c681619c385d0b0f8290b82405a10958181285e46409610251405290936484c1212842a09097c425c109684001d046a41a086278485a1005840129004641a091c7c181d12168839810058401490046400bd001c 12 5 8 8 2 5 (i - 96) else
  if Nat.blt i 144 then dagLookupFast 0xdd5b474a5dc9fd2d1fe3e1784bb968a94430805001f13c2618a98e712a06008001 0x421671e584154c904623cec4d361f0c0692c40087351f419612959c796215472342b2d59271632c5326d3c994b260f893361eca06824244748e1c2304881584194f1e52c791b343d444ed0637c78d90631c78bd232582c872f1c4443c8444404d9282f4287334584813f333e20cf08936480d73324470744b1c4905f3115cb82880361fd60870c82e0a137884d807e5884d4a134a848f8603684c9c861c84c6a131584c48770a47070841c49c6d200b128290f37c9cdb333020cba132d84ca5210b124290658200987f364456481584515c7e53400dc45364196126524107d1059c7963325284d3e134b400747c1c41961245241529041f410350f59c79633152cc12a134784d0d000b1e8287810 11 4 8 8 2 4 (i - 120) else
  if Nat.blt i 168 then dagLookupFast 0xe49b1b49e27c05802f1577a2d0bdccaaf48c75cbb161284500910c61620e001800 0x41e0f1e82ce9f0a74082e08a46e84d80a25884d0a103e284da132884093366284d44a448280da132884090621c285d9123c411a8a15041a091480289f0a078425d10058400d90682451e1216840161004a4011a1183c7a0a137dcade0a57484dc4a370ce5b3386027d632942c90f8613627873371225d631e4ac7919113b418df1e36c78b20b2582c861182401ce1364cd98a156084562135184d289a4884cf8963684ca2102424872151282d621342854f8953684ca2102482e0a1378269da1360251621342840f90f37c9cda132d84ca5210b240290658411a89550255f912224456497582595c9453400dc4d36411a90682249e1216884d710058401290046234a92a39420d9190d 11 4 8 8 2 4 (i - 144) else
  if Nat.blt i 192 then dagLookupFast 0xbef6d2c9554a8339a704c27fada57bac35089c5309e83a25d8b813420631015002 0x419ec977a205c86f6e4b16d06582e1110a82425610951424d86d4c201007f721b1b8b1622f0991248289e909721f9a86b662ecd8ba2241d64b8584460cbe822f5f11b792e5d7276027d4493501f5206a44434dc50362dc890a7f429ed0a702b9b91167429611945428e90908429644f584191f3b45428fd1a3b428250a584254909462cda90a5842549094620098b15842a090980425a10958460f50936424b0b023428d90a372b8d90935424c5091d1387111822b1cd1158420d90682425f11874465673b584614c3a362d564b4582c95caf532b518ab3f18cdc4c362a894a9234ad671e58 11 4 8 8 2 4 (i - 168) else
  if Nat.blt i 216 then dagLookupFast 0xae35686a494669b44735f62e0d6f0b689a0ac08593a444fd268b3211710a0c34e133888830a00c 0x414b236561041f8d81fc142a35c1d032c22e59c3cb08154c6a9b20259c80b080d5d0129a0037c146c379646eac0dc571b6a6368dc6b1b0d4201a60642d6484ac1075720aa6410fc819d8fc371de6c3b89475108e3201be0234803213fe237bc7cef88dcf1eb40c266422b22d56103abc1153c5aa58b52b13a362d3a4166e16cdb22900be59168b18795f0f2989c52114941d11b201fe443bc466e168db1192e232140cb187960670e61e58c86a504d2d000e8591cc52d6335a8663164258c82a504d2d070e8581c182cc8256108292104a1129083d19011b62382c8300809c71d300c05e17ab104d2f162562c4211081898f8651b20235c725f8e891058e8571cc80b08094f1d2563c3e4006e2ccdb1b1863628c7e498a5cc643163e58404a78e92b1e1f21b371646d8acc3159462524162b021c305e1ba09360e45821c805daca095810c941c518631d0c50cc470504e071d3c63a60172b22bd6052a94134fc729421508381f06536188398e448571b22d31c4e6189ca313902021dc423821099008e0831e182388046d01058560ac7a6e308db1d188c02fc785b8e8a4568e638171302c2083832058550a 13 5 8 9 2 5 (i - 192) else
  if Nat.blt i 240 then dagLookupFast 0xb2eacaa29399a3d85609821ec7319e629815591f39caf24c660f41c02801 0x4ba0f1e82ce9f211828456213513b0d906824c1c0ec688460f1e8284df749683b580eb5839d610f3bd207f1e0a82c261182401ce115884d44e636418710f5939d60e64735c290859c7961055335cdb47593a56346533a0fce536390010a82384990a5840967405840d5d0253400dce13642e0f238243a050b7d43564e258380311d7f42ded0a584b909083a4087d021541964d958c7909023f430ef401fd00551d5842d49030342e090b8042561053a408d9020341a09097c41580d540400550641468e50a2f418650658454f90658 10 3 8 8 2 3 (i - 216) else
  if Nat.blt i 264 then dagLookupFast 0xdc992adcd65a2b316604b1961249f5b685b2ac958265466794d996522a38c5200a 0x104ac22242444748082b11c164180404c240562099de463a20c6c8089505808db00c52e6809671f2c41357404a78e8e9199b8f936c924188e0a09c0e3a681feb23dd6103358e76a420b6818707f0c20a82468c0825611a1f2090a2000c8b9647f2c20f8320504405f119b48ff65c96c03ad0472a020d0b1b4143f4190537a0a6b41ece85d050d1ca0a1c46432824231da0e4a394143a36471030de3b19414268683d0504a0a584128482a0904b821639462223e01d07ac20f1c4101483e0911360f66a41eb0820290b1b2151c42a14859610aa50f44842c6c854290bace3b5842c963ccf86c0e20682412d88c591192ce3b5846286354287dac8fa581f28e3dd0c7a9f8f21f1c4163582878848f007 11 4 8 9 2 4 (i - 240) else
  if Nat.blt i 288 then dagLookupFast 0xfe3f64f03d8cd23ca4ca0c43b86b23ae2ae0a839c69828a78817c65d03b12c714c102008 0x103412097c430c881a090b3e2166c42ac081a0918be209644150793e0893401247c246d0485908fb09105823c7a4747c870511c0740f0787a0b1d3e41182822b104d448c1b20682231008c1a208c1e1e82826fa465e324b01175845d0787a0b1d3e413512266c81a090a40113688230787a0a09bee2b78228c04496105410e1264170788e090740a0b7d41ab244160700620a824170788e090740a0b7d41ab243963274193082c9b03905f497bc12e7425ac04b17093ac91b58234ac459488a9f1113a21e6c434011140e427fc46f6809a71f33e236341eb23ed611723c1143c8e8483cef239d63e1f41616378290582e4a5842697921290821e1e3ec803882c5c812c8fa58c3c8f8790c74a16403fc98764287f11858dd0ac461388c15112ce1e58210b488967212c641528267f04ced07008dc00 12 5 8 9 2 5 (i - 264) else
  if Nat.blt i 312 then dagLookupFast 0xcc7c82c61be4ac98b16cf5a95054273853803613603411eb1a21a01050c20c0025020001 0x20a59274b08251d041f9391f400124dc1d03412017c40cb08ad670f2c205532686c50d64a12c14157280a64f4fc9d9b9363626a4a4cc80dd2c9b858366ae6c14cd6a19a43f33a76634dcbb1b16c292d04a58884a790036150041451414990220683c9f0587a030f3e61e68c3cc882d8605aee2358c467b88ce7118fe230ac460f88c0f14b9a0259c7cb104d5d0129e3a3a4366e498db159062382827038e980952c92458c52e78f9610129e3a4a4666e48cdb249862382827038e9e0942c92158256784a419035a209ae437544aa9919c91288e8231445de8893120d5841a148296104a120a82412d0494f50b0fa3107414b0825490541209804307a8587c910392094 12 5 8 9 2 5 (i - 288) else
  if Nat.blt i 336 then dagLookupFast 0xa814c681d009e32d232c42844e299aa9a412788c31802e24d0908c610814c19003 0x29c6c535cd012c209362966c80a08a539a02584126c82a0904b820968400228001d03412017c40d04805f105c1e238241d0282df4a6341496041ab252160a3a31463e46eaa80515051b236284021a875fd05bda0267414b08ad09041d2021f4041a51031010420659274b08191f0f212023f418779007f2006a0b0943ab082d4905c120b80412b0814e9011b2012327e6c80a089f39a02584126c8196103412097c40ac04d101000413c0640c82868e50d0fa061940cb0854f89c0c2063642a48819611a9f1381e 11 4 8 9 2 4 (i - 312) else
  if Nat.blt i 360 then dagLookupFast 0xde7ad33a652b933f61e4126d6c9190311620b1549a364427ccf093b1e83c06900d 0xadb9a07584306c8ae0915ac2395142a6c81a090c38215684002281a0902be23883c3d0483a04b3be966682cac083564b22c1634643afe821ed1c35a0767432b0820e90397a071f40e388ac5903872070a40e1081964abac2064b43a7e830ef0f17e481fc0e39878591c079510a470128756102a92088240b005697d042c205414106c81c9cad91a051540a14814111c412185840e8481c28ae1b207822b6e681d60ad28a183640d04821f102b02065140c8284ce5031b2063040c32828d9032c2183e2ac20819610cac95758430968611d041f83a2f2aa3f818709a0b200092a80e81a0902be207640725c81d64a8ac161592c0b057d5caf2995d432b27e560dca99b1522906e2a00c28998215000 11 4 8 9 2 4 (i - 336) else
  if Nat.blt i 384 then dagLookupFast 0xda8ce6ce0cc1c82c61b0bac28d08067c27447216e268360458450434e2291c318202b001 0x20682412d886d910028a00394006c800c100142065140c9281905099ca063640c6081961032c2083e40cb083164beac2084b2f886820fc269797b272f43f81871000b9791640d0485580c62c98a58312966211cc3a19863f30876130bcc08f8041c2902e4d858bf8797e092f00e5dc150e4120b68438b012cb905052050443ab082d4905c12095840e748082824281725808e5c5c69115c60462e40d04825b022a81341440d04829f102b46202e40d04815f115b20442e4110787a0902be9757c2e8d081594b9b2170612deb0548e8219716e0a2da084cc09014120258404a280905049b205204022a80429008220682404c80f4b903412097c4110787a08b5be2057540aca5a904b49b163200782b80028a38223988 12 5 8 9 2 5 (i - 360) else
  if Nat.blt i 408 then dagLookupFast 0x8b5c5060cf0037f0be0dd8cea16e3aa691da8833579814a4e4a41b50d045c62830e302280c2003 0x1044123474404e6815b102b1a0858468a481481028aa050a40a0882e09034120c7c410d082180aaa42001a3223081a0904be2056040cb0819611e292053e40d04821f102b0200413248064479032c20859c3cb08154d02a185115c1c1463c11064199c8233500821f4ccbe2086d32ed28ed9504309966032ab85bd24b4a2a0d432b08459104a9a00502f3283f80871068b93b163261c83424c80398e06414e6829bd0535a0c67434c6829450ba0a1a394146c828c1051020c1941210869610d292133309ea260d04c59ce0836414624e8c10314a1a2140c365f465030ba0a134341e828251d02a0a8242c72824710408a0807412d68296104a12092f42c3e82471048b20a82412e086c450003a0c82410e8821ad062c2343a4105e8307d040e208164100e829610d412346830a208196103292063342cb0855250b1b2151c42a2c8201d0bac9835842ca68593d06239823ec0c6c4e4c1000d97a1940cb081a09043018010 13 5 8 9 2 5 (i - 384) else
  if Nat.blt i 432 then dagLookupFast 0xde6bd1ba1ba0ac790e88488086182264f6216206016005845424482312011c204c040002 0x23a7f412b081509039d202274042a82e0f11c120581ca2fe82df50130a0859312b08151cd7a320b432e684814fcae9d20b0b35c1482c24ae201a780344c85c924ae210542f3563e5385a05c11a680404e868570cc2c171412b6746b0dcd51b22b272b64014c56000514d04417048256115a12020a34e6c699c8d01c1a973350c680967202c1a557404a68090ccf9d197373106c5c0a4b31005215c021453010d0331a236342e680960d02aa093644704809d105c1e50823470282df4cfb423b5930eb0678f90339a066f40cd8819acabb520a5f47ab6819450320a133940c6c818c1031420619c3c3082c1d1d01a1658336c487561054123460412b0825251a1f2083d4125e8307d048e209164121c8201ccc5221840 12 5 8 9 2 5 (i - 408) else
  if Nat.blt i 456 then dagLookupFast 0xd55698b38b9c0ca2602ab29580aa1502a5191696eeb1314a09e34c1a5091886352940db80b2002 0x43883c1e8240e811cd7d1cc74c566040d591cb581c8521c75040b824095840a824097c409680e14840007406821c37880e604005840b83c238240e8140b7d1c574c226040d591c4581c2520e0262068320582204812037d1ff781fc741fb651f8601f65c1ef591e1581dd561d2521d0431ce3e1c63a10f2705c150060a1c1044027c1bf4041d7f4277c41d5f40c58408424082f4081c408164080e4050043a7f40b7b40b734026f41a584074a40c424083e4023640230402284021a41d7f4026c40a584084a407424083a4021f402151441440881c537f40b7dc237b40b6dc236b40269c406740b65c506340c5918c584084b4084743843161424023f1be3e40c3b1bd3a05b2f1bc1fc051c40b171431640b0f1bb0e40b0940b054135918b58413534134fc484a4024743d43c1e3ec0936c403040b2940b1b19c5918a58c1e4bc1e47c1e4316042c403fc553b05a2f1b91f0051cc231714216c230fc2309c230543a824097c40560406824207c0592e41d584055242b59c54584055319b361b7821b66340e5d1b55c1b45a40859c5358405531b252c525140543c51411a53f1a33b19a3640e2115f2005815c040a40e051410440982420634055c40b5840b3640b1540b0a40b0440b8240b8041d7f40b5b4095841c49408424083a427394022f4021f4021c402164020e40b83c2382405811b280c527f40b654026140b5d408591995840543175414053f1673b15e3a40b371b13640b29173274022540b2105715c030a40b05140044068240274 13 5 8 10 2 5 (i - 432) else
  if Nat.blt i 480 then dagLookupFast 0xae745a62ca2941245ee3a3722e41c0b0843e804ad9321e83485908310020013002 0x103412097c3248081e0f0f411e07c40aea77ce0ef1b1d9a84471875a0903b12023c8374072968eaac1da82400c704d70ecac41b518368304ce8ea1b1c9200c42b00028e18241ba8400cc80110ead81d5583ad0681a08ea4021b644005e8007d000e200163b90787a0907409db7d3b0f075d972bae20d593a6b08350ce41d1c7380c22b80028e1020602e40d68882b8e8d320e924171d03a2906c120d7c41a8217cb9068521059c3cb08420f0f4163a7c39e908e620e53923882430b081a090c3e2156840d0480e00e53e1c97881cc08016103ace1e58 11 4 8 9 2 4 (i - 456) else
  if Nat.blt i 504 then dagLookupFast 0xd85d42d40d02d00ce1ce09f884d802800746686642640621585523485461349112084004 0x1f782827028ed64f4ac657523ad587a2110c311f43c3e5487d6d5035a20eb24135c86ea8f9d31f1924771c7c22905c31de7e41af874de906b5a0d64396c483525069ea0d2f41a3e83471068b20d0e41a0e829cd0333a0663414be8696d0528a064143472828d90518206194142286835052c21407415047b0f50497a161f412388245904b1a0a5843046824550b06a090a415048001cf45a20682412f8861a100039e30640d0482180aa082068242cf8859c10ab02001940cb081a090a40209644007a78cf10017a001f400388005905419ee823db007adf104b69ea683d2c879d85052e910493cc7a794e431979e41fc14387105906879e20740504809610128a093640eb38796102a999236 12 5 8 9 2 5 (i - 480) else
  if Nat.blt i 528 then dagLookupFast 0xb425986c45601ae1522a3eb1c175cb14d4247943729a88d025a72d0158879a26b130061c094002 0x40a8240a5840a36c2e140780220d220771442b0342b5920b584118320f8220e7c41b7920c75c276040d3716e3620a2207614c5a8322782c2a7d2257cc57792217521f60c595d21d5c21658c5853214521d03716c3621324c5821111202101f0e31e07514209001e88241db1440ad402aa201a840ba6c23a444095c40901f78c1f58340a82407801dc7c4106843864402602075c40b4940b3d40b3940b2f40b1f40b1c40b1640b0e406831ee82c1e80c1e7c4066dc1e68c1e6440b6180b5dc2349c233dc2339c232fc231fc0b1cc23164400fc2307c2303442b440e9e40d8d40e8641d824407c4037b200781fe7443e638135c40e5840e5240e3a40e2740e1540e0a40e04440b4440b2403b1402a240b9e4028a40982405781db74420631cd5c40b584025640b5240b414023e40b2740b1540b0a40b0440682441804027440058400364067b40a5844172202734025920158200574025341b371ed36406824027440b83c23821fe8140b7d40b651f3591eb581fd561d1431cc3a06515c030a1c504440b443eb140ba64028a409821d77c40d6840b6440b4140b0a40b0880b821f25880e391fa3642b1f80e03800001f973c455bc4058402534023b1f1371ea3680e21c2203c010040a824237c 13 5 8 10 2 5 (i - 504) else
  if Nat.blt i 552 then dagLookupFast 0xf09b6f60ea2cc9676c0d269c9165fb3f07c2ecdc93545748e0d49732a436024804 0x41c58422410892e40a0ac5b8242779c41602265842757420371753681321c461f0881420e0021b5821a5808714219820862e2240c2230280bb4813aa8138a218828137c813741d1588133922236813248131f0851420c00c1e582206ac4258c41528134b40e1d1741c40958410524103a40236c2382402792175881353c2a5240b371733640b2521e00406824066c0e76a0815042c1f42c0d0802e07f5021b2621a142195807e2e40a82409584090a41a0842c8321c8241b812187d2176440d5916f58112420e54007d2e406824057c405644003907c2e4000d2120c4000341183c1e82c2a7c8137981375c2a5c40d372153607b1444583c1e82c39744445844352406824057c405644003907a2e4000d2120c4000342283c1e82c467cc4664813618135d0792e40d01211004065820b44c2f2e4110d 11 4 8 10 2 4 (i - 528) else
  if Nat.blt i 576 then dagLookupFast 0x8e041ae044fe2726b59d90ec616303089802aca54129092527113329714b805c02b19298560015 0x241822407b23f6b17c5823c424003a08f2f8001c237164000e23e004365e436064365a4363840682403808167c23c6423b604005c40058400494002f4001c400164000e4000044859c1e584194b4193fc352fc0f1c1e30040c59c1e58408534084b17b36c0e1c234162365e4477223638406584068223764235604005c400584004a400424003a234264001f4477244638406584053e40859c1e58405532323f4003b1793621228400212310d248592475824557244532424323d3b19037178362152923a211df202391f08e152380d0080a23305230048118240073811588135122c368118240073811588135122b364068222c8022b6881183c1e828137d22e7822d6022a582b8592b3582b2572b0532ab4f2a54b29f3b2923725c362142124a1d22f1c2290f0e30d08b030070021c824067dc1e7cc5b5f42c5d40659c1e58c1e4640643c1e42c1e410e9404233f80b3b08a2ec481fc440d20f0ac230742c05c4403 13 5 8 10 2 5 (i - 552) else
  if Nat.blt i 600 then dagLookupFast 0xe80de5dc1c8ac42c40c21c20c01acaaa19c77ef7e060f4103e134518e14200a000000000 0x256a88138440066400444000224f82254828137b813788136324e5881323813158000a4000481300251b024f942515824f8225283406822508024e644003d1e33c4002f4001f4001c40016404624068224c7880e604005c40058400424000d25b83c1e8240e8125a7d25778255652535c40d5924d5840d431c83a1c73809115c000a24b0441d7f4087b4086b2416340c5840742448414083a4082f40c2740c1f4081c408164080e249044065917d584064b40643c1e42c1e4141d3f40c3bc1e2fc1e27c481fc071c40617c1e1640c0f80b0542b5840e5b2465a41d58405524031f40882405802405b40858405414053a8163940836405274001f405154080d4050a40504406584041f4088223f5b40858449452434440542419394081f4050a40003 12 5 8 10 2 5 (i - 576) else
  if Nat.blt i 624 then dagLookupFast 0xba0b24aa4a249a49819618e48458407867427407217016e16265093102461c41a11a000d 0x41f5926f5826e4f1e31c41959c3b58418531923640658406462634444f1144a5e2695044d3c44c2244e2244e4c2697e2653c4122a268224105844a4d4103644d334081c4065844a5644c4e2654a404364041c4063644b07262142611c4063644b372633644a35260314041d25f1c4115926b5826a57267532663e4003717a362642425e222905928b582885727f5327c4327a3f24d371783622a290e5272702526d2426c230931525d0d0090a259a82548c252824076223e3c81102258a0813841ca5a40054251582498240073400638135c2595825851256418133a250361c920092158000a24c04 12 5 8 10 2 5 (i - 600) else
  if Nat.blt i 648 then dagLookupFast 0xe83a0e4745d0322b92599060465d904d921408d3340c12c4a12809106001 0x2853c2845828223095152690d00d0a282764120c4535841228412034120028782286802837e2723d2812328022094152670d00a0a452064505845255449364510a42c8227e7f40858400464110a4500827d0641182404774115827b554083627124276542757e2791427476278584123c2761427536274504127240682404802777c273782727427160400584003640636 10 4 8 10 2 4 (i - 624) else
  if Nat.blt i 672 then dagLookupFast 0xb45a48a409a59819809619039008e18e08266ea6e04f04a24a046242224f22120102f001 0x42c5b406584064615144411074118229c7740f60411584005540f3e4083629624400a429c7a29a728115e29522299222996e29aa82943c2982281348406822967c81374295702946c4001c4118329e8229d7c29b7929775c276040d371903629324150222897f2877b42c6b411672525940c5840f4941f46419452913e4112f411274111f4111c4110e4110824f8228e3828e6644f10413584063e4065917d584064b0e7494064726f46c3b4528f3f28d3b0972f26b2728c1fc071c42c0f42c092847a2515828a82400634045f28958286522835027e4127b3d2503622c2726e24273230961526a0d00e0a45344 12 5 8 10 2 5 (i - 648) else
  if Nat.blt i 696 then dagLookupFast 0xe126d9b3d980fb93d6365ad10e7c63e01c56b57552a5a91c882637515b090e3c61d08d88492012 0x28e5880b3080b158040a28d8280b452b64480b2f80b278041c28c5841143c1e3e41337c483641331c482f80b2d80b29c1e24c101c4111729e5928b58c1e43c5d3fc443bc1e3724736c1e290e9272b7252b52109c152b40d0150ac440541059c4258c2c528134f8134b40e1d2451c41182410802ad7741158411414103a411394083642227410154100d4100a4100441083c2882c2c80813712ac6f8136d4105d29d58c2a39410372b13681335c29338133141021c2a1f25a1d2441c8130fc460dc2c03c0c0080b8280b7b811742a77280b6328a5824936811278132481123811158110d0140a4000480b824067b40663289588113a259368112781123811158110d8060a8110480b828138029c58813392ad36813308131f2581c8130d8130380000811832af828137981375c29738135dc295b811592ae5881357813532ac512a94a2a6488133b2a43929b3728836813212571c22e0d09b03013002878280b2380b1580b0d8040a81182813738135b811588135581351813392863681303800002853680b1680b03804002845880b232a82280b1580b0d8040a81b592a75881357813538133b29a37283368132109a0301200811832aa82813818137d2a9782a6768135d2975927f588133b0990300f0080b8227e588133d8133a256368131f2a20045159c1e588134f8134b4001d2431c4543845455449362a277411584103a450392a13840536400244100d4100341183c44824107d813792a4778137527c58c5c3d2a33c4113bc2a3a255372423681325c292481321411012a000 13 5 8 10 2 5 (i - 672) else
  if Nat.blt i 720 then dagLookupFast 0xa91d406909461a01cf0a7813068e53c59ccae226f13705952c62620af8d68a98e35b952c3b800e 0x406824097c4187444e4c2cb76412442cd3c2c82244e2244a5e2cb5044d3c44a6e44d4c40658455562c85244a4e404364041c40682414802cc7c2ca78416742c9604005840036400242c7222e3832e18241b812e0802de7c2dd792d6782d4742d1652cf611d3581174140d3f2703d26d3c1e2361122740d252ce2309f152c60d0170a41083c1e82c2c7c813712bd1c41f83c1e82423a841b3c4005441b8240073400634145c4235841436414154140a41404400664004440658406824057c2be38406824147840058400424000d2c283c1e8240e812c17d2c0782bf65c395c40d591e2582bd5640d4309e15c000a2bc043058330282c4d813007dc57792ff782fd742fc712f2702f16c2ec5d2e4592c558c58572c4562c355c583b1d2361161f2bb1c1110d09d030160080b7b8137080b5b2915840052813284001f23e1c8130d813038060041081c427f4107dc287b811792ae77811752aa7341165c44634115929058411434103f4113bc2d3a25b372483681129c4727811252b92481121c2d15c2d0dc0d0a41105c2d0428f824067c80b5c2545880b4a4064180b3680b2780b1f2b61e80b1580b0d8040a80b04 13 5 8 10 2 5 (i - 696) else
  if Nat.blt i 744 then dagLookupFast 0xbc170a954a8904e7d7d2e14b28c910a20422841081c51dc3803b8700e00d018003 0x2943c2e622406b42ebae41baa2eaa62e7a22e59e8118a40d582933c40d36423b02dfac2daa840aa41d68241f6641b5e4093c40a6644f10406824066b4066726f664235f2e25b40658406494064540a3d81c394062f406274131f4061c41b82400634045f42358409524143641427414154140d4140a453662df822d9782d7762813d2803c418230a2152cc0d01b0a414a826e3c2d87a1d5582d858282230a1152cb0d0190a2dc822db74400632da582d9522d7502d3412d03d1d43611827273230a0152ca0d0180a40a82409802723d2d523409154160d4090a2d3a840066400442d206404a82d0762713c 11 4 8 10 2 4 (i - 720) else
  if Nat.blt i 768 then dagLookupFast 0x8e340b5d1ada767333057cebe055527993448a82fb13a080e4002000f082e60e40510280102004 0x2df82c1e544233d80b1580b0d8040a811832fe82813818137d2f5702f36e8135d2ea592de588133b2f9320a50302100811b440da5813a2c2ba040d85811828137b813788135b2dd5881356813038000080b7b2f47280b632dc581da36811270200a400734005b81351813392db3680000c1e584067bc1e72406632da581d936811278060a80b828136c2e9582f736813308131f81b1c8130d8130380000813738135b81351813392d936800002d8588040a2f458813538133b2e8372d736813210a40301e002fb8281375c29732fa6c2f96a8135dc295b2f858813532f6512f54a2f3488133b2f0392e7372d63681335813211d81c1190d0a30301d00c238281381c3a782e5592d4588133bc3903c030080b82813742d3588133a81b368131f2ef002efa02ee5a80bb4813aa813a6813a2813a12f0a02d1828135fc295e8135c1d7588133dc293c813392bf3640d2481323c29222ed002e9a04007e400762963c2e8a02983c29922400a42e97a2e87229522 13 5 8 10 2 5 (i - 744) else
  if Nat.blt i 792 then dagLookupFast 0xce1658f2078e1c325d26a252f1960c98e2170e18323f91f06ee565924f10cc8222bb15044b0012 0x4155e3173c411824115840836406824097c415744065841659c3b58415533133642c83c3b8241b813167d3156040d5917f583143e3123c37c5937a583775736553360433523f34e3b1e1371763611b290ef273442532f2332c210a8153190d0240a3110530b82c1e63c405f4385dc665bc3b5840653c1e52c1e514113bc1e36c1e2743821c1e15c480dc070a43805c655840a584105240236c408230d58c3951c39393083681331c2c301e01cc3a0dc3a03c0100151444388330b82c64601502244583c1e82c395c0a71440a8240a584093641983c3b823087c418751de36c638330f8230e80c627d30c7cc2c75c616dc615d30a583093930736c58312c4302c32f1dd1c11a0d0a6030230041db180bad811aa423a9c5ea8811a62fea4811a12f8a0c239c80b8d2e3824108041f7f8115c1dc58811418113dc573c811392c2368112781324c3922811158110d8060a811042e282c4044c403c80b2f80b278041c81c828041c406832e18240681c1e80c1e7f4066541d6180b5dc1e58c1e414233fc603d30439c1e36c1e2780b25c23233031fc1e15c480dc070a80b052f7a080bb4813b2813a28139e8139a813992f6982eb8281d778135b3015881356c2954813528134e40d4dc294c813391db368131f2c11c8130d8130380000c5f8241b75c2973c295b81159c5e5881357813538134fc3a4a8133b41b372e03641b212c01cc2b0dc2b03c1100 13 5 8 10 2 5 (i - 768) else
  if Nat.blt i 816 then dagLookupFast 0x841c185f4ce0d655b10d880c2159426352468474201f10e4a6852f28ec86482850f280b8040001 0x4118241158408364068242c83c3b8241b8132e601e55832d464177f4177b417734116f4166831e6641758417514484d4173a417364172041112406591835840653c3b514064fc3b4d4173f4563bc07364562142c1341758416524153e32858416584154e41536415274151c41515418114150a41782416804156041658416494194541636416344162f3272b41524326224161c41658415364151c4178241560416584164a4161c415123241041182322734115840c36416364162f4192b4161c4160e4165841536415300f42e4150a41649416364162f4192b4161c41659320584154f4154b4154331f414163731e364153541531415294151d1821c415170f3154181331b11c150a406824197c41974418604195841849419364182f4181c44859c3b584195331b3e1553632b5932a5832957325533234b3214731d3e1e4371813611d310f22f31c2d31a2b0251c31858 13 5 8 10 2 5 (i - 792) else
  if Nat.blt i 840 then dagLookupFast 0x8524091ba6c0e536a80d3089614911d3ccce6603209900b4a4e6232108870a304151898838a00e 0x406824187c4187445a70406824157c4156c4096441983c3b8234c804187d34b7c34978418753487441865347611cb583464a345411e63611e2732d200aa1531c0dc120a4067f4197b4196b411674195841952416494193a4192f448274481f4191c4190e411084065915758c3b524064bc3b494063f4483bc3b2fc3b27c671fc071c4480f42c09406584185233f5034162406584185233e504133633f4041336419824188033e7e418633395f418584184a41841418364182c4182733a23418154190d4180a419824187b418584184a33248418424180a33b364118233a73411583395140836406824187c4186833550400071e30645a58459364582f4571c406584575641959c3b58418533364e33536406824187c4186c41864416584151c4150a406584154a41659c3b583324a415433310a34359342583405733d5333c433383f33737153363343033329330270a91531a0d0260a 13 5 8 10 2 5 (i - 816) else
  if Nat.blt i 864 then dagLookupFast 0xd21ce2cc1c63b87b80b61ae4a45a40a21a017186a36816044e94a244326f2411e306c003 0x45d7235e8c45d723599c45da83589435c36817823558045b3d2d5230ac153220d8050a359364118235873411584083642c82408581204a0f6484110a35572415a84118335f8235d7934c7735b7535a733576c411653566341159c6958354573535341143c683a1e7371863611f290f52734725338230ab153210dc130a40a824097c4097440a5840a59c4f58409533503641a83c4a8240a8140a7dc686840a59184583513e34f3c406584155234d62406584155240a824097834a764096345c5f409584095640946409412d53d4093640927409154190d4090a40936423584095234a504198241580418584184a41541418364182c4182733a23418154190d4180a2d5a445b9c45c7a 12 5 8 10 2 5 (i - 840) else
  if Nat.blt i 888 then dagLookupFast 0xe6ce60da6ca8c05c00bc2ba1b62b60b41aa5aa0a81a80a6188f5f54e84a23e638315200a 0x40a82409634155f40a5840a39409364092c4092736f23409154160d4090a40a584095641823409154160d4090a40a82409804183d4092f4161f4091c409163741440a82409784182337111416034187e3712a36c3633b7e36a7236d6236c8033b3d0b12f3281f21a1636a583680a817824097c36f7845e5c36e5936b5833a563694a367411ec361252733a230b0153270d8050a40a83c4f8240981376803757f409653536140a5d1eb58124414183f3483d373363722c1212737025366230af153250dc0a0a3160540a8240a7040a6c419674174141a3941a1f42c1940a8240974409584183d409274161f40a154090742c82408584111c40a8336482409814097d411614095918958409473634640943121424183f33c3d3231f4090b3620a42c093610742c821e85940c5840f49411454112f411274111c4110e40908 12 5 8 10 2 5 (i - 864) else
  if Nat.blt i 912 then dagLookupFast 0xbf15f06f43705b045802b855639f64e8a512ede7603b01c4accb6032b28dfe58b1b88c0c508014 0x3286a38f2e412482cd482cc7a4167238e3638d2a38c224108240f744105840f522c92f2662e4081c3881041f5841f3640759389583883e41183392823907c41b7938b75c276838a602c65125d5040d37194363872a42b59c6d5841183c6d82c6c7c41b7981175c276040d3719336385223fd833f7823f1803f07d3ec7c3e9793c7753c5653c2613c1603bd5c307552e453292522c55125c50216411ef3718d36127290fc273b2253ae243a12339422393200b6153860d0280a384044194540a2f4172740a1c3810841a7f41a7b41a734116f41a5841a514484d41a4241a3641a2840a1a40a6c40a58419454172741a1f409084346040958409494113d4092f40a274111f4091c40a164090e40a81c6a7f40a7dc4f7b40a6d3646b41169c696741a65c4a6340a5918c5840a4b0fb49419473434542c4340a3f3823e41a3b3803a0b52f32b2737f1fc141c42c1741a0f37e0e40a0937d0842c0541a5918b5841a53c4a514134fc674d41a4745f43c163645f2941a1b1ee5918a58c4f4b0fa49c3b4734245c3b43c4f3fc4a3b0b42f32a2737b1f0271cc3b17c4a0fc4f09c6b0541a8240a7c4000840a824097c0b32e4000d379823786334c5f41b5d40a59c6a58409533765237551409433543f40a3b1ed36126273492341b210b2153290dc0a0a41b05 13 5 8 10 2 5 (i - 888) else
  if Nat.blt i 936 then dagLookupFast 0xd01822f8df0b6942e17420822d717b2f054a9cd3826146680c9e90314c1cc03800 0x4108240f743a76b4105840f523a6492712f4051c40658411593a4583a35715436411833ad823ac7c400793a8753a560270513a25040d37158363870c4107b43873438634105241f514103a407364073042b2740720407154070d4070a4070439f3c40653c1e5226f514113bc1e3639830c6d27438210b81539e0dc070a438054108239b6b29649410362942f4051c4388239b7b813522944a4071c43882c6426407004593640759398583974642b59c6d58c64423a05939d5839c5339a4b3993b293311cf3026d2f1df1c396163950d0b7030290041183c1e82c2c604067b26b7a42c5b406583894c4111146158461364601c4118240f60411584165140f3e3913c40c36 11 4 8 10 2 4 (i - 912) else
  if Nat.blt i 960 then dagLookupFast 0xa23316514918e505a083f2786e11c035351a94d1920332e4d8638c016220c0b801 0x3bf583c0824027940b37195363be22409a427272279502787a3bb14409ac455a046488277723ba582e63c33b623b814272723b7363a7222e69c46394464722714840682414803b478406b43bcae400aa3b9a641ba23b69e3b58a40d7b3b37a40d732707240d5840d364067426f724381f2966a29448438822944a4071c438833b1823b07dc39743af6c2934a26d484067b3a47a42c5b406583892641107411823ab7340f60411582725140f3e40836279502787a33b623aa143abac462a83a6882777a272723a9363a72241250 11 4 8 10 2 4 (i - 936) else
  if Nat.blt i 984 then dagLookupFast 0x830c1820c10227a3b7adb82dc06d0b681a48d01670b3056987fb38395389c64831768154004000 0x3d52e3d5483d4443da803d7783d6413b82341f223d31538f0d3e1b23dcaa2196b3cd6436b623b73d4073c0bb2f38e1f3db163d2143cf103cf10281723cd583a72238d0c4537245372412483cb8245f7c3ca702984a280483a7343c9288111f1f41c12b0d0ba03808003e8b43e7b2409ae3e4aa455a98118a4187f2ea7c2de7a3e3772e5742d472218631f35812a413b63d3af3c3d1363d02c128273ce243cc233c8220b91538b0d02a0a811044118240a7c2d25127d5041a41405364100a42cb4409ae4108a2d17b27c7a40963217624085840d46128423993c4110a411083c60640a8240958409364633c2e6228110c411b4410a63c4a4400a13c39d411824107c2cf5127a50408363b5243a522c270cc2d8240f75c6874c39738116dc27644105dc2d5bc2d5840f53c68528114b4103b81131c27301f01d1961c8110fc4b0dc2703c0c0040b583bf44 13 5 8 10 2 5 (i - 960) else
  if Nat.blt i 1008 then dagLookupFast 0xd22cc395c7ad7434583c43823423212852802802231e21a21a01620c5063041040040002 0x40a824097441182411584083640a833ef8240979409754096541061c68604095937d58409573ee55409532d45140943217414103fc683e3ed3d409371993640929101273bc253ac230bd153900dc0a0ac6c04406823b4803e674400584005240041400364002740023400154000d4000a400043b4ac4659c3e55043bb441ba640da53eba440d8d4008941b86423823ea804097c3e474455734025c41b5241b512e05041b4141b3641b2741b2341b1541b0d41b0a41b042dfac40aa4438663cb443e57e3e1363e036453223dd363e6a43e57e409503dc363ca223e28c3dd7e3da1436d403d9143de7e36d403de403d8143e0a43df8c3dd7e36c403d71421b6a21a620bc2e3d8543d9723d854 12 5 8 10 2 5 (i - 984) else
  if Nat.blt i 1032 then dagLookupFast 0xbd26e83b516bc6aa166cf83620427f096a5590554454054434b18b9d2b0ca81261094121106480d3000d 0x10236280982408be2041a1022b880b58405a3202ceb07c188115b41d1b20400d022b081052177288a854100a6c809584082920410901e7c80236401142041fd014b081052408212008d9021024057f4013ca045646c4b080757176a98a8149022764043a4059b86b8d9016424030d20101e13a0c8170582a812053fe105f7072f3841751e2ac8d81630c2ae2ec5314fa960a8fc8107d8413b10e9d07ecdc35a6d8412520392610484258404060120080201d103f40c810524011b2046c87e56080aae408d68fbeb1047523e8a54164aa0464705b203c08c40cbfa045f05c6f62907a41635a0297d022b882c5b1afad07d565018b080f4941c23204514740888114241d9f0ffce90225e811274088fa044710222c8110e408840ff81909ef42e2ac80e4220e1b87f820806361fd242018d873e548137b1463d20b18c7f2bc813581cf2660edfd00cfa29e7c170bd8a2de8438d784f5f4162ee1bd6d00cb219c584032584092500c8e3b1461d6a28e751303c848233f1fd9d82f8bc7244e3f81fc038e61b4590581e82c09c1183e1b80d00d04865801da3c201961022b23f35816dab8fd4d900cb08067b1f9bd20b16d03ab03f6731fa392045647e4b03ea571f3a9a038dc3346c811b4407c50badcc53ae481158406aa8b954501e7d8273c4041b0ec0907384480a824053fa029ed014d6811674052c2029250228a80a2f40893a0687d0143880a16 14 6 8 11 2 6 (i - 1008) else
  if Nat.blt i 1056 then dagLookupFast 0x890c30df52f81791b8a1b0ad42690b4058cac22600af856c8a68485a194b2e3711530988254009 0x7bc6c41e381ee9b1054090050442073400ae107d6883aaa3dc374049b1068808280436d36429b9106d686d86d00b8220d3c0f35646d6b00c61580005088c105cc003db59404ac089108446740c51420aa60f68d87b26c3d81c400ac10592482a663d71d4048e0f5960824283d5361ea0e0f4cdd0126c412282089261016082eae4144e1e91b8dd0d88264241003c0080608e088430241c781e8ac8dcd60444864193a0620ae00c288300840f02c11c1404e07074e03d0591b92c613a0c85b0442c81c20bee0e5e484ef042677c20ae8f1d646cab18615717ea910913c8469c2f14a1109d87f0d825c3e40e1c2068904b0341860602c00416418d92090710300b7dc223e2045a703cd1823644162ea10167046b084047c11a3608d09080778231fc1186a0f8df0a26d0202581010a0440480a0081059c0f2c20420f03d058397440db8c04db4812918292f1519720347435e3880b83c11c1404e05016fb8396c406ac8d8d63052a58294a 13 5 8 11 2 5 (i - 1032) else
  if Nat.blt i 1080 then dagLookupFast 0xe3eee9b41b67da954bca48b06f6db2d4d2249004709bc0bd03f01d10e045101a70c08410108004 0xc2741910e0b0590244280220bfe0e5c7082db8415d1f82c8fb1630589e3004b1582560a8ec44a724403721c1b60e4d486e678413117897e1048443a3e2031d0d80e61043c20a1a0c90301780608e09016fb83e7441dac8de5630bea480682420c010a9d1000b08005240020a000d90004e800234000aa000350001480004808c1e07a0a0270387180809bec04de4860f101375c1cba404db4852d90135d406ac8fad6101a978294a4069de0a4e501a6e4343640698e0a4c039e5c80d21c148f8808730521b82903c0000202e0f0470501381405bee0e5d101ab237858c14a960a4e81902982382c32bfa08df703cf782363c11ada08d670d4b082353c2f29208d0d0047e20136c1f13e0f88f07c2b83e0dc0c0520016e026a3013391da1b400000861598709440dc2c04dcf0e2e50135b809a8c04d2485091013391f51b404cc0400390130d8000010d60861cef85775219b990c96f07cb243158217abe0e54f072964274a21324e0e4ec7d26e37736c2b988bfcc30ae421ff1c09786831c0c05c003e883c27c120e2045fcf900b79c0f3c608dd2016cb00b5dc11ac608d070467382336c1196608c9f0464782315c1186e02c2a023690139e809c2c0620a040f7013772143b40816c7ceb101352809a507f8da0263e4211c80989404c36026070000021591402e0a040ff013771f32c214d3602694866392151b404cce026610131f2100e404c4a0261b0130380000408146040723e53680998107472026250130d8000060fa0a026ea42973c1cade0f960850aa3e4371bb1b404cd7074610132120e0e60e84b0741b83a03c00802155646eab02e622805da404eca0274442582809ad8f8d62026070000040841e07a0b074f983974809b88be5203fa383e258211421075d87c2b0417021f02c214ce08363c4160220f2a8f7cdd0126c41b20 13 5 8 11 2 5 (i - 1056) else
  if Nat.blt i 1104 then dagLookupFast 0xcd3e50f14b789bb0d9a2a173e9974405d9f2a174369e98d506812f29704a885212619110272009 0xc374161b1f2022eb827604211b86dcd889e4480e5b40eac20154b084b182c52809a5a0387489a3901183c0f41404df70e0f043070809ae8fd96305207800004032c20216703cb080553402a18fd4d819c2b80e0a2250260b56488cb182c5317d27e0a8ec7e86c1cf302248e04203419a0603100408c1e07a0b066f881b79809baa034dc36c6c1081e0660a0fcd6303ca581e36c0f13c02c9703c2b8480dc038561ba0b0caee81d75c213a6079cc88ce581e63c212e61116c7e4b081d53c212961d4f70847481d37c299b2074a70844f01825c210ae1b8370361587404227410c39bf09ada44c6c225b59121a888eb782d59222ac60b14c884a444151217a790b12f0547640a391f89b6134c4564602041d0d98e61343c20e1a0cb030180020460c7df0481079805bae0a1d1022cb85b63408aee1cd6f046b080b57c202ae08d47046838403d4201be08cd9080538232742010e08c570461b80b0ac3641404db7058d98335bc272c10f8d90806a8401d0d90e21003f0821b84103c0d002040dc8786d0203581018a00c770a438810b1404c12041d1020b98725a4012aa02cd90164082736404c12041d1020b843f5a4059b2074d9022b643d5a4089ca074d9016b08115f413ac20d001014b0810524011b2008a3047048108121f4010f1fd004f243b5b408ac8df561020ae30153158a920450c44c828113bc169d10e8e50166e1b1364059484189d016420ca1521c86e0642b07c0880283c204160e9f2026f383a6cc14a8a034dc7dc6d82930 13 5 8 11 2 5 (i - 1080) else
  dagLookupFast 0x25804a43918d0e56122c0877728e231830ae4856989368fab1a542b2654089060cd51122133c0290001 0x400a7a0087437e398397c400b89191208c6708021d0df0e6109fd020fb8727c808baa04597084be811591afac20415e022a782d52408a1881cdc37a6d01129c2393c0449705a2b81d0ac1682609c020270283b591c12c60a54b0ae9480b7d405b28ffd64700b100e43c228ae00c2b0dcff8237bc1f3be08dcf046d6811591bfac201d5e022a782d52408a5e0b50b04e7c80b370de1b202cc707c5f83e28c0c8e60f85b0e8ff83e64408ac8df96100eaf01153c16a960b50b05a7480b370dd9b60f83705b024457fc273e910def07cf243177c273a90b5cf09cca40b631feac8df1630c6ae3055315c2961690f07c7e4623ec2d1d9184e840c6e1ba36c2714842c9f09c4a46024c2710917c801a02a45e0d01a056138148ba0984f58c0f292044ef0806d84027c200ae100370121584f5840329e079490227680b37c201b202ca70804e80b21c200ae100370ee143c082c203ba02dd7080e98237322db96101b3080c98236322d31613d6103aa785d52c2da0a044ef0ba75873394059be100d9016538402740590e100570801b8090ac200220b20f0df0481181805bee111f1058da81169c2eb461cd9e016b385558805a5e131260168f00b3fc0f1f0c0ceb0885f84427c0e0e61103b05a0082383c27c1610201046fb81e7c411bae181d1046cb00b5d0fbac608d2b0468382336c1193a10087046418231fc118ae08c37016143fb83c254120e204608f900b6d405b4c02d8703cc03035cc11ac608d250808f82346c11a2e08cbf0464f80b1cc11876100010d072806361fd1b2018c703c60810214030ee0787100c2f81e1541189c02c3f05e148100522aac20192f03c9581e42c0f209151007f26d81e3340318e078c303c4e81021c3b0fa0187703c3880617c0f0aa08c4e0161f8070a408028fe1646f6b184857c24298ad14b0909784047c2221914cfb0466e1b936c11988428bf0465b823290198e608c5d0590784a8241c40c02df7088f98446cc2034610183088b884059c11ac608cfb0467582327c118f8fdd646f4b030f57181298acd4844e864593f22c1d8814dc3706c1302908493915c948ac420cf152290680c8288a20b86558 15 6 8 11 2 6 (i - 1104)
def s66Links := dagUnpackGuides 0x224be284e2824b4e2865d4f5d3284f2c2794f2c25d3f5d228135deaa035deaa335d6cb435d6cb025de280279f2c025df2c4fdf2aa02aafdf2fdf2aa3fdf2aa335de283f5d32c06cbf5d3f2c65d1f5d6cb3f6d65d4f6d65d4f7935d2f5d24b3f5d24b2f7924b3f7924b3f5d2aa065df6d235df2c035df79465d2285e2835d165d28b065d28b6f5d6794f5d62866cb35d3f5d6791f5d679365df79135df796f5d32c1679f5d462835d5f2c35d067938f3e2835d065de28535d6cb5f5d36d135df6d035df6d4f5d36d0f7965d4f6d35d06fbfdf5f7965d4e2835d4f5d6fb2ffb6df36cbe3906cb35d26cb71d16cb71d26cbe39032cf5d1f7965d4fdf6fb16cb35d3f2c35d06cbf790679f5d26cb35d5f5d32c235d6cb135df2c035df2c235de28135de28035de284f5d32c1228f5d2f2c65d4f7965d3f7965d2f7965d5f5d6796f5d228265df7956cb35d135d6cb035d6cb165df794f2c35d0228f5d065df794f5d2284f5d67946cb35d36cb35d5f5d228 0x679628f5d62835df79fcf35dfcf6cb36df79f5d72c65d72c6cb22c679e2835d6796cb25df5d6cbf2c31dfdf6cbf5d60bf79e28f5d64bf7964bffb6cb6f9e2865d70f6cb22871d67938f36dfaa28be2821d79f6cb38f35d28b26928b25de39f6de3965deaa28b 0x281179d81709d2d3a29d3829e571630e980c8895dd3e29c22f345c997158568b6443a67d30e5a344da28cb3a9d12d0224532298d4cd9cd8b18cab68eb4fda7cc8b5c5222d31c58f457ae6936059345126bce045914d03075316582482220910299c5c326053049a1540261160859c4d3a6953489a2283282512098f4ca2641300590447a0890288002c59c04d02084302161802021128e802c60448200e086852a28a1480a000282131c2001062000f1058a2440420a10306102040030010200002000 7 6 s66RawLinks
def s66Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 256 then decodeNode 8 20 0x33ffdc38fe010fd92dd2c39f0c38f0337f0011f8333f063cf6037f0630f4036f3025f0013f0011f092cd202bd2042eb342ecc38eb027d2c38e4037e4c38e6337e692ce4008e4026d2c38e092ce1018e0009d2c39d3c38d3937d3933d392dd3c38d7025d7011d792cd392cd5026d300dd3008d201901c3936c3836620ce63ccc33ccc9373692cca9333633cc863736032c5018c5620c46333692cc0620c1625c003636f44b7c3eb7324bc92cba028ba93fb7c38b8028b792d36c39a9c38a963cb3937a9c38b1029b0933a992cae336a993dac037a902ba9029a992c36330a762b3693e9e630a46429ec3ea0930a1942a0c389e6209e62736c388c6378c9409a6338c0368cc389493794c40959339492c8c942926218c3368f0338f6208c3148d01e8c62636c387692c8993276018876208663376620846248303676c387e3248092c7f9337e92c766207c626763147a3197601c78633773147632636c38670307200c723147133367c386b3306d3186d6206c6336b620673146931a6701a6702a3693e5d3425dc385d942629325d93e606325d63e5e3365d62136c3937c383763c599373793337625563363792c5493d53037370105192d37c384d6364d0114d92c37932446244a3364492c4893c470374492c4401a44626376204263c410373f6203f32a376303d02b373363892c386263832a38026376203600d01c390201933c380263c3193702933026370201c2d633023282b93f290282992d02c3825029250192592c0262b020282293e17f441e01c1f6301e642173341cc3e183281a9301994218c381762702c3808f441463708940103341101c10633089370ac400b6340c3280b9330a92c08620086260262102c380392c0302603620020080101f00 (i - 0) else
  if Nat.blt i 512 then decodeNode 9 22 0x4a1705887fd49b7f527dc119ff05259fa49efe4085c17a27dc07dc1928fc0069f46257c1891f21a77c009df061cf05e89e262178806bec61f788685e219f78a4a1e8021f8806be2018f8804be201a78c023e261c70587dde018779259de49b705e8bd361ff4de89d961c765285d319ff4de8bd461c755885d461c74d265c1625744667c131873c06dc161ff1d27dc761c71d87dc94a1725265c749871c065c149f709871c24a170d265c2007704c42011986fc06dbb0196ec04bbb00d6ed87332012ee5871327a26d067bb401f6d0079b449bcc9885b14966c52673219b6b8629ae199cc925baa012ead259aa49ee9467ba549669d279a649be9406f32621e79259a249ee8126ba01a167806d9e019cc9e898e19e66d8858e61f639891981a1e380858e01f63804b8e00d638661910126440238e00763c0218e496cc987377018e2d87177319ddc66f77199ddc06f7700e6140677761c60806d82012ddc0398000dddc0277761c5e466779192de404b7918d5e402377007ddd2593261f5b46856d19f5b5871726245c40876d61c5b46296d0075b464f3261f5a4663694965a40573261fd8c6856302158d8716319b58c04f3261cd418715049bd4126750199d412595c49ed692635a01bd4125b5061c55003956012d500235449654064f5061c544011500134c92594e49ed346854649652d27b4a0215198714619b51806d46007cc80314461cccd8713349bccd267334964fd27b3e01bccc0213c496ccd87137012cdc04938008cdd25933015ccd259340134cc01d32310005e890d4a143527d0d02143407d0d01a4ad895280084a46952861cc358851c01ac9587d1c1a14700232219f470c9120021c7006b1c012c700231c61c43526d0d4a145d8851861c45d2650d01b434085121a144d87112019435871104964358710e0044340360161cb4804b0a61c3480790849bb4925906499b4806ed2019b49e88fd61f3f402100 (i - 256) else
  if Nat.blt i 768 then decodeNode 10 22 0x942aefd12fe93eaed90ebbf44bcd8faf363cbcf0e2f392cbde4c6f3632bcf0e2f4630bcd90abb63eaee532ed94cbb80f2ee008bb40febbf4ab9712ae5c3cba24f2e894eb940a2e694ab970e6bbf45b180f6e2f44b1b10ac6f44b7f0fac6943b1bd12d793eb5f0e2d7932b5f0e2d8930b5e50ac6029b564fac6c4cb48042d233fb1a502d0043b180a6c6034b370fac7930b2e50ac7042b1e4cac8028b1c066c6c38aee4dabb935aefd16bcc3faf250abc33faf00c2be936af003abc620aed89c0102aae70e62902bad0cd2b6027ad0066b4c388a64de2992cac64ce29f44ab30e2ac92cab64c6ac6378a7d12a6942a980a2a8c38a9e502a66338a6506a0034a82506a1030a84022a00338a7d1293c3ea4f0f29c943a4f13298640a640a29893fa4f0fa94642a518fa9402aa4e4b629036a470e65d037a30d028e033a300968cc38977d1289c38a264de5df44a0310a80034a170e284c40a0250282029a000a2809339771067d0109f4cce5d9359ec0de5d3189e70e278c3e9c4c627692c9d64c2749429c64fa710429c40ae5dc389b98de6e02a9740a65dc3897a4de5ec409a00a2689339780da5e6329940aa5e92c97cc626262098589e5f62097c0a25e0199764b229f4592f0fe4bc389624c65894292f1325633f92fd125403e92fd164ec3894710a4ef4493ccfa4ec3892e50a4c00e92d8862900e9270e630c388c00f2469378c24ce3033490ccce30f448fb0f63e63d8f80223e0338c0cfa3b0428ec09e300258c00663033e8d00c2360428d0c923400f8c00de310198c403a306208a650a2a0428ab10a2b3428af0e22a01b8a589801f448270e226c3e8240622300c88e4b22293f8258f2200428240221e03e827d1217324868c621ac388670fe1733e85f0e20992c8564ca0902a8240621200884409609f4482b0fa0a0288364fe0ac3882c0a20a00882409c0103e81fd15c1f4470710dc1c3f7064f600c388024de00 (i - 512) else
  if Nat.blt i 1024 then decodeNode 10 23 0x197fc010ff9e8bc20073fc019ff0630fe8081fc8097f87a270893dfc9259faa4f3f261e7e6c38fc9885c230ff847a27da935fb406bf6b0fb846247d4c42fa9287c24943c87a7790c48f95881f2b13bc84a0f90348f89e9de93123dd1a47ba330f79881eeb13bd218d7a4c42f4d279ec24d3d84a17a6331f4cc61ea0cd3d418cfa6318f49259e40cabc800e79e02af21871e680a7c87a2792642f2464de480a3c849ff08010f1867fc23123c34a4f86043e10085c23d13be61c77e028ef807dc23d2bb318c776c38ee9895d98c63b849676e94aecc09dd9a50bb461e76602be11e89d7b0ffaf31f75e02ae11e89d130fba27a4752318ea9259d4a4ffa231ef4c631e98085d130e3a349bf46930e88053c230e79501a73e019e79871caa4cf9561ef36633e54067cab0e39719b72e31ae54033ca80a384013708f44e1c069c8b0fb8731271e92ce30651c600a38c49ff0e042e1d871c400db8819470e019e10051c2803b84496802036df4025c080cb7d012efa01adf4025beb0e711012ef6c38c45e89bc0cf77849be22c42d99883b30c63744966cc32ad98651b880af664a16cec39d9c679b6b10b6c61c6cec38da8c65b38c5368198ece029d9926788bd136119b6c2314d84023b08ccf117a26a6348d79287a9a4b35c49fea693dd4d259aca4f75831f6a633dd4d279aaa4df53499ea6037c4406da7a4b35001a69e033c44679a6b10b4561f68a930d29285a2a4fb45021e8a632d14663a280af1161ce60c38cc0679a0a4df3019867ec40cf9267980ccf3049667693dce52639c80df30496e60636cd52599a989b30193e60632cc4629988c9730014e22042cb466d96809f1161ce34c38c6926f8d30e328194e4c028c992678d007324319e3493dc8866f8d30e31e198e3c92cc7806d8d0caf1a01b636329c6803388b0e31801a62ec3fc480858900db12496626034c4801f88a4b0017a260ec42c1d87186b0fb077a2616c38c1c06383b0fb0849660e62b005e8b5d80c703012e06f44aed87180b0febb (i - 768) else
  decodeNode 11 23 0x3184630308c606d1740ca2e81545d0268ba03317403a2ee1c80193c8b46791680de28819c5102b8a204f1470e22a1984540368a603314403e28e1c00102889fe8911588226b1f44563d88a01d12988224b1e44503d88b27911b0e222c9b801f4486f8850df1061bc96c3703c87f8850e40f21ee20c3903d8720630e40661cc9643762986f266007d1217c9643493d85e07b0bf0e217fa443093785ec6e007d1206e21c0d0288572590aa4f61449ac2894281b283037d1212b1bc0d63681a09108b10e07c9ec1d03c83a06107a4d60eca140f03c8372850680ca0780740f937820c630558a60ab1b41002782064d0440aa08806c1000c81ec4103407a06b19801f448038830058c20481b40102a8020130071060101940201980401b00802200819801 (i - 1024)
def s66Tags := dagTraceTags s66Mask 252 (dagTagBases s66StockWords 0xff3ffffffffe003fffffffffffffffc00000fffffffffffff8000003ffff000c03f80000001e03ff00000000000003ff800ffe00000000007ffe003f000fe03c807fff0001fc000ffffff80000003fffe0001fffff000007ffff800fe0ff8b2fc7f80ff019ffe0fff8007fff0003f07fff81ff800ffc007f01fff8e18e1febfffc7cf0f1ffffffe07e07f80fe03ffffffffe0780f83e07fffffff984fff 0xc0404088895ba10c186187060e1830c618e719c670c631860c10036d529003fe27b7beeef5ff9cf1e79e7c7cf9f38e7deffd9e678e739c7cf9c63fd52fc4c37b2020dddc1371aa955546372c5ce49715c61fb76e84a5273e5a1a4fe0db84d12927640be6a15474245d4a58b3292b49c95956c44f58094ab1d538e18e1614080a910b0a01022131090a5499094102504cab04a2a82c0a5934aad984b6d 252) 10 s66Data
def s66States := dagTrace s66Mask s66StockWords 10 s66Data
def s66Active : Nat → Nat := fun i => unpack 0x446f0000000000a8de000000000111bc000000000421780000000000a6f0000000001085e0000000002591c0000000004a17800000000000070000000001a89e000000000351bc0000000002a2380000000008007000000000034ce0000000002003c00008008823378000000000c66b00000000008c5a0000000000181c00000000048038000000000000700000000011c5e000000000310bc08004200062378000000000c4070000000000881e0000008303109c00000000022178000000000440f0000000000885e000000000311bc0000000006203800000000044070000000000288e0000000003111c000000000220380001000081447000020001028de000000002051bc00008000062178000100000d46f0000000010288e0000010022411c0000000044a238000000000146f0000000000144e0000000000001c000000000471782001800880c6f0000000000105e0000000000b09c00000000044178040000000c42f0080008001985e0000000000209c00000000008378140000000c46f020030911100de000060222211bc40008000442278140000000cc2f000000000110de000000000028bc08008000062378100000000444f0000000000885e050001400251bc0a02020004a378000000808106f000000801028de050100002250bc0a02000004a178000000008186f0200001010209e0400404020519c080000000023780000000001c6f028080800028de000000202071bc0200008004e0780000000081c67008004700020de010008c00159ac0000001000b2e8000000000164f000000000028de000000000001bc00000000020278000000000000f0000000000908e0000000001301c00000000042078000000000042f0000000000044e2000080020011c02002100066378400040000c46f0000000011d08e2000090022411c000000000023780000000000007100020500108de000000002251bc40008000062238800101c00846f100120100108de000040000319bc0000800002337800010000046470000000000880e000000000310bc00000000062178000000000c42f020010000188de0400200003111c0000000006203800010000044470000200011288e040040000039bc0800000006217800000000004471400300011185e000021000311bc4000c000066178140d00800846f020010000188de240060202211bc08000000062378900100008846f0200208000889e040000400351bc0802000006a378000100008846f0000a08001289e0001010000113c00020080002378000500000946f0010004000b8de040000400251bc0000000044a378000401000146f000080200128ce000008e00141bc000010500a9358000004000165f00000084022c9e000001a00051bc000083400023788000040004c4f020800000088de161000a00211bc080200c002a378104501000442f0a89a0100008de041048402211bc08228000023978100000000442f000000000088de100010000111bc40000000026238000100000546f0000a00000885e0000400001101c00000000062178000000008946f00000000001cde000000000039bc000000000223781005008004e6f00808010002cde040100000179bc08028000027378000100800066f0100a010009cde060140000139bc08028240062178000000000ce6f00000080009c1e0000000001389c080000000471780000004000e6f02000000001cde000000000038bc0000800002213800010000044670300200000bcde0401002002189c0c02000006f1781805000004e270308a00000884e0611400001109c08008000062138000180008c44f0000308110885e0000000001103c00000000022038100100000cc6700002000014cce0400400002999c00000000066338000100000cc6f00000000101cde0400000000389c080010000363381001000028c270000200004184a0000000000309c000000000362780000000004c270000000000885e0000400001181c00000000223168000100000c60700210010002c5e004300200398bc08228000023178004500000e60f0200a00001cc5e000040000118b408008000053138000100000262500000000004c0e0000000001181c00000000003378000000000042f0000000000880e000020000239bc40008060042378800102000806f0080000011ac8e000040020371bc0000800040a378000000000844700000000018c8e0000000000101c0000c000445178800000000fc2f0000000001185e050040002231bc00004000007178000006000146f000000c00008de0000010001313c48200000026278584000800044f1a0820200108ce063100600010bc00008260408278000505000146f020800d00028de044100600118bc2822800002397808c022800546f1088044000b8de040000000010bc00000000002378800040008cc4710001800008cde200010002131bc600000000221780000000004c47128020800108de2400512003389c4800a240047138104405800802f0a8880b001081e0000008020103c080001c0062178500400000c62f02000000018c0e200008000110bc48008184442178900145000842f0a8900900108de0000000000101c080000000071381000000000e2f00000000009c4e0000000001101c000000000471380000000008e2702000000101cde0400000000399c080080000071381000000000e6f0a00a01001885e0400000000309c020000000371380000000000e27120020000108ce0000000000109c080080000271381001000000e2702000000001c860400000000389c08000000007138d000000006c670300801000885e1611400001109c2c228000022138000100000c42702000000001c4e04004000093094080000000461380000000004c270200000000dc4e3100000003b11c020000000763780000000006c070000000000080e040000000310bc08000000405178000000000440f10802080010c8e0000000002181c0000000005313811040180044af0a08a000008c5e0000008002983c08000100053178800000000e62f1000080001dc0e1401000003103c08000000063038840104000866f1000080000cc5e210041000218bc0000000000316810000000026270000200001cc4a0000000001981c000000000030381a8002800042f0288204000185e051040800031bc08000000042178040000000062700800000010c5e0000000000189c0000000000203800000000000070000000000985e0000000002389c0000000044e3780000000004c6f02002000001cde000000000038bc00000000036138100100000cc6f0000000000985e0000000001309c02000204442378040102008844f0080200001001e000000000010bc00000244402378000000008446f0000000001185e010001800051bc00000000002078040084008040f028030000100de0100000003103c00000000062078140100000842f100020111108de000060002310bc02008000042278040080000846f0000000001081e000000000210bc00000000000278000040008cc2f120008409198de100010a02331bc020003004263780400000084c6f000030a01088de000141000111bc0000c000462378000080000446f000030000188de041040000111bc00008200022278000080000442f0081b0801108de200040a02211bc020042004021788401800088c2f008080d00108de000001800011bc10004300442178300080008842f000000000188de240060002211bc48008100042378300082808840f040000400108de290020002211bc28208000022378000006000044f140008401098de180010802121bc720043000263781000c0000c42f0200b0a001885e040000000038bc00020201073478000404000e60f0200000001ccde000020000398bc0002c000073169000404022e4cd0000008004cc9a000021000198bc00000000002178000000000442f0000000000145e010101022211bc000000444023780400840080c6f008000401088de000020000311bc000000000221780400020c0c86f0000000000085e0000000000003c0200420040a278000000000844f0080108000289e0100418002513c02008100440078000000000c4470000000000081e0000000003101c0000800042a378000000000444f008010001108de0100600022103c40008044442378000180008440f0000000000081e0100018000513c02008000440278040086088004f008010401100de0000000000103c00000000000078040000008440f0000080000088e2000208123113c00002100462378840042008444f0000000000889e0000600001103c00008000022278000180008c46f0000300001885e000020000311bc08204000022378004500000442f0000a08000889e000060002029bc0800c0000073780000004000e6f00001000001c5e0000000001101c1000420004a378840100000844f0480b0800128de200041a00211bc48008140442278000180000c6470000000000081e0c00600022113c4800c000442378a40180008842f008090d001289e240040802211bc10004340442078300082808840f040010400108de141020000111bc08228000022178100002000042f000000c000089e280010802131bc000020000203788400000004c4f0200300001885e0000400003103c0000020000b3780000040085e6f0200300000bc9e0000000020599c000000404073781000800084e6702003000009c4e060140000139bc0a02c2000621780000800004e2f0200100001145e050020002039bc000000000051780000000004e2700003000018c1e0000600003183c08004000023278000504020c68f0000a080018c1e000040000318348002c201062478000084000440d0000200005888a000081200a10140002030116a03d000504022d4070000008005888e000000000111140000000002303800000000004070080808111089e000000222011bc0a020204442278000080888046f0080108010089e0800208021313c02000100426278040404000946f008010800128de0100210020103c00004200442378200086008846f0000108801289e0800218002513c000003004020780400800c8c4670080004180805e0000000000003c0a004204442178040004088844f0000000001089e000021000110bc00004200062278000000088c46f0000180011089e0100100023313c02024204402278000080888044f0400104010989e0100210222113c020042004020782400a40080467008080c0110c1e000000000118bc00000000001178000000000468f0080100190b80e0100210323703c0a0002064600780000020c0e6870080004180801e0120000303003c000001060730b0000000000c0670000000000001e0000010021103c00000000462078a40004008dc2f0000200011b89e0000010001303c0000000002007800000000000070000000000980e000000822371bc0000000002c0380400228005c6f0080045000b0de250000a00141bc0a00010002e378000000000c40f0000000001805e000008002101bc000000000203788000000005c070000041000b8de000000e00161bc0000814002e3789404020005c6f108000000098de0000000001301c5200000002e17800000000044070000000000844e0100208003019c5200000002c1780000000004007108000400098de250000800371bc0200110002c178040002000dc6f00800000018c4e0000000001099c0000000002217800000000040070a8000d01108de010001022201bc00000000000178040004000c42f000000001008de000020002238bc0000c0004453780400800008e6f0000000001145e150101800211bc08000000022378000000000004f0880000010d0de200040b00201bc40008000042378000000000800f00000000011cde000000000039bc02068200402178580402800046f0000a0d00008de200040a02211bc40008140442178540006808842f0000000000885e010001002010bc00004000447178580400800046f000000c00008de200040802210bc00004200005378140405888846f0a80809001085e040000000038bc00000200022078000004000262f0000000010145e0000018020103c000000000021781001000000e6f00000000011c4e040040000038bc00000000007178040404088846f000000111008de050020022201bc0a020004442378040080008842f0080004010d8de010221002010bc00004000442378200082008846f000000c010085e0000000000103c4200034003e3780400020006c2f0000000001881e0000000001103c080080404471781000000008e2f02000000001c5e000000002228bc080040004473380000000000e2f0000000000145e000000000038bc0200000006b178040080080422f00801001118c4e010000020118bc00000000003178000000000002f0000044011a8de000020002311bc0a000200042378040000008b64f0000004101b8de000000000201bc00000000053278000000000002f0200108001885e010000800370bc000000000633380000000008e270000000001885e010041022311bc0000800440a378000000000046f080018000018de110010802131bc00000000024378080101c00042f01200058004e5e020040b00011bc000000000001780400020c02c0f0000a0081100de050040900211bc2a020100042178000000000000f00801080013cde000049500029bc0000c0a00473380400800008e2f000020000114de000041000138bc00000000005178000100000442f00000000011c5e000020000310bc00008000002378080502808842f0000a05011085e050001000310bc0000c000422378000100000660f0080304000185e0400000002389c00004200063078000180000440f000000418198ce000000000111bc00000000022178040000000846f00800000014cde000000000010bc62000000026378000102008842f000010800014de050001000210bc00000200022278000180008446f00800080014c5e010001000298b400000000013078000004000044f0080304000185e0000018020103c02004200442278200086088040f0000008000891e0000210003103c02004000062238000000000040f02002000009c5e000000000010bc4000000402c378000000000dc2f108000401098de000000c000b0bc02000100074178040002888e82f1080000000985e210000800130bc420000000351380000000004c2f008000800088de0000000201b03c00000200022178000000000440f02000010101c5e040000000228bc000080000471781000000000e2f00002000001c5e000000000028bc080000000423380000000008467020000000188ce0000400003119c28003000076338080020c000e2f12000018001c4e2400003002389c08000000007138000100000442f020000000108de00000400009b1408000000053138000004000444f0000000000085e2400000001b09c080080000471780000000000e6f0000000000004e000040d00058bc020080a0023138040100080022f000020580104de000040300308bc00008004043178040080080422f00002001008c5e000040020018bc00000000001178000100080946f0080000101a8ce0000000003119c02000000062338000100080d46700002068010cce0100405001089c020080060211380000800c0c46f0000200000884e0100000203519c0200000006313800008000082470000100001888e0000000001109c00008004023138040000000c6270000000001844e0000000000109c00000000000038000000000482f0000000000505e0000000001403c00000000056078000000000044f0300a00000b85e0001410001713c202000000223788000040004c4f0000000000985e2000000003f0bc2c02800002e078000004000584f0000200001f85e301000000131bc00000200024278c04022000cc2f1a80808001985e0400000001b8bc000002000371784000000006c0f0000000000985e0000000001b0bc00000000466078a40000008dc6f0000008000985e0000000001103c00000000016078000000000cc2f0000200001b8de0000010001303c000000000200780000040086c2f0000000000501e0000010021b0bc00000000014178000000000080f0000000001b09e0000000003f11c00000000024078000000000c40f0000000001981e0000000021713c0000000002e278000000000280f0000000000a01e2000400001703c4000800002e2784804000005c4f1000808000b89e1000000003b13c000000000362780000000004c0f1000000001b89e0000000001703c4000000007e078c804000005c0f0000008000b09e3010000003303c60000000066078804040000e42b1000000001d81a0000000001b01c200000000360780000000006c070000000000981e0000000001b03c00000000466078a40000008dc4f0000008000981e0000000001003c00000000062278000004008440f0400000001b89e2900010023703c00000000026078000000000484f0000000000801e0000010021b03c000002004251780000000000e2f0000000000501e0000010023713c00000000066278000004000cc4f0000200011b89e0000400001303c0000020006e278000004000ee0f0000008000889e0000000001303c20000000076378000000000e8670000000000545e0000000000303c00000000000038000000000965600000000000c2e000000020610bc000000000ca0f8000000001c62f00000000030c2c000000020259fc0000000000b0b00000000008e270000000001046d040000000059fc0000000000b378000000000906f00000000002c7c0000000006587c000000040cb3f8000000001161f0000000002003a0000400004585c000080000cb2b8000004001167f00080080032cff041040000458fc082080000cb3f0100100001867700000000022c6e000000000418580000000404b2b8000000000961700008000013c7e000000000258fc092002100823fc104100001063f02000000012cfe0000000006597c000000000cb0e8104008001841f02000000030c2e040000000418dc000000000831b8000000000061700000000021c4e000000000418d80000020004a0f0000000000861e00000000010c7e001001000619fc080000000423f8000080001867f00001080020c7e000001020050bc000000000031f0000000000941f0000000101083c000000020210780000020000a0f0000000001941d00003000032c3e000060000618fc080040000833f8004104001865f00000000020c2e8104210222597c00000204003072000000081965d40821081102c3e0000000002583c000000144830f8000000001041f0000000000082c0000000003184c0000008446b3f8000000000d2178080046000acd6050201800359ac0a00010006b3d8000000889d67d0000000002a43a00000000071864000080000eb0b8000001801527b00000010038cfe050040000719fc000000000a30b8040080001d62f0000000002882e090000000778ac000000000a201c040022001562f0080004003acfe000000000718bc00000000023018000000000061d02000000002dff00000000005bf60000000004a3ec000000000165d00002000002c3e00100100001bfc0000020000b3f8004004000867f82082000010cfe0000000000187c0008400044b0e8000000000041500000000008c30000000000010740000020004b2f8000004081863d00000081000c7e810420020208fc000002040030f8040006800d67b008000c0008c57000401000259f6000800004031e8000000000062e00000001012cfe000000000258fc000001000eb1f8000000001963f00002001012cfe000040020459fc000000000cb1e8082002000063f00040000010c7e0000000202083c0000000408a378000100001063f00000000012c7e000000000658f4000042000ca078000000000063f0000200101a4fe000040020549f4020000000eb1c80000000008e3f0080004001947e010000a22318ac020080000a31f8040000001c62300000000008c76000800800218f4001800000013ec001000088867d80002000000c7e000000000018f4000000040a3078000000081060f02000000030cea040000000618fc080000000e31bc000000000863500000000010c6c0000000000187c00000000000030000000000d8470000000000fc8e0000000001201c0000000006a078000000000cc070000000000b80e0000000002a09c0000000000e078000000000582f1080004000b8de250040000171bc0000000003e1380000000004c070000000000b80e0000000001b09c0000000003703800000000048070000000000d84e0100008001503c0200020002a078300080088cc6f0000004101b81e0000000203703c000000040661788400060005c6f108000c000b8de080000800151bc18000100060378a40080000dc6f0480100000985e000000000130bc0000000002a078240080088d46f0080100101881e0100000203503c0200000402a078040000000500f0080008000a81e290060000370bc18004100064378200002000586f108000c000b89e2100018001713c000000000260380000000005c0f0000000000880e0000000001a0bc0000000002c1780000000004c2f0000000000d84e0000000001203c000000000000380000000000005 55 i
def s66Check := dagGuidedNode s66Mask s66Goal 1125 s66Chart s66Cuts s66States s66Links s66Active s66Sample s66Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Roots : dagCheckRoots s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 1125 s66States #[] (dagActualLinks s66Links) 0) s66StockWords 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block0 : treeBlock 0 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block16 : treeBlock 16 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block32 : treeBlock 32 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block48 : treeBlock 48 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block64 : treeBlock 64 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block80 : treeBlock 80 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block96 : treeBlock 96 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block112 : treeBlock 112 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block128 : treeBlock 128 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block144 : treeBlock 144 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block160 : treeBlock 160 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block176 : treeBlock 176 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block192 : treeBlock 192 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block208 : treeBlock 208 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block224 : treeBlock 224 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block240 : treeBlock 240 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block256 : treeBlock 256 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block272 : treeBlock 272 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block288 : treeBlock 288 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block304 : treeBlock 304 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block320 : treeBlock 320 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block336 : treeBlock 336 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block352 : treeBlock 352 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block368 : treeBlock 368 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block384 : treeBlock 384 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block400 : treeBlock 400 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block416 : treeBlock 416 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block432 : treeBlock 432 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block448 : treeBlock 448 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block464 : treeBlock 464 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block480 : treeBlock 480 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block496 : treeBlock 496 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block512 : treeBlock 512 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block528 : treeBlock 528 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block544 : treeBlock 544 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block560 : treeBlock 560 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block576 : treeBlock 576 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block592 : treeBlock 592 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block608 : treeBlock 608 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block624 : treeBlock 624 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block640 : treeBlock 640 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block656 : treeBlock 656 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block672 : treeBlock 672 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block688 : treeBlock 688 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block704 : treeBlock 704 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block720 : treeBlock 720 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block736 : treeBlock 736 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block752 : treeBlock 752 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block768 : treeBlock 768 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block784 : treeBlock 784 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block800 : treeBlock 800 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block816 : treeBlock 816 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block832 : treeBlock 832 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block848 : treeBlock 848 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block864 : treeBlock 864 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block880 : treeBlock 880 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block896 : treeBlock 896 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block912 : treeBlock 912 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block928 : treeBlock 928 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block944 : treeBlock 944 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block960 : treeBlock 960 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block976 : treeBlock 976 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block992 : treeBlock 992 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1008 : treeBlock 1008 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1024 : treeBlock 1024 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1040 : treeBlock 1040 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1056 : treeBlock 1056 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1072 : treeBlock 1072 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1088 : treeBlock 1088 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1104 : treeBlock 1104 16 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block1120 : treeBlock 1120 5 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Blocks : treeBlock 0 1125 s66Check = true := (@treeBlock_merge 0 560 565 s66Check (@treeBlock_merge 0 272 288 s66Check (@treeBlock_merge 0 128 144 s66Check (@treeBlock_merge 0 64 64 s66Check (@treeBlock_merge 0 32 32 s66Check (@treeBlock_merge 0 16 16 s66Check s66Block0 s66Block16) (@treeBlock_merge 32 16 16 s66Check s66Block32 s66Block48)) (@treeBlock_merge 64 32 32 s66Check (@treeBlock_merge 64 16 16 s66Check s66Block64 s66Block80) (@treeBlock_merge 96 16 16 s66Check s66Block96 s66Block112))) (@treeBlock_merge 128 64 80 s66Check (@treeBlock_merge 128 32 32 s66Check (@treeBlock_merge 128 16 16 s66Check s66Block128 s66Block144) (@treeBlock_merge 160 16 16 s66Check s66Block160 s66Block176)) (@treeBlock_merge 192 32 48 s66Check (@treeBlock_merge 192 16 16 s66Check s66Block192 s66Block208) (@treeBlock_merge 224 16 32 s66Check s66Block224 (@treeBlock_merge 240 16 16 s66Check s66Block240 s66Block256))))) (@treeBlock_merge 272 144 144 s66Check (@treeBlock_merge 272 64 80 s66Check (@treeBlock_merge 272 32 32 s66Check (@treeBlock_merge 272 16 16 s66Check s66Block272 s66Block288) (@treeBlock_merge 304 16 16 s66Check s66Block304 s66Block320)) (@treeBlock_merge 336 32 48 s66Check (@treeBlock_merge 336 16 16 s66Check s66Block336 s66Block352) (@treeBlock_merge 368 16 32 s66Check s66Block368 (@treeBlock_merge 384 16 16 s66Check s66Block384 s66Block400)))) (@treeBlock_merge 416 64 80 s66Check (@treeBlock_merge 416 32 32 s66Check (@treeBlock_merge 416 16 16 s66Check s66Block416 s66Block432) (@treeBlock_merge 448 16 16 s66Check s66Block448 s66Block464)) (@treeBlock_merge 480 32 48 s66Check (@treeBlock_merge 480 16 16 s66Check s66Block480 s66Block496) (@treeBlock_merge 512 16 32 s66Check s66Block512 (@treeBlock_merge 528 16 16 s66Check s66Block528 s66Block544)))))) (@treeBlock_merge 560 288 277 s66Check (@treeBlock_merge 560 144 144 s66Check (@treeBlock_merge 560 64 80 s66Check (@treeBlock_merge 560 32 32 s66Check (@treeBlock_merge 560 16 16 s66Check s66Block560 s66Block576) (@treeBlock_merge 592 16 16 s66Check s66Block592 s66Block608)) (@treeBlock_merge 624 32 48 s66Check (@treeBlock_merge 624 16 16 s66Check s66Block624 s66Block640) (@treeBlock_merge 656 16 32 s66Check s66Block656 (@treeBlock_merge 672 16 16 s66Check s66Block672 s66Block688)))) (@treeBlock_merge 704 64 80 s66Check (@treeBlock_merge 704 32 32 s66Check (@treeBlock_merge 704 16 16 s66Check s66Block704 s66Block720) (@treeBlock_merge 736 16 16 s66Check s66Block736 s66Block752)) (@treeBlock_merge 768 32 48 s66Check (@treeBlock_merge 768 16 16 s66Check s66Block768 s66Block784) (@treeBlock_merge 800 16 32 s66Check s66Block800 (@treeBlock_merge 816 16 16 s66Check s66Block816 s66Block832))))) (@treeBlock_merge 848 144 133 s66Check (@treeBlock_merge 848 64 80 s66Check (@treeBlock_merge 848 32 32 s66Check (@treeBlock_merge 848 16 16 s66Check s66Block848 s66Block864) (@treeBlock_merge 880 16 16 s66Check s66Block880 s66Block896)) (@treeBlock_merge 912 32 48 s66Check (@treeBlock_merge 912 16 16 s66Check s66Block912 s66Block928) (@treeBlock_merge 944 16 32 s66Check s66Block944 (@treeBlock_merge 960 16 16 s66Check s66Block960 s66Block976)))) (@treeBlock_merge 992 64 69 s66Check (@treeBlock_merge 992 32 32 s66Check (@treeBlock_merge 992 16 16 s66Check s66Block992 s66Block1008) (@treeBlock_merge 1024 16 16 s66Check s66Block1024 s66Block1040)) (@treeBlock_merge 1056 32 37 s66Check (@treeBlock_merge 1056 16 16 s66Check s66Block1056 s66Block1072) (@treeBlock_merge 1088 16 21 s66Check s66Block1088 (@treeBlock_merge 1104 16 5 s66Check s66Block1104 s66Block1120)))))))
theorem s66Known : Known s66Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s0Stock) s18Stock) s33Stock) s29Stock) s28Stock) s57Stock) s65Stock) s36Stock) s64Stock) s14Stock) s63Stock) s62Stock) s61Stock) s3Stock) s60Stock) s59Stock) s19Stock) s39Stock) s43Stock) s38Stock) s58Stock) s13Stock) s5Stock) s37Stock) s41Stock) s56Stock) s55Stock) s54Stock) s4Stock) s10Stock) s46Stock) s48Stock) s42Stock) s24Stock) s53Stock) s23Stock) s21Stock) s2Stock) s40Stock) s34Stock) s30Stock) s47Stock) s45Stock) s35Stock) s32Stock) s31Stock) s16Stock) s52Stock) s51Stock) s9Stock) s50Stock) s49Stock) s44Stock) s27Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s66Known _ s66Roots s66Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s67Mask : Nat := 0xffffffffffffffff
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 2, 3, 4, 5]
def s67Fact : Nat × List Nat × Nat × Nat := (s67Mask, s67StockWords, 12, s67Goal)
def s67Witnesses := unpackWitnesses s67StockWords [263681, 1538, 1050131, 535057, 1325629, 806944]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 12 := by
  apply essentialLift (witnesses := s67Witnesses) (cut := s66Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s66StockWords) (by decide +kernel)
  · exact s66Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (765892898928494728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x0aa0ff88a0a08888
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s67Stock
  exact hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
end PEqualNP.Outside.V_meta_126597__k12_aux

open PEqualNP.Outside.V_meta_126597__k12_aux in
theorem PEqualNP.Outside.V_meta_126597__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (765892898928494728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (765892898928494728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel, by decide +kernel⟩, lower⟩
