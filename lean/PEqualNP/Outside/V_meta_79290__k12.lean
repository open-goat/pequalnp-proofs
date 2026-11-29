import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79290__k12

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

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

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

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
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token state with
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
  have maskBit (j : Nat) : (fullMask 64).testBit j = decide (j < 64) := by
    unfold fullMask
    rw [Nat.testBit_two_pow_sub_one]
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords ws <<< 64)).testBit (64*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [maskBit, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64*i.succ+row := by omega
      have offset : 64*i.succ+row-64 = 64*i+row := by omega
      have past : ¬ 64*i.succ+row < 64 := by omega
      simp [crossed, offset, maskBit, past, ih hi]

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

theorem dagFreshOut {mask a b op keep x y out : Nat}
    {s c : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagDirectChild mask s a b op keep x y out = some c) :
    (out == 0 || out == mask || s.2.1.contains out) = false := by
  obtain ⟨fuel, ws, history⟩ := s
  change (out == 0 || out == mask || ws.contains out) = false
  by_cases stale : (out == 0 || out == mask || ws.contains out) = true
  · let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
    change (if bad then none else if out == 0 || out == mask || ws.contains out then none else
      some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)) = some c at h
    rw [if_pos stale] at h
    have impossible : (none : Option (Nat × List Nat × List (Nat × Nat × Nat))) = some c := by
      simpa only [ite_self] using h
    cases impossible
  · exact Bool.eq_false_iff.mpr stale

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
                  if out == 0 || out == mask || state.2.1.contains out then true else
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
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat)))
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
  ·
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have fresh := dagFreshOut direct
    simp only [fresh, Bool.false_eq_true, ite_false] at unary
    have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have fresh := dagFreshOut direct
    simp only [fresh, Bool.false_eq_true, ite_false] at atOp
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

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
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      (dagTrace mask stock fuel forest) moves links sample tags i) = true):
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
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {sample : (Nat × Nat)}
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
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (chosen i))
      count (dagTrace mask stock fuel forest) moves links sample tags i) = true)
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
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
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

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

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
def certificateNat (limbs : List Nat) : Nat := limbs.foldr (fun a b : Nat => a + 2^64 * b) 0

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


def stateHash (fuel : Nat) (ws : List Nat) : Nat :=
  let h := ws.foldl (fun acc w => ((acc ^^^ w) * 1099511628211) &&& 0xffffffffffffffff) ((fuel + 1469598103934665603) * 1099511628211 &&& 0xffffffffffffffff)
  let h := ((h ^^^ (h >>> 30)) * 0xbf58476d1ce4e5b9) &&& 0xffffffffffffffff
  let h := ((h ^^^ (h >>> 27)) * 0x94d049bb133111eb) &&& 0xffffffffffffffff
  h ^^^ (h >>> 31)

def stateLookup (active seeds slots : Nat → Nat) (buckets size width parent _token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) :=
  if active parent == 0 then none else
    let h := stateHash state.1 state.2.1
    let d := seeds ((h &&& 0xffffffff) % buckets)
    let v := slots (((h >>> 32) + d) % size)
    if v == 0 || (v >>> width) != (h % 256) then none
    else some ((v &&& ((1 <<< width)-1))-1,0)

def b0Mask : Nat := 0xcccc0000cccc0000
def b0Goal : Nat := 0xccc80000c8800000
def b0Stock : List Nat := [0x8888000088880000, 0xc0c00000c0c00000, 0xcc000000cc000000, 0xcccc000000000000]
def b0Witnesses : List (Nat × Nat × Nat) := [(0x8888000088880000, 23, 22), (0xc0c00000c0c00000, 23, 19), (0xcc000000cc000000, 58, 50), (0xcccc000000000000, 58, 26)]
def b0Fact : (Nat × List Nat × Nat × Nat) := (b0Mask, b0Stock, 7, b0Goal)
def b0Cuts : List (Nat × List Nat × Nat × Nat) := []
def b0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[58, 23, 27, 30, 31, 51, 54, 55, 59, 62, 63, 58, 19, 22, 26, 50, 18, 19, 19, 19, 19, 19, 19, 19], rfl⟩
def b0Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x2002080108010f01, 0xf07090674044403, 0x10017c0310014c01, 0x28014e01130d3405])) (.leaf (certificateNat [0x5801280163414540, 0x6747a00558013403, 0x75497448]))) (.leaf (certificateNat [0x4c014c034c012801, 0x650259014f258805, 0x212b740244012028, 0x880328011001332c]))) (.branch (.leaf (certificateNat [0x8a065a054c017e03, 0x7c03280128012714, 0x7e012b1a58052801, 0x4b1f960435035801])) (.leaf (certificateNat [0x8a01373264053401, 0x1001573696035801, 0x9405580158034c01, 0x7401443e65015b3c])))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def b0States := dagTrace b0Mask b0Stock 6 b0Data
def b0HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0xeb07) (.leaf 0x3ac)) (.leaf 0x63eb)) (.branch (.leaf 0xdd7a) (.leaf 0xf5dd))) 1)
def b0HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xc6063c0290464085, 0x663819600558])) (.leaf 0x64dd6)) 7)
def b0HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xe25124300005ec9, 0xec06a618000000, 0xe9d148c000000000, 0x3955c06b94bb])) (.leaf (certificateNat [0xdb480623fc9c0781, 0x18599018da70dfb2, 0xbb9e54fea456a14e, 0xc67b247cd63f]))) (.leaf (certificateNat [0x3a0e00000002721, 0x2f6717c83a885000, 0xa191e268cdf654d5, 0xb0674099ea09]))) (.branch (.branch (.leaf (certificateNat [0x844600003a823224, 0x840a844188f2e0, 0x1c4782d8efbc1e00, 0xe538a2b03d5d])) (.leaf (certificateNat [0x200000e279650000, 0x15a49ec6f7b]))) (.leaf (certificateNat [0x3eb2a080b75d65b1, 0xae246a3250561dc2, 0xb344f456c97d9022, 0x677e38ec622a])))) 15)
def b0Links := stateLookup b0HasEdges b0HashSeeds b0HashSlots 19 88 7
def b0Sample : Nat × Nat := ((certificateNat [0x6c261b0b05c2617, 0xc26330d0782c1e0d, 0x43a190d82c36190c, 0xe0906c2417190e83, 0xd07c2c1f0987c241, 0xdc2637090d824330, 0x263b090e864370b0, 0x3e0b0f8643b0d0ec, 0x1905c3417190f834, 0x78261e1906c2c1b, 0x834330b0cc241f19, 0x63a090dc3436098d, 0xf090f8243b0b0e82, 0x90fc343f0b0fc263, 0xf82c3b0d0dc641f1, 0x243f098]), 55)
def b0Tags := dagTraceTags b0Mask 55 (dagTagBases b0Stock (certificateNat [0x99dfd273c777b0cf, 0xfb0f37f1ce7c3de9, 0xff81f81dff07cfe0, 0xf7ffc07]) (certificateNat [0x8920448401108045, 0x810a084410841080, 0x8801500240501480, 0xc00154]) 55) 6 b0Data
def b0CutsFor (i : Nat) := b0Cuts
theorem b0CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b0CutsFor i) : x ∈ b0Cuts := by
  exact hx
def b0Check (i : Nat) := dagCheckNode b0Mask b0Goal b0Chart (dagKnownCloses b0Goal (b0CutsFor i)) 74 b0States noMoves b0Links b0Sample b0Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Autos : DagMovesOK b0Mask b0Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Roots : dagCheckRoots b0Mask b0Goal b0Chart (dagKnownCloses b0Goal b0Cuts) b0Witnesses (dagRef 74 b0States noMoves b0Links 0) b0Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b0Block0 : treeBlock 0 74 b0Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b0Blocks : treeBlock 0 74 b0Check = true := b0Block0
def b0Known : Known b0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b0Bound : Lower b0Mask b0Stock b0Goal 7 := by
  apply lowerDag _ _ _ _ b0Autos _ _ _ b0Known _ b0Roots b0Blocks b0CutsSub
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

def b1Mask : Nat := 0xff000000ff
def b1Goal : Nat := 0xe800000080
def b1Stock : List Nat := [0xaa000000aa, 0xcc000000cc, 0xf0000000f0, 0xff00000000]
def b1Witnesses : List (Nat × Nat × Nat) := [(0xaa000000aa, 7, 6), (0xcc000000cc, 7, 5), (0xf0000000f0, 7, 3), (0xff00000000, 35, 3)]
def b1Fact : (Nat × List Nat × Nat × Nat) := (b1Mask, b1Stock, 7, b1Goal)
def b1Cuts : List (Nat × List Nat × Nat × Nat) := []
def b1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 35, 37, 38, 39, 7, 7, 7, 7, 7, 7, 7, 5, 0, 1, 2, 3, 4, 6, 32, 33, 34, 36, 5], rfl⟩
def b1Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x2002080108010f01, 0xf07090674044403, 0x5604540230013401, 0x6208900186066001])) (.leaf (certificateNat [0x4801a00163414540, 0x8402780167455402, 0x75497448]))) (.leaf (certificateNat [0x9104600254018801, 0x900284014f259d05, 0x212b740244012028, 0x600224016401332c]))) (.branch (.leaf (certificateNat [0x9002600113119209, 0x6002300158012714, 0x9e0761069c018604, 0x4b1f9c0254012b1c])) (.leaf (certificateNat [0x37339e069c019204, 0x940157369c024801, 0x5b3b9d0460024801, 0x7401443e90027801])))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def b1States := dagTrace b1Mask b1Stock 6 b1Data
def b1HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0x5307) (.leaf 0x3cc)) (.leaf 0x63f3)) (.branch (.leaf 0xfa7f) (.leaf 0xf9fa))) 1)
def b1HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x43080380004051, 0x92115d14])) (.leaf 0x7240)) 6)
def b1HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xc31cba2c590df9d, 0x1e033cd2274, 0x1a20000000000000, 0xbe589cc2c170])) (.leaf (certificateNat [0x5a353265965e0000, 0xbee865c040206d3a, 0xf2bc0040002e141d, 0x126ea443f]))) (.branch (.leaf (certificateNat [0x700017e65d457945, 0xeb84eb1ef1371b, 0x1c6c22a2eb6a5c00, 0x1d120002c906])) (.leaf (certificateNat [0x3c56a3921d898000, 0x293])))) (.branch (.branch (.leaf (certificateNat [0x6e38000000073bd, 0xd994d106b4d000, 0x8a700001815b1780, 0x65638623091d])) (.leaf (certificateNat [0x827fbdfe21e, 0xc90000e80c000000, 0x2f40eb, 0x9b0800021830]))) (.leaf (certificateNat [0x9082ff3118d57012, 0xbb30360002607a83, 0x1c30630000348a58, 0xed235ed191b5])))) 15)
def b1Links := stateLookup b1HasEdges b1HashSeeds b1HashSlots 19 102 7
def b1Sample : Nat × Nat := ((certificateNat [0x88c0c070281c0607, 0x40a251108c422301, 0x4260309848251089, 0x70101c0207120984, 0x8c04230088c080, 0x9840250209402251, 0x627100980826010, 0x271089c0c270289c, 0x1081c00071209c44, 0x88c00231201c4407, 0x400251208c0c2302, 0x26110940c250189, 0x7108980a26018980, 0x9c08270109c022, 0x9804250208c40071, 0x27008]), 55)
def b1Tags := dagTraceTags b1Mask 55 (dagTagBases b1Stock (certificateNat [0x1fdfc3ffff1ff1ff, 0x1ff1f7fe1ffff1ff, 0xfff1ff1dfff0ffff, 0xf7fff87]) (certificateNat [0x16a078888b0490db, 0x12d18845c88a9093, 0x1241b602444e8992, 0xc44477]) 55) 6 b1Data
def b1CutsFor (i : Nat) := b1Cuts
theorem b1CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b1CutsFor i) : x ∈ b1Cuts := by
  exact hx
def b1Check (i : Nat) := dagCheckNode b1Mask b1Goal b1Chart (dagKnownCloses b1Goal (b1CutsFor i)) 74 b1States noMoves b1Links b1Sample b1Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Autos : DagMovesOK b1Mask b1Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Roots : dagCheckRoots b1Mask b1Goal b1Chart (dagKnownCloses b1Goal b1Cuts) b1Witnesses (dagRef 74 b1States noMoves b1Links 0) b1Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b1Block0 : treeBlock 0 74 b1Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b1Blocks : treeBlock 0 74 b1Check = true := b1Block0
def b1Known : Known b1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b1Bound : Lower b1Mask b1Stock b1Goal 7 := by
  apply lowerDag _ _ _ _ b1Autos _ _ _ b1Known _ b1Roots b1Blocks b1CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b1Stock; decide +kernel
  · decide +kernel
  · simp only [b1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b2Mask : Nat := 0xffff
def b2Goal : Nat := 0xe880
def b2Stock : List Nat := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]
def b2Witnesses : List (Nat × Nat × Nat) := [(0xaaaa, 7, 6), (0xcccc, 7, 5), (0xf0f0, 7, 3), (0xff00, 11, 3)]
def b2Fact : (Nat × List Nat × Nat × Nat) := (b2Mask, b2Stock, 7, b2Goal)
def b2Cuts : List (Nat × List Nat × Nat × Nat) := []
def b2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 14, 15, 7, 7, 7, 7, 7, 7, 7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 0], rfl⟩
def b2Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x2002080108010f01, 0xf07090674044403, 0x5604540230013401, 0x6208900186066001])) (.leaf (certificateNat [0x4801a00163414540, 0x8402780167455402, 0x75497448]))) (.leaf (certificateNat [0x9104600254018801, 0x900284014f259d05, 0x212b740244012028, 0x600224016401332c]))) (.branch (.leaf (certificateNat [0x9002600113119209, 0x6002300158012714, 0x9e0761069c018604, 0x4b1f9c0254012b1c])) (.leaf (certificateNat [0x37339e069c019204, 0x940157369c024801, 0x5b3b9d0460024801, 0x7401443e90027801])))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def b2States := dagTrace b2Mask b2Stock 6 b2Data
def b2HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0x5307) (.leaf 0x3cc)) (.leaf 0x63f3)) (.branch (.leaf 0xfa7f) (.leaf 0xf9fa))) 1)
def b2HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xd8803262c088, 0x87405106600])) (.leaf 0x148026)) 7)
def b2HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xf0000a873fc80000, 0xc352222ac52d0cba, 0x53c0001fc2a44f0a, 0x2a07f8822584])) (.leaf (certificateNat [0x700013907887690b, 0xb7df3aa83f4536f0, 0x8da8f7b119c6be, 0x47fa3215096]))) (.leaf (certificateNat [0x12ccee828832, 0x17ae49aab8000000, 0x23dae55c2eca6141, 0x7c22]))) (.branch (.branch (.leaf (certificateNat [0x395518eb44562ca2, 0x5d6a8e676128ca, 0x4340000000059b00, 0x1e0e99ca9])) (.leaf (certificateNat [0x2be4f14ac5036016, 0xc513120003064b88, 0x3f89f1]))) (.leaf (certificateNat [0xb5d28f47d0008000, 0x6811462114f41, 0x33ea89546e094600, 0xc18c6ae444d6])))) 15)
def b2Links := stateLookup b2HasEdges b2HashSeeds b2HashSlots 19 90 7
def b2Sample : Nat × Nat := ((certificateNat [0x82c0c070281c0607, 0x40a0d0502c120b01, 0x40e03038180d0483, 0x70101c0207060381, 0x402c040b0082c080, 0x38100d02034020d0, 0x60f04038080e010, 0xf0483c0c0f0283c, 0x481c00070603c14, 0x82c000b0601c1407, 0x4000d0602c0c0b02, 0xe050340c0d0183, 0xf048380a0e018380, 0x403c080f0103c020, 0x38040d0202c10070, 0xf008]), 55)
def b2Tags := dagTraceTags b2Mask 55 (dagTagBases b2Stock (certificateNat [0x1fdfc3ffff1ff1ff, 0x1ff1f7fe1ffff1ff, 0xfff1ff1dfff0ffff, 0xf7fff87]) (certificateNat [0x16a078888b0490db, 0x12d18845c88a9093, 0x1241b602444e8992, 0xc44477]) 55) 6 b2Data
def b2CutsFor (i : Nat) := b2Cuts
theorem b2CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b2CutsFor i) : x ∈ b2Cuts := by
  exact hx
def b2Check (i : Nat) := dagCheckNode b2Mask b2Goal b2Chart (dagKnownCloses b2Goal (b2CutsFor i)) 74 b2States noMoves b2Links b2Sample b2Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b2Autos : DagMovesOK b2Mask b2Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b2Roots : dagCheckRoots b2Mask b2Goal b2Chart (dagKnownCloses b2Goal b2Cuts) b2Witnesses (dagRef 74 b2States noMoves b2Links 0) b2Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b2Block0 : treeBlock 0 74 b2Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b2Blocks : treeBlock 0 74 b2Check = true := b2Block0
def b2Known : Known b2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b2Bound : Lower b2Mask b2Stock b2Goal 7 := by
  apply lowerDag _ _ _ _ b2Autos _ _ _ b2Known _ b2Roots b2Blocks b2CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b2Stock; decide +kernel
  · decide +kernel
  · simp only [b2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b3Mask : Nat := 0xaaaaaaaaaaaaaaaa
def b3Goal : Nat := 0xaaa8a8a8aaa0a880
def b3Stock : List Nat := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000]
def b3Witnesses : List (Nat × Nat × Nat) := [(0x8888888888888888, 7, 5), (0xa0a0a0a0a0a0a0a0, 7, 3), (0xaa00aa00aa00aa00, 11, 3), (0xaaaa0000aaaa0000, 21, 5), (0xaaaaaaaa00000000, 35, 3)]
def b3Fact : (Nat × List Nat × Nat × Nat) := (b3Mask, b3Stock, 7, b3Goal)
def b3Cuts : List (Nat × List Nat × Nat × Nat) := []
def b3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 21, 25, 35, 37, 15, 23, 27, 29, 31, 5, 19, 41, 49, 1, 3, 9, 17, 33, 5, 5, 5], rfl⟩
def b3Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x20034d0208012b01, 0xb007740695054404])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b3States := dagTrace b3Mask b3Stock 6 b3Data
def b3HasEdges : Nat → Nat := (packedAt (.leaf 0x3) 1)
def b3HashSeeds : Nat → Nat := (packedAt (.leaf 0x2) 1)
def b3HashSlots : Nat → Nat := (packedAt (.leaf (certificateNat [0x1743bc67c7000be4, 0xb2000f8535800059, 0xb])) 12)
def b3Links := stateLookup b3HasEdges b3HashSeeds b3HashSlots 2 11 4
def b3Sample : Nat × Nat := ((certificateNat [0x82c060b0281c0607, 0x40a15048340a0d04, 0x2190486426170885, 0x51088c06230986c2, 0x48b4522b108940a2, 0xe46235188cc26331, 0x26070081c6239148, 0xd1482c260b0082c, 0x283c060f1483402, 0x854261500854120f, 0x422170285c061718, 0x2191486426190086, 0xd0886c121b0186c6, 0x987c221d048740a1, 0x8c52230988c02230, 0x6225148940225188, 0x2b1089c0a270189c, 0x28b4422b048ac06, 0x8cc522f108b4122d, 0x40a35108cc223301, 0x237098dc4235088d, 0xb108e42239048e46, 0x48f4623b148ec263, 0x1c22070481c623d1, 0x420b0882c0a0b108, 0xf10834220d01834, 0x1854520f0983c02]), 96)
def b3Tags := dagTraceTags b3Mask 96 (dagTagBases b3Stock (certificateNat [0x7e3e3871cf8d390f, 0xf192c1f371f9c63c, 0xfe3e07c78fc3c07f, 0xf003ff81fe630e3c, 0x7c0fc07fc7f807, 0x8007fff80003fffe, 0xfffc0000007ff000, 0x7ffff]) (certificateNat [0x120a091445041905, 0x80004052a2004208, 0x40004084004020, 0x2090920128230228, 0x55c0d80400a8805, 0x24955690012b254c, 0x49b00608287ba000, 0x4927a526]) 96) 6 b3Data
def b3CutsFor (i : Nat) := b3Cuts
theorem b3CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b3CutsFor i) : x ∈ b3Cuts := by
  exact hx
def b3Check (i : Nat) := dagCheckNode b3Mask b3Goal b3Chart (dagKnownCloses b3Goal (b3CutsFor i)) 8 b3States noMoves b3Links b3Sample b3Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b3Autos : DagMovesOK b3Mask b3Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b3Roots : dagCheckRoots b3Mask b3Goal b3Chart (dagKnownCloses b3Goal b3Cuts) b3Witnesses (dagRef 8 b3States noMoves b3Links 0) b3Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b3Block0 : treeBlock 0 8 b3Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b3Blocks : treeBlock 0 8 b3Check = true := b3Block0
def b3Known : Known b3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b3Bound : Lower b3Mask b3Stock b3Goal 7 := by
  apply lowerDag _ _ _ _ b3Autos _ _ _ b3Known _ b3Roots b3Blocks b3CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b3Stock; decide +kernel
  · decide +kernel
  · simp only [b3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b4Mask : Nat := 0xff00ff00ff00ff00
def b4Goal : Nat := 0xee00e800ea00e800
def b4Stock : List Nat := [0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000]
def b4Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00aa00aa00, 11, 10), (0xcc00cc00cc00cc00, 11, 9), (0xf000f000f000f000, 13, 9), (0xff000000ff000000, 25, 9), (0xff00ff0000000000, 58, 26)]
def b4Fact : (Nat × List Nat × Nat × Nat) := (b4Mask, b4Stock, 7, b4Goal)
def b4Cuts : List (Nat × List Nat × Nat × Nat) := []
def b4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 13, 14, 25, 58, 15, 27, 29, 30, 31, 43, 45, 26, 41, 42, 60, 8, 9, 10, 12, 24, 28, 40, 44], rfl⟩
def b4Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x9c017d0208012b01, 0x4407850620056401, 0x740b950a94016508, 0xb00e64019d0c])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b4States := dagTrace b4Mask b4Stock 6 b4Data
def b4HasEdges : Nat → Nat := (packedAt (.leaf 0x2a1b) 1)
def b4HashSeeds : Nat → Nat := (packedAt (.leaf 0x221) 3)
def b4HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x924f63f118000000, 0xc5220ea31b4a0001, 0xb880010a100071b1, 0xbe6e])) (.leaf (certificateNat [0x512c000d45, 0x6f3c000, 0x5950000]))) 13)
def b4Links := stateLookup b4HasEdges b4HashSeeds b4HashSlots 4 28 5
def b4Sample : Nat × Nat := ((certificateNat [0x34120d0502c120b, 0x4121906038140e06, 0x41e0e074341b0c06, 0xd150ac522b0e0783, 0x60b8542e160b4522, 0xe8343a1c0e452391, 0x783e1e0f4703a150, 0xb1482c340b0402c, 0x14834380d0403454, 0x38340e04038580d, 0xc120f16038540e0e, 0x41904064180f0503, 0xb1c06452190e0643, 0x4874301b0506c121, 0x78781d0c074181d0, 0x781e0c078181e050, 0x2b048ac381f0d07c, 0x60b4122d140ac14, 0xb8142e1e0b4502d, 0xc522f1e0b8502e06, 0x39048e4582f150b, 0xa050e87839140e43, 0xd0ec783a140e8303, 0xf4703b150ec523b0, 0x703d160f4523d0e0, 0x3e150f8383e0d0f8, 0x602c783f1c0f858]), 96)
def b4Tags := dagTraceTags b4Mask 96 (dagTagBases b4Stock (certificateNat [0xfe1fffc1fe8cf3cf, 0x1f733d33c1fe1fc3, 0xfe1fe1fc3fe1c1fe, 0xc7fe01ffe183ce3c, 0x1fc0fc07fe001ff, 0x7ffffe0007fffe00, 0xf800000001fff000, 0x7fffffff]) (certificateNat [0x4802504088045045, 0x1431251200440240, 0xa0a208412208494, 0x8554092941828a28, 0x45d80f80d4a1112a, 0x6733542207992c0c, 0x2110303199eff000, 0x79dd99f3]) 96) 6 b4Data
def b4CutsFor (i : Nat) := b4Cuts
theorem b4CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b4CutsFor i) : x ∈ b4Cuts := by
  exact hx
def b4Check (i : Nat) := dagCheckNode b4Mask b4Goal b4Chart (dagKnownCloses b4Goal (b4CutsFor i)) 15 b4States noMoves b4Links b4Sample b4Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b4Autos : DagMovesOK b4Mask b4Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b4Roots : dagCheckRoots b4Mask b4Goal b4Chart (dagKnownCloses b4Goal b4Cuts) b4Witnesses (dagRef 15 b4States noMoves b4Links 0) b4Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b4Block0 : treeBlock 0 15 b4Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b4Blocks : treeBlock 0 15 b4Check = true := b4Block0
def b4Known : Known b4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b4Bound : Lower b4Mask b4Stock b4Goal 7 := by
  apply lowerDag _ _ _ _ b4Autos _ _ _ b4Known _ b4Roots b4Blocks b4CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b4Stock; decide +kernel
  · decide +kernel
  · simp only [b4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b5Mask : Nat := 0xf0f0f0f0f0f0f0f
def b5Goal : Nat := 0xe0808080a000800
def b5Stock : List Nat := [0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000]
def b5Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0a0a0a0a0a, 11, 10), (0xc0c0c0c0c0c0c0c, 11, 9), (0xf000f000f000f00, 11, 3), (0xf0f00000f0f0000, 25, 9), (0xf0f0f0f00000000, 35, 3)]
def b5Fact : (Nat × List Nat × Nat × Nat) := (b5Mask, b5Stock, 7, b5Goal)
def b5Cuts : List (Nat × List Nat × Nat × Nat) := []
def b5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 25, 35, 58, 27, 43, 51, 57, 59, 11, 11, 11, 19, 26, 41, 42, 49, 50, 0, 1, 2, 3, 8, 9], rfl⟩
def b5Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0xb801270208012b01, 0x850720069c036001, 0xb00b740a61094408])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b5States := dagTrace b5Mask b5Stock 6 b5Data
def b5HasEdges : Nat → Nat := (packedAt (.leaf 0x45b) 1)
def b5HashSeeds : Nat → Nat := (packedAt (.leaf 0xe02) 4)
def b5HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x563faa0004b4592, 0xd7d260059f830900, 0x34b091bdc0009])) (.leaf 0x0)) 12)
def b5Links := stateLookup b5HasEdges b5HashSeeds b5HashSlots 3 17 4
def b5Sample : Nat × Nat := ((certificateNat [0x864140b0482c060b, 0xc261b0c064221904, 0x4231088c06230d06, 0x3098cc542b148ac4, 0x88e45239190cc623, 0xe8543a0d0e870391, 0x40b0082c703a190, 0xb0d02c260b0402c, 0x406402191502c52, 0x8643419098642019, 0xc061b1c064621914, 0x41b0886c141b0486, 0x30108c02230c06c2, 0x508c52231008c262, 0xac062b1908c62231, 0x442b108ac142b048, 0x33088cc0633140ac, 0x180cc4433108cc24, 0x8e43039088e41239, 0x8143a180e4503910, 0x3a110e8303a090e, 0xb0d0ec263b180e85, 0x90ec623b150ec523, 0x2c220b0002c703b1, 0x440b1082c300b090, 0x190186400191402c, 0x1406442190906414]), 96)
def b5Tags := dagTraceTags b5Mask 96 (dagTagBases b5Stock (certificateNat [0xffffffffff87ffff, 0x3ff8ffc7fffff03f, 0x3ffffc0ffffffc0, 0x3f00fffffff18ff, 0xc07fe0f8ffffffff, 0xfc07fffffc000fff, 0xfffff000007fff00, 0x7ffff]) (certificateNat [0x2cb552da54836b5b, 0x2d38b5c54891500b, 0x3922b2c0555a6546, 0x26309acba5d18ae, 0xc6ee0f09244e555, 0x207739a6980c4e37, 0xe38f80383077de00, 0xc387ce38]) 96) 6 b5Data
def b5CutsFor (i : Nat) := b5Cuts
theorem b5CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b5CutsFor i) : x ∈ b5Cuts := by
  exact hx
def b5Check (i : Nat) := dagCheckNode b5Mask b5Goal b5Chart (dagKnownCloses b5Goal (b5CutsFor i)) 12 b5States noMoves b5Links b5Sample b5Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b5Autos : DagMovesOK b5Mask b5Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b5Roots : dagCheckRoots b5Mask b5Goal b5Chart (dagKnownCloses b5Goal b5Cuts) b5Witnesses (dagRef 12 b5States noMoves b5Links 0) b5Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b5Block0 : treeBlock 0 12 b5Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b5Blocks : treeBlock 0 12 b5Check = true := b5Block0
def b5Known : Known b5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b5Bound : Lower b5Mask b5Stock b5Goal 7 := by
  apply lowerDag _ _ _ _ b5Autos _ _ _ b5Known _ b5Roots b5Blocks b5CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b5Stock; decide +kernel
  · decide +kernel
  · simp only [b5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b6Mask : Nat := 0x7777777777777777
def b6Goal : Nat := 0x6660606062206000
def b6Stock : List Nat := [0x2222222222222222, 0x4444444444444444, 0x7070707070707070, 0x7700770077007700, 0x7777000077770000, 0x7777777700000000]
def b6Witnesses : List (Nat × Nat × Nat) := [(0x2222222222222222, 13, 12), (0x4444444444444444, 14, 12), (0x7070707070707070, 13, 9), (0x7700770077007700, 13, 5), (0x7777000077770000, 21, 5), (0x7777777700000000, 37, 5)]
def b6Fact : (Nat × List Nat × Nat × Nat) := (b6Mask, b6Stock, 9, b6Goal)
def b6Cuts : List (Nat × List Nat × Nat × Nat) := []
def b6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 14, 21, 25, 37, 38, 58, 29, 30, 45, 46, 53, 5, 22, 26, 41, 42, 49, 50, 60, 0, 1, 2, 4], rfl⟩
def b6Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x1020041002b701, 0x32c014e80844031, 0x84428200209087c, 0xb60057406b8013d0, 0x1002])) (.leaf (certificateNat [0x8019d00888022040, 0x8cd18428af8045, 0x5c80046e92c40208, 0xa1d38b69a10012ba, 0x800]))) (.branch (.leaf (certificateNat [0x80118004620a2004, 0x5b04290a1255084, 0x5be039601a740c22, 0x3300d20046001099, 0x8a02])) (.leaf (certificateNat [0xa00a5d8926c32c04, 0xb3ce011b006c0025, 0xb4da9a004940167, 0xbe0096002746c840, 0x3ab7])))) (.branch (.branch (.leaf (certificateNat [0x601a4008c0023106, 0x86a14319802550a6, 0x8ac040e81e440e60, 0x9e8081002121c7c0, 0x5d01])) (.leaf (certificateNat [0x3a98400586a28b50, 0x1ac008e80244546, 0x134004c6b245587c, 0xa1008f002675c8c0, 0x7201]))) (.branch (.leaf (certificateNat [0x5998acc850022730, 0x93cda000428012, 0xdc000850027b3872, 0xaecf85002b73c3f9, 0x9600])) (.leaf (certificateNat [0xfb9b6dc946e29f70, 0xac1da2a0508016, 0xdbade9cef2b1787c, 0xf97c7c3]))))) 17) (packedAt (.leaf 0x0) 1) 7 0 1
def b6States := dagTrace b6Mask b6Stock 8 b6Data
def b6HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0x5a07) (.leaf 0x94c3)) (.branch (.leaf 0x1064) (.leaf 0x2908))) (.branch (.branch (.leaf 0x21a2) (.leaf 0x2434)) (.branch (.leaf 0xaa92) (.leaf 0x1090)))) 1)
def b6HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x8a00004830a00b80, 0x850a1200d])) (.leaf (certificateNat [0x43302011e0804180, 0x3214b0e140d4]))) 7)
def b6HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc0000e3b80002fe5, 0x24924bf43bf1a8b1, 0x13fd24dfc47b9bf0, 0x7bdaab036cb])) (.leaf (certificateNat [0x4780a4e3476c56dd, 0xde10a9dcd6b5f6, 0xd3d0001813c00000, 0xe041459]))) (.leaf (certificateNat [0xc143653f4c9192b3, 0xae4a2444c292b9bf, 0xe0ff5444a635b18f, 0x1c2bd9080000]))) (.branch (.leaf (certificateNat [0x6d235279b8f7f682, 0x53c272c6ed6e7763, 0x8c190d3a0c7e7888, 0x6474ba3307d4])) (.leaf (certificateNat [0xc57ef0a0000, 0x6d93aa5ea19ae000, 0x652cee0000000077, 0x1051d2a46])))) (.branch (.branch (.branch (.leaf (certificateNat [0x30001bb28000414c, 0xf4a7a24f5258b88c, 0x8a034157b205c3a, 0x67206a4e666e])) (.leaf 0x72f3)) (.leaf (certificateNat [0x400017510263229d, 0x830000ebe569e780, 0x3a1a83c2fad6b0a8, 0xc6d001886306]))) (.branch (.leaf (certificateNat [0x9b2540002ad3d849, 0x96fd57441bd60088, 0x87e0a0256e00cd8, 0x19ce50bff7b6])) (.leaf (certificateNat [0xbc0523ed0419703e, 0x5add8bc7a9c0f8df, 0xb9ea09e0ea5c4, 0x615a0001eb90]))))) 15)
def b6Links := stateLookup b6HasEdges b6HashSeeds b6HashSlots 32 146 7
def b6Sample : Nat × Nat := ((certificateNat [0x8d468350b0d85239, 0x42c1e0e078522d18, 0x8150e034180d0886, 0x611098580d088542, 0xd0385826048640c2, 0x3868260e054783a0, 0x120d1886478390b0, 0x3a02834780d1e078, 0x120942c261486464, 0x983419188545426, 0x4582d06038301912, 0x3a03038343a1089, 0x902894543a028547, 0x2c150d078623]), 49)
def b6Tags := dagTraceTags b6Mask 49 (dagTagBases b6Stock (certificateNat [0xc0c568d6adc89f9d, 0x3cedfdf92e52a46e, 0xbba1ff349f8eabaf, 0x3fdd1632cc8cef6, 0xeb93a0aac]) (certificateNat [0xc084688229808899, 0x39f55d9b260aa044, 0xaba93a7c998ca9a3, 0x3bc51656fe0eee4, 0xa9976daa6]) 49) 8 b6Data
def b6CutsFor (i : Nat) := b6Cuts
theorem b6CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b6CutsFor i) : x ∈ b6Cuts := by
  exact hx
def b6Check (i : Nat) := dagCheckNode b6Mask b6Goal b6Chart (dagKnownCloses b6Goal (b6CutsFor i)) 125 b6States noMoves b6Links b6Sample b6Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b6Autos : DagMovesOK b6Mask b6Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b6Roots : dagCheckRoots b6Mask b6Goal b6Chart (dagKnownCloses b6Goal b6Cuts) b6Witnesses (dagRef 125 b6States noMoves b6Links 0) b6Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b6Block0 : treeBlock 0 76 b6Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b6Block76 : treeBlock 76 49 b6Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b6Blocks : treeBlock 0 125 b6Check = true := (@treeBlock_merge 0 76 49 b6Check b6Block0 b6Block76)
def b6Known : Known b6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b6Bound : Lower b6Mask b6Stock b6Goal 9 := by
  apply lowerDag _ _ _ _ b6Autos _ _ _ b6Known _ b6Roots b6Blocks b6CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b6Stock; decide +kernel
  · decide +kernel
  · simp only [b6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b7Mask : Nat := 0xf0000000f0
def b7Goal : Nat := 0xe000000080
def b7Stock : List Nat := [0xa0000000a0, 0xc0000000c0, 0xf000000000]
def b7Witnesses : List (Nat × Nat × Nat) := [(0xa0000000a0, 37, 36), (0xc0000000c0, 38, 36), (0xf000000000, 37, 5)]
def b7Fact : (Nat × List Nat × Nat × Nat) := (b7Mask, b7Stock, 4, b7Goal)
def b7Cuts : List (Nat × List Nat × Nat × Nat) := []
def b7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[37, 38, 7, 39, 37, 37, 37, 37, 37, 37, 37, 37, 5, 4, 6, 36, 5, 5, 5, 5, 5, 5, 5, 5], rfl⟩
def b7Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0x701) 11) (packedAt (.leaf 0x0) 1) 1 0 1
def b7States := dagTrace b7Mask b7Stock 3 b7Data
def b7HasEdges : Nat → Nat := (packedAt (.leaf 0x1) 1)
def b7HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b7HashSlots : Nat → Nat := (packedAt (.leaf 0x9d400) 10)
def b7Links := stateLookup b7HasEdges b7HashSeeds b7HashSlots 1 2 2
def b7Sample : Nat × Nat := ((certificateNat [0x940a250301c0a07, 0x40807120980c2612, 0xc270289c08260209, 0x60309448071209c0, 0x209c0a2]), 16)
def b7Tags := dagTraceTags b7Mask 16 (dagTagBases b7Stock 0xefbcdf73becf 0x182824124205 16) 3 b7Data
def b7CutsFor (i : Nat) := b7Cuts
theorem b7CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b7CutsFor i) : x ∈ b7Cuts := by
  exact hx
def b7Check (i : Nat) := dagCheckNode b7Mask b7Goal b7Chart (dagKnownCloses b7Goal (b7CutsFor i)) 1 b7States noMoves b7Links b7Sample b7Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b7Autos : DagMovesOK b7Mask b7Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b7Roots : dagCheckRoots b7Mask b7Goal b7Chart (dagKnownCloses b7Goal b7Cuts) b7Witnesses (dagRef 1 b7States noMoves b7Links 0) b7Stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b7Block0 : treeBlock 0 1 b7Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b7Blocks : treeBlock 0 1 b7Check = true := b7Block0
def b7Known : Known b7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b7Bound : Lower b7Mask b7Stock b7Goal 4 := by
  apply lowerDag _ _ _ _ b7Autos _ _ _ b7Known _ b7Roots b7Blocks b7CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b7Stock; decide +kernel
  · decide +kernel
  · simp only [b7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b8Mask : Nat := 0xf0f0f0f00000000
def b8Goal : Nat := 0xe08080800000000
def b8Stock : List Nat := [0xa0a0a0a00000000, 0xc0c0c0c00000000, 0xf000f0000000000, 0xf0f000000000000]
def b8Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0a00000000, 35, 34), (0xc0c0c0c00000000, 35, 33), (0xf000f0000000000, 58, 50), (0xf0f000000000000, 58, 42)]
def b8Fact : (Nat × List Nat × Nat × Nat) := (b8Mask, b8Stock, 5, b8Goal)
def b8Cuts : List (Nat × List Nat × Nat × Nat) := []
def b8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[35, 58, 43, 51, 57, 59, 35, 35, 35, 35, 35, 35, 41, 42, 49, 50, 32, 33, 34, 40, 48, 56, 41, 41], rfl⟩
def b8Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0x30008f01) 15) (packedAt (.leaf 0x0) 1) 2 0 1
def b8States := dagTrace b8Mask b8Stock 4 b8Data
def b8HasEdges : Nat → Nat := (packedAt (.leaf 0x3) 1)
def b8HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b8HashSlots : Nat → Nat := (packedAt (.leaf 0x240007d) 7)
def b8Links := stateLookup b8HasEdges b8HashSeeds b8HashSlots 1 4 2
def b8Sample : Nat × Nat := ((certificateNat [0xac522b1108c4223, 0x45239190cc623315, 0x43a150e87039188e, 0x31488c40231c0e86, 0x8ac64231888c542, 0xcc4233140ac442b1, 0x5039108e46033110, 0x3a140e8443a180e4, 0x188ec543b148ec60, 0x8c50231c0ec643b, 0xc642b188ac402b18, 0x433148cc40331c0a, 0x9150e440391c0cc5, 0x88e8523a100e8643, 0xec503b110ec423b1, 0x5033180ac7023180, 0x100ec423a110e4]), 60)
def b8Tags := dagTraceTags b8Mask 60 (dagTagBases b8Stock (certificateNat [0xfbfc7fffe3fff1ff, 0xccdff8ffffc7ffe3, 0xff0ebff0f3ff8e0f, 0xf3fff03fff00]) (certificateNat [0xa4070220a092a0d5, 0x4c20864414425462, 0xdb01512e8669086b, 0xe248eb92418]) 60) 4 b8Data
def b8CutsFor (i : Nat) := b8Cuts
theorem b8CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b8CutsFor i) : x ∈ b8Cuts := by
  exact hx
def b8Check (i : Nat) := dagCheckNode b8Mask b8Goal b8Chart (dagKnownCloses b8Goal (b8CutsFor i)) 2 b8States noMoves b8Links b8Sample b8Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b8Autos : DagMovesOK b8Mask b8Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b8Roots : dagCheckRoots b8Mask b8Goal b8Chart (dagKnownCloses b8Goal b8Cuts) b8Witnesses (dagRef 2 b8States noMoves b8Links 0) b8Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b8Block0 : treeBlock 0 2 b8Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b8Blocks : treeBlock 0 2 b8Check = true := b8Block0
def b8Known : Known b8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b8Bound : Lower b8Mask b8Stock b8Goal 5 := by
  apply lowerDag _ _ _ _ b8Autos _ _ _ b8Known _ b8Roots b8Blocks b8CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b8Stock; decide +kernel
  · decide +kernel
  · simp only [b8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b9Mask : Nat := 0x4444444444444444
def b9Goal : Nat := 0x4440404040004000
def b9Stock : List Nat := [0x4040404040404040, 0x4400440044004400, 0x4444000044440000, 0x4444444400000000]
def b9Witnesses : List (Nat × Nat × Nat) := [(0x4040404040404040, 14, 10), (0x4400440044004400, 14, 6), (0x4444000044440000, 58, 42), (0x4444444400000000, 38, 6)]
def b9Fact : (Nat × List Nat × Nat × Nat) := (b9Mask, b9Stock, 5, b9Goal)
def b9Cuts : List (Nat × List Nat × Nat × Nat) := []
def b9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[14, 38, 58, 30, 46, 54, 62, 14, 14, 14, 14, 14, 22, 26, 42, 50, 2, 6, 10, 18, 34, 22, 22, 22], rfl⟩
def b9Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0xf01) 12) (packedAt (.leaf 0x0) 1) 1 0 1
def b9States := dagTrace b9Mask b9Stock 4 b9Data
def b9HasEdges : Nat → Nat := (packedAt (.leaf 0x1) 1)
def b9HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b9HashSlots : Nat → Nat := (packedAt (.leaf 0x9b400) 10)
def b9Links := stateLookup b9HasEdges b9HashSeeds b9HashSlots 1 2 2
def b9Sample : Nat × Nat := ((certificateNat [0x782c1e050380c0e, 0x8542e110980c260d, 0x43a0d0e864360b0d, 0xe0b038040e190e85, 0x50780c1e15038340, 0x982c2601098241e0, 0x142e030b86426150, 0x36090d80c36110b8, 0x110e8243a050e844, 0xf8543e0d0f82c3e, 0x8041e11038240e19, 0x42605098641e1507, 0xe0d0b82c2e010b82, 0x50d83436010d8642, 0xf80c3e0b0e8043a1, 0x640e110f8243e050, 0x36090b8342611078, 0x43e030e814]), 63)
def b9Tags := dagTraceTags b9Mask 63 (dagTagBases b9Stock (certificateNat [0xdff3ffff1ffff1ff, 0x35fe3cfff1c3ff27, 0x1cbfe073ff01c3e3, 0xf9fffc1ffff01fe]) (certificateNat [0x2018100104912095, 0xa11914310916325, 0x3525d46d2151ae3, 0x704835924c11ac]) 63) 4 b9Data
def b9CutsFor (i : Nat) := b9Cuts
theorem b9CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b9CutsFor i) : x ∈ b9Cuts := by
  exact hx
def b9Check (i : Nat) := dagCheckNode b9Mask b9Goal b9Chart (dagKnownCloses b9Goal (b9CutsFor i)) 1 b9States noMoves b9Links b9Sample b9Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b9Autos : DagMovesOK b9Mask b9Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b9Roots : dagCheckRoots b9Mask b9Goal b9Chart (dagKnownCloses b9Goal b9Cuts) b9Witnesses (dagRef 1 b9States noMoves b9Links 0) b9Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b9Block0 : treeBlock 0 1 b9Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b9Blocks : treeBlock 0 1 b9Check = true := b9Block0
def b9Known : Known b9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b9Bound : Lower b9Mask b9Stock b9Goal 5 := by
  apply lowerDag _ _ _ _ b9Autos _ _ _ b9Known _ b9Roots b9Blocks b9CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b9Stock; decide +kernel
  · decide +kernel
  · simp only [b9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b10Mask : Nat := 0x2222222222222222
def b10Goal : Nat := 0x2220202022202000
def b10Stock : List Nat := [0x2020202020202020, 0x2200220022002200, 0x2222000022220000, 0x2222222200000000]
def b10Witnesses : List (Nat × Nat × Nat) := [(0x2020202020202020, 13, 9), (0x2200220022002200, 13, 5), (0x2222000022220000, 21, 5), (0x2222222200000000, 37, 5)]
def b10Fact : (Nat × List Nat × Nat × Nat) := (b10Mask, b10Stock, 5, b10Goal)
def b10Cuts : List (Nat × List Nat × Nat × Nat) := []
def b10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 21, 25, 37, 29, 45, 53, 57, 61, 13, 13, 13, 5, 41, 49, 1, 9, 17, 33, 5, 5, 5, 5, 5], rfl⟩
def b10Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0xf01) 12) (packedAt (.leaf 0x0) 1) 1 0 1
def b10States := dagTrace b10Mask b10Stock 4 b10Data
def b10HasEdges : Nat → Nat := (packedAt (.leaf 0x1) 1)
def b10HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b10HashSlots : Nat → Nat := (packedAt (.leaf 0x185) 9)
def b10Links := stateLookup b10HasEdges b10HashSeeds b10HashSlots 1 2 2
def b10Sample : Nat × Nat := ((certificateNat [0x8540a15048340a0d, 0x40a2508864121908, 0x239188d4522d1089, 0x514834020d188e45, 0x4864021918854021, 0x74121d0287462191, 0x6225148940225088, 0x35108b4122d028b4, 0x48e44235088d40a, 0x8f4523d108e42239, 0x4121510834220d18, 0x21d108640a191085, 0x504894621d148740, 0x8d4622d008b4222, 0xf40a3d008e452350, 0x620d108f4223d048, 0x35088b4421d14854, 0x23d028e412]), 63)
def b10Tags := dagTraceTags b10Mask 63 (dagTagBases b10Stock (certificateNat [0xdff7fcfc7ff8f3cf, 0x36fccf9fc71f9e99, 0x1dbf87f3fc0ff38f, 0xf1ffc01fff801f8]) (certificateNat [0x2010010012080045, 0x912142242491289, 0x25054064849228a, 0xf0a355c930d5f0]) 63) 4 b10Data
def b10CutsFor (i : Nat) := b10Cuts
theorem b10CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b10CutsFor i) : x ∈ b10Cuts := by
  exact hx
def b10Check (i : Nat) := dagCheckNode b10Mask b10Goal b10Chart (dagKnownCloses b10Goal (b10CutsFor i)) 1 b10States noMoves b10Links b10Sample b10Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b10Autos : DagMovesOK b10Mask b10Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b10Roots : dagCheckRoots b10Mask b10Goal b10Chart (dagKnownCloses b10Goal b10Cuts) b10Witnesses (dagRef 1 b10States noMoves b10Links 0) b10Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b10Block0 : treeBlock 0 1 b10Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b10Blocks : treeBlock 0 1 b10Check = true := b10Block0
def b10Known : Known b10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b10Bound : Lower b10Mask b10Stock b10Goal 5 := by
  apply lowerDag _ _ _ _ b10Autos _ _ _ b10Known _ b10Roots b10Blocks b10CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b10Stock; decide +kernel
  · decide +kernel
  · simp only [b10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b11Mask : Nat := 0xee00ee00ee00ee
def b11Goal : Nat := 0xe800e800a00080
def b11Stock : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xe000e000e000e0, 0xee000000ee0000, 0xee00ee00000000]
def b11Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00aa00aa, 7, 6), (0xcc00cc00cc00cc, 7, 5), (0xe000e000e000e0, 7, 3), (0xee000000ee0000, 21, 5), (0xee00ee00000000, 35, 3)]
def b11Fact : (Nat × List Nat × Nat × Nat) := (b11Mask, b11Stock, 7, b11Goal)
def b11Cuts : List (Nat × List Nat × Nat × Nat) := []
def b11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 21, 35, 37, 38, 23, 39, 51, 53, 54, 55, 7, 5, 19, 22, 49, 50, 1, 2, 3, 6, 17, 18, 33], rfl⟩
def b11Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x54010d0208012b01, 0x5907200649050e04, 0x3401610a44094801, 0xb00fa20e740d2401])) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b11States := dagTrace b11Mask b11Stock 6 b11Data
def b11HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0x194b) (.leaf 0x0)) 1)
def b11HashSeeds : Nat → Nat := (packedAt (.leaf 0xe100) 4)
def b11HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x8e52434d9fe06, 0x47c80003c0c8ce, 0x5b164a0000000003, 0x9e83])) (.leaf (certificateNat [0xcc42058000001be1, 0x774800191c]))) 13)
def b11Links := stateLookup b11HasEdges b11HashSeeds b11HashSlots 4 24 5
def b11Sample : Nat × Nat := ((certificateNat [0x8540c070281c0607, 0xc2c170985c221502, 0xa251108c42230188, 0x3110980c26108940, 0x88d46433188cc263, 0x1c0207190d82c361, 0x2150b01c2607010, 0x17188542c1509854, 0x885c0c170285c06, 0x88c04230088c2417, 0x402251908c622309, 0x4260b09804261889, 0x70309c0a270189c6, 0x88cc06331109c422, 0xd44433108cc24330, 0xc36108d42235028, 0x37098dc4436090d8, 0x881c6437188dc2c, 0x85444071081c2407, 0xc4215090540c1501, 0x4171885c04170085, 0x30888c0c230288c6, 0x88940c2501894242, 0x980a260189844250, 0x4270089c4226090, 0x271889c2c270989c, 0xb0cc0433008cc64]), 96)
def b11Tags := dagTraceTags b11Mask 96 (dagTagBases b11Stock (certificateNat [0xf8fff8fffff3cfff, 0xf0fdf3e7ff87ffff, 0xfff87f87ff1fff3f, 0xffe0ffc1fffe3c7f, 0xff0fc0781fff87ff, 0xe00007f87fff0001, 0x7ffffffe000fff80, 0xfffff800]) (certificateNat [0xa8eb58dabb52cdbb, 0x56ed72e52adaaaca, 0xd72dd53d5f15af2d, 0x112032006484144e, 0x8ecfc07084111810, 0x9e226621fa4606b9, 0x6498c4b0080bab00, 0x18440646]) 96) 6 b11Data
def b11CutsFor (i : Nat) := b11Cuts
theorem b11CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b11CutsFor i) : x ∈ b11Cuts := by
  exact hx
def b11Check (i : Nat) := dagCheckNode b11Mask b11Goal b11Chart (dagKnownCloses b11Goal (b11CutsFor i)) 16 b11States noMoves b11Links b11Sample b11Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b11Autos : DagMovesOK b11Mask b11Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b11Roots : dagCheckRoots b11Mask b11Goal b11Chart (dagKnownCloses b11Goal b11Cuts) b11Witnesses (dagRef 16 b11States noMoves b11Links 0) b11Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b11Block0 : treeBlock 0 16 b11Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b11Blocks : treeBlock 0 16 b11Check = true := b11Block0
def b11Known : Known b11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b11Bound : Lower b11Mask b11Stock b11Goal 7 := by
  apply lowerDag _ _ _ _ b11Autos _ _ _ b11Known _ b11Roots b11Blocks b11CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b11Stock; decide +kernel
  · decide +kernel
  · simp only [b11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b12Mask : Nat := 0xaaaaaaaa
def b12Goal : Nat := 0xaaa0a880
def b12Stock : List Nat := [0x88888888, 0xa0a0a0a0, 0xaa00aa00, 0xaaaa0000]
def b12Witnesses : List (Nat × Nat × Nat) := [(0x88888888, 7, 5), (0xa0a0a0a0, 7, 3), (0xaa00aa00, 11, 3), (0xaaaa0000, 21, 5)]
def b12Fact : (Nat × List Nat × Nat × Nat) := (b12Mask, b12Stock, 5, b12Goal)
def b12Cuts : List (Nat × List Nat × Nat × Nat) := []
def b12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 21, 25, 15, 23, 27, 29, 31, 7, 7, 5, 19, 1, 3, 9, 17, 5, 5, 5, 5, 5, 5], rfl⟩
def b12Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0x26008f01) 15) (packedAt (.leaf 0x0) 1) 2 0 1
def b12States := dagTrace b12Mask b12Stock 4 b12Data
def b12HasEdges : Nat → Nat := (packedAt (.leaf 0x3) 1)
def b12HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b12HashSlots : Nat → Nat := (packedAt (.leaf 0x161000880000) 9)
def b12Links := stateLookup b12HasEdges b12HashSeeds b12HashSlots 1 5 2
def b12Sample : Nat × Nat := ((certificateNat [0x82c060b0281c0607, 0x40a15048340a0d04, 0x2190486426170885, 0xb0981c02070986c2, 0x183c020d0982c020, 0x5402150483c0a0f0, 0x22170285c0617098, 0x1b0186c261900864, 0x48740a1d0886c12, 0x81c12070987c221d, 0x4060d0882c0a0b08, 0x6150983c020f0883, 0x9018640217048540, 0x9874021d0086c0a1, 0x7c121f0287c061f0, 0x12170883c260d088, 0x87c061d0286c]), 60)
def b12Tags := dagTraceTags b12Mask 60 (dagTagBases b12Stock (certificateNat [0x3bbc933e39cef90f, 0x3cdff1fcfc1ff31f, 0xfc0effe3f3fe0fce, 0xf3ffc03fff00]) (certificateNat [0x244626420c62a905, 0x2820840104084005, 0xd801100804900802, 0xe202ab2520a]) 60) 4 b12Data
def b12CutsFor (i : Nat) := b12Cuts
theorem b12CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b12CutsFor i) : x ∈ b12Cuts := by
  exact hx
def b12Check (i : Nat) := dagCheckNode b12Mask b12Goal b12Chart (dagKnownCloses b12Goal (b12CutsFor i)) 2 b12States noMoves b12Links b12Sample b12Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b12Autos : DagMovesOK b12Mask b12Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b12Roots : dagCheckRoots b12Mask b12Goal b12Chart (dagKnownCloses b12Goal b12Cuts) b12Witnesses (dagRef 2 b12States noMoves b12Links 0) b12Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b12Block0 : treeBlock 0 2 b12Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b12Blocks : treeBlock 0 2 b12Check = true := b12Block0
def b12Known : Known b12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b12Bound : Lower b12Mask b12Stock b12Goal 5 := by
  apply lowerDag _ _ _ _ b12Autos _ _ _ b12Known _ b12Roots b12Blocks b12CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b12Stock; decide +kernel
  · decide +kernel
  · simp only [b12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b13Mask : Nat := 0x6666666666666666
def b13Goal : Nat := 0x6660606062206000
def b13Stock : List Nat := [0x2222222222222222, 0x4444444444444444, 0x6060606060606060, 0x6600660066006600, 0x6666000066660000, 0x6666666600000000]
def b13Witnesses : List (Nat × Nat × Nat) := [(0x6060606060606060, 13, 9), (0x6600660066006600, 13, 5), (0x6666000066660000, 21, 5), (0x6666666600000000, 37, 5)]
def b13Fact : (Nat × List Nat × Nat × Nat) := (b13Mask, b13Stock, 7, b13Goal)
def b13Cuts : List (Nat × List Nat × Nat × Nat) := []
def b13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 14, 21, 25, 37, 38, 58, 29, 30, 45, 46, 53, 5, 22, 26, 41, 42, 49, 50, 1, 2, 6, 9, 10], rfl⟩
def b13Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.leaf (certificateNat [0x7c014a020801b501, 0x4407200690017e04, 0x801b60bb0097408, 0x440520047e034a02])) (.leaf 0xb713b0077406)) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b13States := dagTrace b13Mask b13Stock 6 b13Data
def b13HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0x82b) (.leaf 0x0)) 1)
def b13HashSeeds : Nat → Nat := (packedAt (.leaf 0x1070001) 5)
def b13HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xed64ec6ede000, 0xbc2a4bc823b091e0, 0x354b07298537a1, 0x5948])) (.leaf (certificateNat [0x953c470000a8d787, 0x620c49b]))) 13)
def b13Links := stateLookup b13HasEdges b13HashSeeds b13HashSlots 5 23 5
def b13Sample : Nat × Nat := ((certificateNat [0x380c0e048340a0d, 0x41219088540a1505, 0xa250d0782c1e0886, 0xd110980c26108940, 0xb0d86235150b8522, 0xe86239148e464360, 0x20d190e8543a0d0, 0xe0b038040e14834, 0xb05402151503834, 0x8643419008646215, 0x4121d02874621914, 0x41e050780c1e0887, 0x6188945225008942, 0x909854260b098042, 0xb8422d048b40a2d1, 0xa35110b8142e030, 0x36030d84235088d4, 0x88e41239110d824, 0xe8243a050e84239, 0x82c3e188f4523d11, 0xc0d190f8543e0d0f, 0xe10834220d050340, 0x1038240e048380a0, 0x542415048540c151, 0x2419050640a19108, 0x1d0b074021d10864, 0x1078621d1487434]), 96)
def b13Tags := dagTraceTags b13Mask 96 (dagTagBases b13Stock (certificateNat [0xc71c38ffc3194cf3, 0x3ce6b30c7ffc3c31, 0x8003c3ce38e3c700, 0x3fffffe1ff07ff3f, 0x3ff8c3cffc3ffff0, 0xffc3ffffc0fc07fe, 0xff0007ffc0ff03f0, 0xfffc00fffc03ff, 0x3fffffff800]) (certificateNat [0xc71c38fb43194cf3, 0xbce6b30c6668f031, 0x99970fce38e3c704, 0x924812088021515, 0x3268c24a08444440, 0x308889924049124c, 0x9202a49598b703a0, 0x22dde800591112e4, 0x6222233924933019]) 96) 6 b13Data
def b13CutsFor (i : Nat) := b13Cuts
theorem b13CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b13CutsFor i) : x ∈ b13Cuts := by
  exact hx
def b13Check (i : Nat) := dagCheckNode b13Mask b13Goal b13Chart (dagKnownCloses b13Goal (b13CutsFor i)) 19 b13States noMoves b13Links b13Sample b13Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b13Autos : DagMovesOK b13Mask b13Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b13Roots : dagCheckRoots b13Mask b13Goal b13Chart (dagKnownCloses b13Goal b13Cuts) b13Witnesses (dagRef 19 b13States noMoves b13Links 0) b13Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b13Block0 : treeBlock 0 19 b13Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b13Blocks : treeBlock 0 19 b13Check = true := b13Block0
def b13Known : Known b13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b13Bound : Lower b13Mask b13Stock b13Goal 7 := by
  apply lowerDag _ _ _ _ b13Autos _ _ _ b13Known _ b13Roots b13Blocks b13CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b13Stock; decide +kernel
  · decide +kernel
  · simp only [b13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b14Mask : Nat := 0xc0c0c0c0c0c0c0c
def b14Goal : Nat := 0xc08080808000800
def b14Stock : List Nat := [0x808080808080808, 0xc000c000c000c00, 0xc0c00000c0c0000, 0xc0c0c0c00000000]
def b14Witnesses : List (Nat × Nat × Nat) := [(0x808080808080808, 11, 10), (0xc000c000c000c00, 11, 3), (0xc0c00000c0c0000, 58, 42), (0xc0c0c0c00000000, 35, 3)]
def b14Fact : (Nat × List Nat × Nat × Nat) := (b14Mask, b14Stock, 5, b14Goal)
def b14Cuts : List (Nat × List Nat × Nat × Nat) := []
def b14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 35, 58, 27, 43, 51, 59, 11, 11, 11, 11, 11, 19, 26, 42, 50, 2, 3, 10, 18, 34, 19, 19, 19], rfl⟩
def b14Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0xf01) 12) (packedAt (.leaf 0x0) 1) 1 0 1
def b14States := dagTrace b14Mask b14Stock 4 b14Data
def b14HasEdges : Nat → Nat := (packedAt (.leaf 0x1) 1)
def b14HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b14HashSlots : Nat → Nat := (packedAt (.leaf 0x185) 9)
def b14Links := stateLookup b14HasEdges b14HashSeeds b14HashSlots 1 2 2
def b14Sample : Nat × Nat := ((certificateNat [0x6c261b0502c060b, 0xc542b1108c06230d, 0x43a0d0e86433098c, 0xb0982c040b190e85, 0x506c061b1502c340, 0x8c26230108c241b0, 0x142b018ac6423150, 0x33090cc0633110ac, 0x110e8243a050e844, 0xec543b0d0ec263b, 0xc041b1102c240b19, 0x4230508c641b1506, 0xb0d0ac262b010ac2, 0x50cc3433010cc642, 0xec063b098e8043a1, 0x640b110ec243b050, 0x33090ac34231106c, 0x43b018e814]), 63)
def b14Tags := dagTraceTags b14Mask 63 (dagTagBases b14Stock (certificateNat [0xdff3ffff1ffff1ff, 0x35fe3cfff1c3ff27, 0x1cbfe073ff01c3e3, 0xf9fffc1ffff01fe]) (certificateNat [0x2018100104912095, 0xa11914310916325, 0x3525d46d2151ae3, 0x704835924c11ac]) 63) 4 b14Data
def b14CutsFor (i : Nat) := b14Cuts
theorem b14CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b14CutsFor i) : x ∈ b14Cuts := by
  exact hx
def b14Check (i : Nat) := dagCheckNode b14Mask b14Goal b14Chart (dagKnownCloses b14Goal (b14CutsFor i)) 1 b14States noMoves b14Links b14Sample b14Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b14Autos : DagMovesOK b14Mask b14Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b14Roots : dagCheckRoots b14Mask b14Goal b14Chart (dagKnownCloses b14Goal b14Cuts) b14Witnesses (dagRef 1 b14States noMoves b14Links 0) b14Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b14Block0 : treeBlock 0 1 b14Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b14Blocks : treeBlock 0 1 b14Check = true := b14Block0
def b14Known : Known b14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b14Bound : Lower b14Mask b14Stock b14Goal 5 := by
  apply lowerDag _ _ _ _ b14Autos _ _ _ b14Known _ b14Roots b14Blocks b14CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b14Stock; decide +kernel
  · decide +kernel
  · simp only [b14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b15Mask : Nat := 0xeeeeeeeeeeeeeeee
def b15Goal : Nat := 0xeee8e8e8eaa0e880
def b15Stock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xe0e0e0e0e0e0e0e0, 0xee00ee00ee00ee00, 0xeeee0000eeee0000, 0xeeeeeeee00000000]
def b15Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 7, 6), (0xcccccccccccccccc, 7, 5), (0xe0e0e0e0e0e0e0e0, 7, 3), (0xee00ee00ee00ee00, 11, 3), (0xeeee0000eeee0000, 21, 5), (0xeeeeeeee00000000, 35, 3)]
def b15Fact : (Nat × List Nat × Nat × Nat) := (b15Mask, b15Stock, 10, b15Goal)
def b15Cuts : List (Nat × List Nat × Nat × Nat) := [b3Fact, b0Fact, b11Fact, b12Fact, b13Fact, b14Fact]
def b15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 14, 21, 25, 35, 37, 38, 58, 15, 23, 5, 19, 22, 26, 41, 42, 49, 50, 1, 2, 3, 6], rfl⟩
def b15Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xa00910041002b701, 0x99c148a08f8023, 0x53e004e810d30772, 0x910041a1af80b6f8, 0x3a00])) (.leaf (certificateNat [0x606cb00e1004fc01, 0x19d0052802cf44a, 0x13f405a692b0044b, 0xd3015f008dd033a0, 0x3a27]))) (.leaf (certificateNat [0x700adc8a980ab004, 0x13ac010e8067e022, 0x9d00d6e040f0122, 0xbe41df00cdf057c0, 0x2297]))) (.branch (.branch (.leaf (certificateNat [0x20099c148a08f802, 0x851f005c80726024, 0x737c35f002740b69, 0xb9004fc02271c7c0, 0x8101])) (.leaf (certificateNat [0xe80b7d49f204f801, 0x80be15a9806f8027, 0xf95825]))) (.leaf (certificateNat [0x3023900544040e01, 0x8099cda980cb0059, 0x2ac011380326023c, 0xb9421f004b001720, 0x9904])))) 17) (packedAt (.leaf 0x0) 1) 7 0 1
def b15States := dagTrace b15Mask b15Stock 9 b15Data
def b15HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0xe48f) (.leaf 0x471)) (.leaf 0x4908)) (.branch (.branch (.leaf 0x7a48) (.leaf 0x28b)) (.leaf 0x1385))) 1)
def b15HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x604c1d97800052c1, 0x5bae496])) (.leaf 0x4048981048)) 6)
def b15HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x19f29f406ce0169a, 0xd5b712974bf0afdc, 0x348b14594cb9d8f, 0x35852a7fcc6])) (.leaf (certificateNat [0x3ac8c021bf99d135, 0x21bd75b94256645a, 0xf028a91d27c3e1c1, 0xa645185b8df2]))) (.branch (.leaf (certificateNat [0xded27c2c96584442, 0xb8758a5110495f32, 0x5d8da244482fa3d9, 0x2c720000cdba])) (.leaf 0xeb500002064ffd6))) (.branch (.branch (.leaf (certificateNat [0x7a71d80725150000, 0xa4689bbc5c3dfac0, 0x778892cf4242, 0xf1a00019ac8])) (.leaf (certificateNat [0x577168e477e89805, 0x26ea9cbf5051b6da, 0x14a0c07b265a4ef0, 0xd21f915e80f1]))) (.leaf (certificateNat [0x437a0001f93ac31, 0xae00000003c4d800, 0x3220000194678, 0xf6112abc5678])))) 15)
def b15Links := stateLookup b15HasEdges b15HashSeeds b15HashSlots 23 100 7
def b15Sample : Nat × Nat := ((certificateNat [0x82c0c070281c0607, 0x40a0d0502c120b01, 0xa15050380c0e0483, 0x90b05c2617088540, 0xd06c261b08864121, 0x8c06230d0782c1e0, 0x4225028944423108, 0x2b148ac442603098, 0x98cc542e148b454, 0xd86235190cc6233, 0x86239148e464360b, 0x207190e8543a0d0e, 0xb0b01c26070101c0, 0xd02c260b0102c020, 0x34020d1502c520b0, 0x340e0b038040e148, 0xf0283c060f15038, 0x854140f0483c0c, 0x85c62150b0542615, 0xc22170305c0a1701, 0x4190986402190905, 0xb0186c6219148643, 0x906c221b0506c121, 0x78221d048740a1d0, 0x261f09078141e030, 0x230088c341f0b07c, 0x1508c52230988c04]), 96)
def b15Tags := dagTraceTags b15Mask 96 (dagTagBases b15Stock (certificateNat [0xfc3ffc67b9f3fcff, 0xde7f333fff1fffff, 0xffe3e0f87fcfff9b, 0xfff03c1c678c3fc7, 0x780fc3f807fc00ff, 0x7ffff007fffc3e0, 0x800003ff800ffc00, 0xfff0000007ffffff, 0xf8000000000003ff]) (certificateNat [0xac355465a9b1dcdb, 0xd65f332d691d7b5d, 0xb7e2a6ab57cbbb9a, 0x1880200802842546, 0x780a42b002240032, 0xc448cc00632e01a0, 0x18332df800fb800, 0x7d600000279316c7, 0xc0001804022c0377]) 96) 9 b15Data
def b15CutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.leaf (certificateNat [0xc00000000033c7, 0x137c300])) (.leaf (certificateNat [0xbc7000aab000000, 0x1c000400]))) (.leaf (certificateNat [0x30009c000000a041, 0xbc00c000]))) (.branch (.branch (.leaf (certificateNat [0x1013000000000000, 0x236c])) (.leaf 0x2e00f000067003)) (.leaf (certificateNat [0x202000f000000000, 0x18])))) 6) i) b15Cuts
theorem b15CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b15CutsFor i) : x ∈ b15Cuts := by
  exact selectCuts_subset b15Cuts _ x hx
def b15Check (i : Nat) := dagCheckNode b15Mask b15Goal b15Chart (dagKnownCloses b15Goal (b15CutsFor i)) 89 b15States noMoves b15Links b15Sample b15Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b15Autos : DagMovesOK b15Mask b15Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b15Roots : dagCheckRoots b15Mask b15Goal b15Chart (dagKnownCloses b15Goal b15Cuts) b15Witnesses (dagRef 89 b15States noMoves b15Links 0) b15Stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b15Block0 : treeBlock 0 76 b15Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b15Block76 : treeBlock 76 13 b15Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b15Blocks : treeBlock 0 89 b15Check = true := (@treeBlock_merge 0 76 13 b15Check b15Block0 b15Block76)
def b15Known : Known b15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b14Bound) b13Bound) b12Bound) b11Bound) b0Bound) b3Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b15Bound : Lower b15Mask b15Stock b15Goal 10 := by
  apply lowerDag _ _ _ _ b15Autos _ _ _ b15Known _ b15Roots b15Blocks b15CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b15Stock; decide +kernel
  · decide +kernel
  · simp only [b15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def b16Mask : Nat := 0xffaaffaa
def b16Goal : Nat := 0xeaa0e880
def b16Stock : List Nat := [0xaaaaaaaa, 0xcc88cc88, 0xf0a0f0a0, 0xff00ff00, 0xffaa0000]
def b16Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaa, 11, 10), (0xcc88cc88, 7, 5), (0xf0a0f0a0, 7, 3), (0xff00ff00, 11, 3), (0xffaa0000, 21, 5)]
def b16Fact : (Nat × List Nat × Nat × Nat) := (b16Mask, b16Stock, 7, b16Goal)
def b16Cuts : List (Nat × List Nat × Nat × Nat) := []
def b16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 14, 21, 25, 15, 23, 27, 29, 30, 31, 5, 19, 26, 1, 3, 8, 9, 10, 12, 17, 24, 28], rfl⟩
def b16Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x8401490208012b01, 0x280179064a053401, 0x740b440a89092008, 0xb00c])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b16States := dagTrace b16Mask b16Stock 6 b16Data
def b16HasEdges : Nat → Nat := (packedAt (.leaf 0x19b) 1)
def b16HashSeeds : Nat → Nat := (packedAt (.leaf 0xa) 2)
def b16HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xd3cd921c40008bb, 0xa72f67ad00000000, 0xfc81a36aa0002e1e])) (.leaf 0x329015)) 12)
def b16Links := stateLookup b16HasEdges b16HashSeeds b16HashSlots 4 18 4
def b16Sample : Nat × Nat := ((certificateNat [0x82c060b0281c0607, 0x4120d02834140b04, 0xa1506038140e0603, 0x9048642617088540, 0xd06c261b0c064221, 0x1c381e0d078381d0, 0x100b0082c2607008, 0xd00834340b0982c, 0xd038100e0e03410, 0x83c0a0f0183c380e, 0x402150603c140f04, 0xa170185c38150985, 0x90406402190885c0, 0x186c38190d064261, 0x6c221b0506c121b0, 0x181d048740a1d0c0, 0x1e05078301d08874, 0xd07c261f0c07818, 0x1c14070481c381f, 0xc180b0282c220706, 0x40d01834300b0882, 0xe01838300d088341, 0x83c300e048380a0, 0x3c340f0983c100f0, 0x18150485406150e0, 0x170d05c02170c054, 0x50640a190186438]), 96)
def b16Tags := dagTraceTags b16Mask 96 (dagTagBases b16Stock (certificateNat [0xc7fffffe3fe7fcff, 0xc7fb131ffffe1fff, 0x1c3fe1fff83e0e3f, 0xffc00ffff87c1fe3, 0xff9fe3fc1ffffe1f, 0xe03fffe1fffff03f, 0xffffffc0001ffc00, 0xffc00001]) (certificateNat [0x42d65ece0ae17c6f, 0x864b111564caeab2, 0xa8582604c80ac292, 0x11410525201406a2, 0xf51ea3d851204069, 0x9bb5954fbdada139, 0xe631c981a65fd800, 0x1a391991]) 96) 6 b16Data
def b16CutsFor (i : Nat) := b16Cuts
theorem b16CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b16CutsFor i) : x ∈ b16Cuts := by
  exact hx
def b16Check (i : Nat) := dagCheckNode b16Mask b16Goal b16Chart (dagKnownCloses b16Goal (b16CutsFor i)) 13 b16States noMoves b16Links b16Sample b16Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b16Autos : DagMovesOK b16Mask b16Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b16Roots : dagCheckRoots b16Mask b16Goal b16Chart (dagKnownCloses b16Goal b16Cuts) b16Witnesses (dagRef 13 b16States noMoves b16Links 0) b16Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b16Block0 : treeBlock 0 13 b16Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b16Blocks : treeBlock 0 13 b16Check = true := b16Block0
def b16Known : Known b16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b16Bound : Lower b16Mask b16Stock b16Goal 7 := by
  apply lowerDag _ _ _ _ b16Autos _ _ _ b16Known _ b16Roots b16Blocks b16CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b16Stock; decide +kernel
  · decide +kernel
  · simp only [b16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b17Mask : Nat := 0x55aa55aa55aa55aa
def b17Goal : Nat := 0x44a840a840a04080
def b17Stock : List Nat := [0xaa00aa00aa00aa, 0x4488448844884488, 0x50a050a050a050a0, 0x5500550055005500, 0x55aa000055aa0000, 0x55aa55aa00000000]
def b17Witnesses : List (Nat × Nat × Nat) := [(0x4488448844884488, 7, 5), (0x50a050a050a050a0, 7, 3), (0x55aa000055aa0000, 21, 5), (0x55aa55aa00000000, 35, 3)]
def b17Fact : (Nat × List Nat × Nat × Nat) := (b17Mask, b17Stock, 8, b17Goal)
def b17Cuts : List (Nat × List Nat × Nat × Nat) := []
def b17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 14, 21, 35, 37, 58, 23, 30, 39, 46, 51, 53, 5, 19, 26, 42, 49, 60, 1, 3, 8, 10, 12, 17], rfl⟩
def b17Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2002080108017f01, 0x907b00574044403, 0x6001130a7c010f08, 0x2b0f270ecc039002])) (.leaf (certificateNat [0xb60ce4017e0a7a09, 0x2010d801ba0e7c01, 0x6114441359125511, 0x9c016517d0029401]))) (.leaf (certificateNat [0x7404440320020801, 0x4c010f080907b005, 0x6001130cb8037c02, 0x2b112710cc039002]))) (.branch (.leaf (certificateNat [0xd8039c0248013720, 0x87275b2610015724, 0xb002740144298b28, 0x672fd001632d452c])) (.leaf (certificateNat [0x880187245b23c401, 0xd803cc02b4018b26, 0x632db0027401442a, 0x74319730932f672e])))) (.branch (.branch (.branch (.leaf (certificateNat [0x7b13e4014f114b10, 0x2017d8017f157c01, 0x211bb00374024401, 0xc40388021001331c])) (.leaf (certificateNat [0xde1cda1ba21a9e19, 0xf81eb01d]))) (.leaf (certificateNat [0x7b154f144c014b12, 0x7402440120177f16, 0x8801331c211bb003, 0x57219c01371fc402]))) (.branch (.leaf (certificateNat [0xb401973294019330, 0xb0017436d803c002, 0xb401a33a9f397538, 0x801b63fb13db03c])) (.leaf (certificateNat [0xa3359f347533b001, 0xb778b138b037cc01, 0x300112037c010e01, 0x2a082607c0038402]))))) 16) (packedAt (.leaf 0x0) 1) 8 0 1
def b17States := dagTrace b17Mask b17Stock 7 b17Data
def b17HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf 0xa07) (.leaf 0x9054)) (.leaf 0x881)) (.branch (.leaf 0x4422) (.leaf 0x229))) (.branch (.branch (.branch (.leaf 0x2154) (.leaf 0x0)) (.leaf 0x4842)) (.branch (.leaf 0xa88a) (.leaf 0xb51)))) 1)
def b17HashSeeds : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0x109058a1925091f, 0x4041405020120])) (.leaf 0x1c260c0d0000)) (.leaf (certificateNat [0xf041a0005160530, 0x113f14013d571700]))) 8)
def b17HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa809d791f62d6c8a, 0xd00538828f02, 0xee3cbf816e49fe26, 0x9a0f706820800000])) (.leaf (certificateNat [0x2a305615ef84fd21, 0xf924281cbe830000, 0x804500005d7c, 0xb1040000163d0000]))) (.leaf (certificateNat [0x14536b16fa254b89, 0x6e6dc0136f4e7c1e, 0xd175d5731438a04f, 0xc770f76615089487]))) (.branch (.branch (.leaf (certificateNat [0x7f4d213648220000, 0x6f867712, 0x396c5142d0147878, 0xff188a7e1d31693f])) (.leaf (certificateNat [0xb67d76392707, 0x7403be285e473d64, 0xa269cf29fd60]))) (.leaf (certificateNat [0x4a74004be579fb5f, 0x3e0d0523e54ad05c, 0xc7437e2e3f32aa5b, 0x2872208b5d1d3b20])))) (.branch (.branch (.branch (.leaf (certificateNat [0x215681920000278c, 0xa250000051110000, 0x7e4c000000006f27, 0x168d286f8d880f35])) (.leaf (certificateNat [0x9194653a, 0x787ffd71460e3759, 0xee935a9517900155, 0x4b5288443a6b0000]))) (.leaf (certificateNat [0x75349f1ff3763d40, 0x792a0000ae19e81b, 0x8b58197b330b3a3e, 0x5c177e2c0a62ca0a]))) (.branch (.leaf (certificateNat [0x3f85f2065e1a4054, 0x2937273b1f57ef7a, 0x3010b56a2d8e7c41, 0x9a65412f4f5d7567])) (.leaf (certificateNat [0xd50c64963c6e9d01, 0xb4330000b846be5e, 0x648fe17738635a5a, 0x712b2a61d0486051]))))) 16)
def b17Links := stateLookup b17HasEdges b17HashSeeds b17HashSlots 38 171 8
def b17Sample : Nat × Nat := ((certificateNat [0x1c1807060541423, 0xc6233188d4783505, 0x60e1e0e8263a0188, 0x5160b8580e160940, 0x50b878151888c221, 0x8c62251c0e806071, 0x7825188e80a07098, 0x3a1503826151e038, 0x1088c341e0289434, 0x8cc381e0e054543a, 0x542302854422509]), 39)
def b17Tags := dagTraceTags b17Mask 39 (dagTagBases b17Stock (certificateNat [0x775be6faa575c8ff, 0xe00d9bd5df0fa6ed, 0xf548943720ab5146, 0x2cd8dd55f8a]) (certificateNat [0x1302c4b8a4f4c5e0, 0x43e988d04e85a4ae, 0xe57b9c3708eb6167, 0x28c5cddd380]) 39) 7 b17Data
def b17CutsFor (i : Nat) := b17Cuts
theorem b17CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b17CutsFor i) : x ∈ b17Cuts := by
  exact hx
def b17Check (i : Nat) := dagCheckNode b17Mask b17Goal b17Chart (dagKnownCloses b17Goal (b17CutsFor i)) 150 b17States noMoves b17Links b17Sample b17Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b17Autos : DagMovesOK b17Mask b17Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b17Roots : dagCheckRoots b17Mask b17Goal b17Chart (dagKnownCloses b17Goal b17Cuts) b17Witnesses (dagRef 150 b17States noMoves b17Links 0) b17Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b17Block0 : treeBlock 0 76 b17Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b17Block76 : treeBlock 76 74 b17Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b17Blocks : treeBlock 0 150 b17Check = true := (@treeBlock_merge 0 76 74 b17Check b17Block0 b17Block76)
def b17Known : Known b17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b17Bound : Lower b17Mask b17Stock b17Goal 8 := by
  apply lowerDag _ _ _ _ b17Autos _ _ _ b17Known _ b17Roots b17Blocks b17CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b17Stock; decide +kernel
  · decide +kernel
  · simp only [b17Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b18Mask : Nat := 0xf000f000f000f00
def b18Goal : Nat := 0xe0008000a000800
def b18Stock : List Nat := [0xa000a000a000a00, 0xc000c000c000c00, 0xf0000000f000000, 0xf000f0000000000]
def b18Witnesses : List (Nat × Nat × Nat) := [(0xa000a000a000a00, 11, 10), (0xc000c000c000c00, 11, 9), (0xf0000000f000000, 25, 9), (0xf000f0000000000, 58, 26)]
def b18Fact : (Nat × List Nat × Nat × Nat) := (b18Mask, b18Stock, 5, b18Goal)
def b18Cuts : List (Nat × List Nat × Nat × Nat) := []
def b18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 25, 58, 27, 43, 57, 59, 11, 11, 11, 11, 11, 26, 41, 42, 8, 9, 10, 24, 40, 56, 26, 26, 26], rfl⟩
def b18Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0xf01) 12) (packedAt (.leaf 0x0) 1) 1 0 1
def b18States := dagTrace b18Mask b18Stock 4 b18Data
def b18HasEdges : Nat → Nat := (packedAt (.leaf 0x1) 1)
def b18HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b18HashSlots : Nat → Nat := (packedAt (.leaf 0x3e5) 10)
def b18Links := stateLookup b18HasEdges b18HashSeeds b18HashSlots 1 2 2
def b18Sample : Nat × Nat := ((certificateNat [0x6412190502c120b, 0x4542b148ac341b0c, 0x43a0d0e87039148e, 0xb0d02c100b1c0e85, 0xd06410191502c520, 0x6c121b1c06452190, 0x142b048ac301b050, 0x390c0e41239140ac, 0x140e8303a050e850, 0xec543b148ec343b, 0x414191402c300b1c, 0x41b1486c101b1406, 0xb0d0ac102b1c06c5, 0x50e43439040e4702, 0xec123b148e8103a1, 0x700b140ec303b050, 0x390c0ac501b15064, 0x103b048e814]), 63)
def b18Tags := dagTraceTags b18Mask 63 (dagTagBases b18Stock (certificateNat [0xdff3ffff1ffff1ff, 0x36fe3f9ff1f87f39, 0x1dbfe3f3ff1fc3e7, 0xf1ffe01fff001fc]) (certificateNat [0x20180202049440a5, 0x911922290915329, 0x2505a0652128ac6, 0xf149d5d24199bc]) 63) 4 b18Data
def b18CutsFor (i : Nat) := b18Cuts
theorem b18CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b18CutsFor i) : x ∈ b18Cuts := by
  exact hx
def b18Check (i : Nat) := dagCheckNode b18Mask b18Goal b18Chart (dagKnownCloses b18Goal (b18CutsFor i)) 1 b18States noMoves b18Links b18Sample b18Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b18Autos : DagMovesOK b18Mask b18Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b18Roots : dagCheckRoots b18Mask b18Goal b18Chart (dagKnownCloses b18Goal b18Cuts) b18Witnesses (dagRef 1 b18States noMoves b18Links 0) b18Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b18Block0 : treeBlock 0 1 b18Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b18Blocks : treeBlock 0 1 b18Check = true := b18Block0
def b18Known : Known b18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b18Bound : Lower b18Mask b18Stock b18Goal 5 := by
  apply lowerDag _ _ _ _ b18Autos _ _ _ b18Known _ b18Roots b18Blocks b18CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b18Stock; decide +kernel
  · decide +kernel
  · simp only [b18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b19Mask : Nat := 0xff00ff0000000000
def b19Goal : Nat := 0xee00e80000000000
def b19Stock : List Nat := [0xaa00aa0000000000, 0xcc00cc0000000000, 0xf000f00000000000, 0xff00000000000000]
def b19Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa0000000000, 43, 42), (0xcc00cc0000000000, 58, 56), (0xf000f00000000000, 45, 41), (0xff00000000000000, 58, 42)]
def b19Fact : (Nat × List Nat × Nat × Nat) := (b19Mask, b19Stock, 5, b19Goal)
def b19Cuts : List (Nat × List Nat × Nat × Nat) := []
def b19Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[58, 43, 45, 46, 47, 57, 59, 61, 62, 63, 58, 58, 41, 42, 60, 40, 44, 56, 41, 41, 41, 41, 41, 41], rfl⟩
def b19Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0x32008f01) 15) (packedAt (.leaf 0x0) 1) 2 0 1
def b19States := dagTrace b19Mask b19Stock 4 b19Data
def b19HasEdges : Nat → Nat := (packedAt (.leaf 0x3) 1)
def b19HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b19HashSlots : Nat → Nat := (packedAt (.leaf 0x1fd002fe) 10)
def b19Links := stateLookup b19HasEdges b19HashSeeds b19HashSlots 1 3 2
def b19Sample : Nat × Nat := ((certificateNat [0xb4522d150ac522b, 0x45239160b8542e16, 0x83d1c0e8543a1c0e, 0xd140b4502b1e0f87, 0x48bc782e140b8782, 0xe45039160bc542f1, 0x523b1e0e8503a1e0, 0x3d148f4703b150ec, 0x160f8543e1c0f458, 0xac582b1e0fc703e, 0x8522e1c0b4542d1c, 0x4391e0bc502f1c0b, 0xb160e8523a160e45, 0x40f8503d1e0ec503, 0xfc583f150fc523f1, 0x583b1c0bc782b1c0, 0x140fc523e150f4]), 60)
def b19Tags := dagTraceTags b19Mask 60 (dagTagBases b19Stock (certificateNat [0x3bfdcf3e3f3e74cf, 0x3cdfef3cfc7cf9b3, 0xfc0ebf03f3f80fec, 0xf3ffc03fff00]) (certificateNat [0x2404104009020045, 0x2820804104204011, 0xe80150aa0690a94c, 0xe082ab24a14]) 60) 4 b19Data
def b19CutsFor (i : Nat) := b19Cuts
theorem b19CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b19CutsFor i) : x ∈ b19Cuts := by
  exact hx
def b19Check (i : Nat) := dagCheckNode b19Mask b19Goal b19Chart (dagKnownCloses b19Goal (b19CutsFor i)) 2 b19States noMoves b19Links b19Sample b19Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b19Autos : DagMovesOK b19Mask b19Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b19Roots : dagCheckRoots b19Mask b19Goal b19Chart (dagKnownCloses b19Goal b19Cuts) b19Witnesses (dagRef 2 b19States noMoves b19Links 0) b19Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b19Block0 : treeBlock 0 2 b19Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b19Blocks : treeBlock 0 2 b19Check = true := b19Block0
def b19Known : Known b19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b19Bound : Lower b19Mask b19Stock b19Goal 5 := by
  apply lowerDag _ _ _ _ b19Autos _ _ _ b19Known _ b19Roots b19Blocks b19CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b19Stock; decide +kernel
  · decide +kernel
  · simp only [b19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b20Mask : Nat := 0xaaaa0000aaaa
def b20Goal : Nat := 0xa8a80000a880
def b20Stock : List Nat := [0x888800008888, 0xa0a00000a0a0, 0xaa000000aa00, 0xaaaa00000000]
def b20Witnesses : List (Nat × Nat × Nat) := [(0x888800008888, 7, 5), (0xa0a00000a0a0, 7, 3), (0xaa000000aa00, 11, 3), (0xaaaa00000000, 35, 3)]
def b20Fact : (Nat × List Nat × Nat × Nat) := (b20Mask, b20Stock, 5, b20Goal)
def b20Cuts : List (Nat × List Nat × Nat × Nat) := []
def b20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 35, 37, 15, 39, 43, 45, 47, 7, 7, 5, 41, 1, 3, 9, 33, 5, 5, 5, 5, 5, 5], rfl⟩
def b20Data : Nat → Nat × Nat := compactNode (packedAt (.leaf 0x32008f01) 15) (packedAt (.leaf 0x0) 1) 2 0 1
def b20States := dagTrace b20Mask b20Stock 4 b20Data
def b20HasEdges : Nat → Nat := (packedAt (.leaf 0x3) 1)
def b20HashSeeds : Nat → Nat := (packedAt (.leaf 0x0) 1)
def b20HashSlots : Nat → Nat := (packedAt (.leaf 0xbbb09) 10)
def b20Links := stateLookup b20HasEdges b20HashSeeds b20HashSlots 1 4 2
def b20Sample : Nat × Nat := ((certificateNat [0x82c060b0281c0607, 0xc0623048340a0d04, 0x22b108940a251088, 0xb0082c0207148b45, 0x183c520d00834520, 0x8c02230483c0a0f0, 0x627148940225148, 0x2b018ac42270289c, 0x48b40a2d108ac12, 0x81c1207148bc422d, 0x4060d1082c0a0b10, 0xa231483c020f1083, 0x70489406250488c0, 0x8b4022b1489c022, 0xbc122f028bc062f0, 0x12271083c5207108, 0x8bc062d028ac]), 60)
def b20Tags := dagTraceTags b20Mask 60 (dagTagBases b20Stock (certificateNat [0x3bfdcf3e3f3e74cf, 0x3cdfef3cfc7cf9b3, 0xfc0ebf03f3f80fec, 0xf3ffc03fff00]) (certificateNat [0x2404104009020045, 0x2820804104204011, 0xe80150aa0690a94c, 0xe082ab24a14]) 60) 4 b20Data
def b20CutsFor (i : Nat) := b20Cuts
theorem b20CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b20CutsFor i) : x ∈ b20Cuts := by
  exact hx
def b20Check (i : Nat) := dagCheckNode b20Mask b20Goal b20Chart (dagKnownCloses b20Goal (b20CutsFor i)) 2 b20States noMoves b20Links b20Sample b20Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b20Autos : DagMovesOK b20Mask b20Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b20Roots : dagCheckRoots b20Mask b20Goal b20Chart (dagKnownCloses b20Goal b20Cuts) b20Witnesses (dagRef 2 b20States noMoves b20Links 0) b20Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b20Block0 : treeBlock 0 2 b20Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b20Blocks : treeBlock 0 2 b20Check = true := b20Block0
def b20Known : Known b20Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b20Bound : Lower b20Mask b20Stock b20Goal 5 := by
  apply lowerDag _ _ _ _ b20Autos _ _ _ b20Known _ b20Roots b20Blocks b20CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b20Stock; decide +kernel
  · decide +kernel
  · simp only [b20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b21Mask : Nat := 0xffaaffaaffaaffaa
def b21Goal : Nat := 0xeea8e8a8eaa0e880
def b21Stock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcc88cc88cc88cc88, 0xf0a0f0a0f0a0f0a0, 0xff00ff00ff00ff00, 0xffaa0000ffaa0000, 0xffaaffaa00000000]
def b21Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 11, 10), (0xcc88cc88cc88cc88, 7, 5), (0xf0a0f0a0f0a0f0a0, 7, 3), (0xff00ff00ff00ff00, 11, 3), (0xffaa0000ffaa0000, 21, 5), (0xffaaffaa00000000, 35, 3)]
def b21Fact : (Nat × List Nat × Nat × Nat) := (b21Mask, b21Stock, 10, b21Goal)
def b21Cuts : List (Nat × List Nat × Nat × Nat) := [b3Fact, b16Fact, b4Fact, b17Fact, b10Fact, b18Fact, b19Fact, b20Fact]
def b21Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 14, 21, 25, 35, 37, 58, 15, 23, 27, 5, 19, 26, 41, 42, 49, 60, 1, 3, 8, 9, 10], rfl⟩
def b21Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x200880041002b701, 0x830dc15f006b0022, 0x12c0048810c70745, 0x34004c618450b7c0, 0x8c01])) (.leaf (certificateNat [0x7809120960064402, 0x9d010f60627020, 0xac0213e0ef80258, 0xbe031d616b10a7c0, 0x22c7]))) (.branch (.leaf (certificateNat [0x8009d049a6229710, 0xac0593e2af8025, 0x5be069d632b1187c, 0x3480ccc047a0110a, 0x8d02])) (.leaf (certificateNat [0xc61bf405d7834c03, 0x7])))) (.branch (.branch (.leaf (certificateNat [0x50089c8a9816f80a, 0x2be0108806ba021, 0x19380854027b28a6, 0xac019ba0a7404220, 0xa603])) (.leaf (certificateNat [0xbd1d300e30043501, 0x23640ce804b5014, 0x5d301df00d320558, 0x9d2b96004fd0169d, 0x5800]))) (.leaf (certificateNat [0xa00b78153c087403, 0x52c0264210d8025, 0x116804aed34c0b7c, 0xd3015f0087403630, 0x43b7])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc00ac045a620970f, 0x83c59f028eb137, 0x19d0088802b80227, 0x9d021740ef804580, 0x5804])) (.leaf (certificateNat [0xc024980dbc040e01, 0x10d404c72b4c057, 0x334815f004b00168, 0xd3025f010b0018c0, 0x49cf]))) (.leaf (certificateNat [0x6043e01d600c7405, 0x12c00588023354a, 0x3ac006180ac6047c, 0x124046ebb4c087c0, 0x2201]))) (.branch (.branch (.leaf (certificateNat [0x92c084e022030, 0x9101a00027b048, 0x591429f006b0023a, 0xa4c3a3004d001318, 0x8c00])) (.leaf (certificateNat [0xfd9be0116206f801, 0x5bd300cca0459014, 0x9ec0c9604270158, 0x1e805637af805800, 0x9f01]))) (.leaf (certificateNat [0x6022c00ce8045a01, 0x81910096a028b74a, 0x3b64193a0a74044a, 0xb1dfa9812f808580, 0x7e80]))))) 17) (packedAt (.leaf 0x0) 1) 8 0 1
def b21States := dagTrace b21Mask b21Stock 9 b21Data
def b21HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf 0x440f) (.leaf 0x8888)) (.branch (.leaf 0x1888) (.leaf 0x14))) (.branch (.branch (.leaf 0x20d) (.leaf 0x9015)) (.leaf 0x408))) (.branch (.branch (.branch (.leaf 0x82c8) (.leaf 0xd141)) (.leaf 0x7460)) (.branch (.branch (.leaf 0x90aa) (.leaf 0x6919)) (.leaf 0x8021)))) 1)
def b21HashSeeds : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0x509091100020201, 0x2390800000c0103])) (.leaf (certificateNat [0x7408383606010528, 0x2065024000604]))) (.branch (.leaf (certificateNat [0x43012d300a1c1c, 0x13e302f8209070f])) (.leaf 0x84))) 8)
def b21HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3c9fd13900006a28, 0x3a235e305e42c2a2, 0xce1da9ad3d0f9d3c, 0x685937805220397e])) (.leaf (certificateNat [0xb3852cbba42d0a12, 0xed5c931bc0847d07, 0xfd19c16663118e21, 0xe4220000906ab164]))) (.branch (.leaf (certificateNat [0xaf95dd350000368e, 0x6c35cbcf6be0000, 0x773dcfb000009d92, 0x63b2a6a600000bb9])) (.leaf (certificateNat [0x6d5f4e4700008214, 0x96f694c50692072, 0x41751d5e15900643, 0xc3068b7a4310d326])))) (.branch (.branch (.leaf (certificateNat [0x704ab0506016f329, 0x349697b7deb40487, 0xf456285784aeb57d, 0xd491fe9407603b97])) (.leaf (certificateNat [0xc752340cdd9af3a4, 0xbb0bf13ae3a15498, 0xac8d515b0000f0c0, 0x513fa5b52b41d4a8]))) (.leaf (certificateNat [0x5cc2c94d, 0x67361abf609e84a7, 0xf8830000f30e071c, 0x472e000000002502])))) (.branch (.branch (.branch (.leaf (certificateNat [0x594b65aceb389b74, 0x5167c063d3a5d965, 0x731ea824277f219c, 0x854ec2aa56d23ba])) (.leaf (certificateNat [0x4c932d4ed4b8b473, 0x2c31a5b6e76bcc0a, 0x1b2cb982f83b9b33, 0xa56e989dca99418b]))) (.branch (.leaf (certificateNat [0x801f4e321f15c558, 0xa22574882170aa13, 0xcc761361c968615a, 0x1d81af8a00000000])) (.leaf (certificateNat [0x51abbd713789636c, 0xaa624cb18127f651, 0x5cc1397801bdfb53, 0x2134])))) (.branch (.branch (.leaf (certificateNat [0x41040000000074c4, 0x6f2b0000d77b, 0x792f67775e40830d, 0x53af3e8caa8f1655])) (.leaf (certificateNat [0x93aadc5d00004479, 0x7686461adf18e8a3, 0x6b496f48b145d0b3, 0xcda0770842030000]))) (.leaf (certificateNat [0x8a01000000005817, 0x1e4f000085a90000, 0x11051846db3ea609, 0x847c589b8d371344]))))) 16)
def b21Links := stateLookup b21HasEdges b21HashSeeds b21HashSlots 49 221 8
def b21Sample : Nat × Nat := ((certificateNat [0x2c100d0e0340219, 0xc26230e078020b15, 0x2070e03802150285, 0x918894783a1e0340, 0x4894520d0e054703, 0x6438190181c341b1, 0x52191e078703a098, 0x1904834260b0d064, 0x482c341e150b812, 0x382633188cc340b, 0x426171508c261506, 0x60b0188c522d0603, 0xe0c06452391888c0, 0x609462390281c340, 0x38381d0986c42231, 0x542b028940a15050, 0x3e150e8623502834, 0xd0e878]), 62)
def b21Tags := dagTraceTags b21Mask 62 (dagTagBases b21Stock (certificateNat [0x7dfbff79f3feddf, 0x6e4b339bf93305be, 0xfd6f2c1d8688bafa, 0xa1ece5d627ffd568, 0x103c59305653f4d1, 0xf61c6c988109c]) (certificateNat [0x6cd9f569d2b25d1, 0x2a4a119d598b0012, 0xb92d2808800909aa, 0x62e4c9c6a7ef5f68, 0x23419685746f4fa, 0x741c6488870de]) 62) 9 b21Data
def b21CutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2000000099f0f, 0x900])) (.leaf (certificateNat [0x90000002b0000, 0xbb09000000090000]))) (.branch (.leaf (certificateNat [0x9000000090000, 0x240be090000])) (.leaf 0xf087b00))) (.branch (.branch (.leaf (certificateNat [0x3610080, 0x1cc])) (.leaf (certificateNat [0x40000fb06e800, 0x96f0008db000002]))) (.leaf (certificateNat [0x202000000020840, 0xdc00000000005440])))) (.branch (.branch (.branch (.leaf (certificateNat [0x5c090000090000, 0x19])) (.leaf (certificateNat [0x2800690000000000, 0xec02800068000000]))) (.leaf (certificateNat [0x387d00000000, 0x208fb0784007800]))) (.branch (.branch (.leaf (certificateNat [0x900000000001f, 0x4000000000000])) (.leaf (certificateNat [0x8f000400c4090000, 0x40be0900000000]))) (.leaf (certificateNat [0x100001fb00000000, 0xeb000000000000]))))) 8) i) b21Cuts
theorem b21CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b21CutsFor i) : x ∈ b21Cuts := by
  exact selectCuts_subset b21Cuts _ x hx
def b21Check (i : Nat) := dagCheckNode b21Mask b21Goal b21Chart (dagKnownCloses b21Goal (b21CutsFor i)) 196 b21States noMoves b21Links b21Sample b21Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b21Autos : DagMovesOK b21Mask b21Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b21Roots : dagCheckRoots b21Mask b21Goal b21Chart (dagKnownCloses b21Goal b21Cuts) b21Witnesses (dagRef 196 b21States noMoves b21Links 0) b21Stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b21Block0 : treeBlock 0 76 b21Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b21Block76 : treeBlock 76 76 b21Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b21Block152 : treeBlock 152 44 b21Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b21Blocks : treeBlock 0 196 b21Check = true := (@treeBlock_merge 0 76 120 b21Check b21Block0 (@treeBlock_merge 76 76 44 b21Check b21Block76 b21Block152))
def b21Known : Known b21Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b20Bound) b19Bound) b18Bound) b10Bound) b17Bound) b4Bound) b16Bound) b3Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b21Bound : Lower b21Mask b21Stock b21Goal 10 := by
  apply lowerDag _ _ _ _ b21Autos _ _ _ b21Known _ b21Roots b21Blocks b21CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b21Stock; decide +kernel
  · decide +kernel
  · simp only [b21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def b22Mask : Nat := 0xa5a5a5a5a0a0a0a0
def b22Goal : Nat := 0xa4a0a0a0a0a0a080
def b22Stock : List Nat := [0x8484848480808080, 0xa0a0a0a0a0a0a0a0, 0xa500a500a000a000, 0xa5a50000a0a00000, 0xa5a5a5a500000000]
def b22Witnesses : List (Nat × Nat × Nat) := [(0x8484848480808080, 7, 5), (0xa0a0a0a0a0a0a0a0, 37, 32), (0xa500a500a000a000, 13, 5), (0xa5a50000a0a00000, 21, 5), (0xa5a5a5a500000000, 37, 5)]
def b22Fact : (Nat × List Nat × Nat × Nat) := (b22Mask, b22Stock, 7, b22Goal)
def b22Cuts : List (Nat × List Nat × Nat × Nat) := []
def b22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 21, 37, 58, 15, 23, 29, 31, 39, 45, 47, 5, 42, 50, 32, 34, 40, 48, 56, 5, 5, 5, 5], rfl⟩
def b22Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x20037d0208012b01, 0x8803580210018504, 0x740b950a44098608, 0xb00da10c])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b22States := dagTrace b22Mask b22Stock 6 b22Data
def b22HasEdges : Nat → Nat := (packedAt (.leaf 0x23) 1)
def b22HashSeeds : Nat → Nat := (packedAt (.leaf 0x22) 2)
def b22HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x63be52b000217000, 0x609cb3ba5f3114, 0xdf499cde2cfd0])) (.leaf 0xe08000afa000)) 12)
def b22Links := stateLookup b22HasEdges b22HashSeeds b22HashSlots 4 20 4
def b22Sample : Nat × Nat := ((certificateNat [0x8940a15028340a07, 0xc703a190e8543a02, 0x25028740a170283, 0xd028b444270289c4, 0x80d40a35150bc502, 0xe8503a110e864371, 0x500d1101c703d180, 0x1d1905c60151503c, 0x1409444250287c70, 0x9c54271009c6025, 0xc702d150b4402d19, 0x35140bc442f028b, 0x7028dc7035190d44, 0x28f4403a180dc443, 0xfc543f180f4503d0, 0x54071001c703f190, 0xd15034400d1901c, 0x10054500f1103c70, 0x5c44171c0546415, 0xc541f18074501d18, 0x42515094701f1907, 0xd1809c50271c0946, 0x90bc402f180b4442, 0xdc5035110d4702f1, 0x403d1c0dc5437100, 0x3f028fc643d150f4, 0x1401c603f140fc44]), 96)
def b22Tags := dagTraceTags b22Mask 96 (dagTagBases b22Stock (certificateNat [0x63f1e38e2abc99f1, 0xffc7ff8ff8e731cc, 0xfffffffffffeffff, 0x7c7f03f03378e2f2, 0x3c7f03747f07c1f0, 0x7ff801ff807ffc00, 0x7fffffc07ffc78, 0x7ffffe00]) (certificateNat [0x2b30492c4a8c9030, 0x20012b8f164a46c5, 0x800000000022080, 0x595412649350c050, 0x1c660060a2d41b52, 0x4486adab12689849, 0xfffddf7fdffed470, 0xf7ffffff]) 96) 6 b22Data
def b22CutsFor (i : Nat) := b22Cuts
theorem b22CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b22CutsFor i) : x ∈ b22Cuts := by
  exact hx
def b22Check (i : Nat) := dagCheckNode b22Mask b22Goal b22Chart (dagKnownCloses b22Goal (b22CutsFor i)) 14 b22States noMoves b22Links b22Sample b22Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b22Autos : DagMovesOK b22Mask b22Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b22Roots : dagCheckRoots b22Mask b22Goal b22Chart (dagKnownCloses b22Goal b22Cuts) b22Witnesses (dagRef 14 b22States noMoves b22Links 0) b22Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b22Block0 : treeBlock 0 14 b22Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b22Blocks : treeBlock 0 14 b22Check = true := b22Block0
def b22Known : Known b22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b22Bound : Lower b22Mask b22Stock b22Goal 7 := by
  apply lowerDag _ _ _ _ b22Autos _ _ _ b22Known _ b22Roots b22Blocks b22CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b22Stock; decide +kernel
  · decide +kernel
  · simp only [b22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b23Mask : Nat := 0xafafafafafafafaf
def b23Goal : Nat := 0xaea8a8a8aaa0a880
def b23Stock : List Nat := [0x8c8c8c8c8c8c8c8c, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xaf00af00af00af00, 0xafaf0000afaf0000, 0xafafafaf00000000]
def b23Witnesses : List (Nat × Nat × Nat) := [(0x8c8c8c8c8c8c8c8c, 7, 5), (0xa0a0a0a0a0a0a0a0, 7, 3), (0xaaaaaaaaaaaaaaaa, 11, 10), (0xaf00af00af00af00, 11, 3), (0xafaf0000afaf0000, 21, 5), (0xafafafaf00000000, 35, 3)]
def b23Fact : (Nat × List Nat × Nat × Nat) := (b23Mask, b23Stock, 10, b23Goal)
def b23Cuts : List (Nat × List Nat × Nat × Nat) := [b5Fact, b3Fact, b14Fact, b10Fact, b18Fact, b22Fact, b12Fact, b8Fact]
def b23Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 21, 25, 35, 37, 58, 15, 23, 27, 29, 5, 19, 26, 41, 42, 49, 50, 0, 1, 2, 3, 8], rfl⟩
def b23Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x200880041002b701, 0x833e011600674022, 0x531c251610e4012d, 0x3e00d60047401220, 0x3187])) (.leaf (certificateNat [0xa01b48092c025801, 0x843e019d40ab0043, 0x63a82ce8145a092c, 0x4f83df01d1401990, 0xa608]))) (.leaf (certificateNat [0x8051102574102a07, 0x873e0364003310b5, 0x1c54088802bb889e, 0xcb419600b21043a0, 0x1047]))) (.branch (.leaf (certificateNat [0xc062c02db4149e09, 0x92d1a981c10017, 0x22c00ce804440114, 0x91021740e2a067c0, 0x5804])) (.leaf (certificateNat [0xa009130a5a0eb006, 0x829d411f004b0013, 0x4b7c21460e64014f, 0xbac316216f801580, 0x7c06])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc913e085d640e71f, 0x1be009600209247, 0x1ae0044c021328a6, 0x98418880b0e04450, 0x4f03])) (.leaf (certificateNat [0x7810240561ff2d08, 0x830ac16280213030, 0x51fc2600027b0725, 0x420057618b8015b8, 0x7c07]))) (.leaf (certificateNat [0xc00b1804b742f811, 0x98415c80244036, 0x122805c810910772, 0xbe035cc18f803580, 0x5a00]))) (.branch (.leaf (certificateNat [0x603be019600a4404, 0x104005fc027f64a, 0x111005980a440466, 0x3981560089d033a0, 0x7c03])) (.leaf (certificateNat [0x281ac008880293e0, 0xf3d3019f00a88017, 0x5be00d6004d20167, 0x9fc0e280213013a7, 0x9c00]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa0933c4526211801, 0x8b1d455f004b0013, 0xd36c65463058014f, 0x3e005603914016f8, 0x588f])) (.leaf (certificateNat [0x601ac0099a02a3ff, 0x1b7808b202dbffa, 0x1110062802dfff7c, 0xac01a2a0ae503580, 0x7283]))) (.leaf (certificateNat [0xc01ac008e8024401, 0x433c1d260c63057, 0x627c2df004b0013a, 0x2c43df002b00d6d8, 0x7388]))) (.branch (.leaf (certificateNat [0x20093d4a9816f80a, 0x1ac008880290022, 0x4be021cc0e91067c, 0xb180854027b5ca60, 0x6600])) (.leaf (certificateNat [0x901b3808880263d0, 0xa7808e80318046, 0x5c882a3212b0042c, 0xbe0391002e60c580, 0xa607])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc012c0064012da08, 0x9bd3039f01ab00c7, 0x1a48084002b80113, 0x2e81df00ab0043a0, 0x2204])) (.leaf (certificateNat [0x5010a80563fef90f, 0x34f81674087a032, 0xfcf4091202e7ffa6, 0xbe3fe4205150175f, 0x7cff]))) (.leaf (certificateNat [0x8811100517634c0f, 0x336414e808cd034, 0xb1eea9810f80758, 0x9d0122a06cd02220, 0x9082]))) (.branch (.leaf (certificateNat [0xc00a7438e81acd0c, 0x9ac048b002d9102, 0x8a0056ef34c1497, 0xac011ba067402220, 0x7482])) (.leaf (certificateNat [0x8843e005600cbb05, 0x863e02dd614e7095, 0xb9809740275f87c, 0xd3019f00b2e044a0, 0x4fff])))))) 17) (packedAt (.leaf (certificateNat [0x462291488441feff, 0xe713898cc643218c, 0x9fcfe7d3e9dce])) 18) 9 10 4
def b23States := dagTrace b23Mask b23Stock 9 b23Data
def b23HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf 0x110f) (.leaf 0xd803)) (.leaf 0x3b0)) (.branch (.branch (.leaf 0x1d9) (.leaf 0x1)) (.leaf 0x1118))) (.branch (.branch (.branch (.leaf 0x628) (.leaf 0x5225)) (.leaf 0xc4ae)) (.branch (.leaf 0x460) (.leaf 0xb112)))) (.branch (.branch (.branch (.branch (.leaf 0x5111) (.leaf 0x8623)) (.leaf 0x2103)) (.branch (.leaf 0xb82f) (.leaf 0xf0a3))) (.branch (.branch (.branch (.leaf 0x364) (.leaf 0x9205)) (.leaf 0x886)) (.branch (.leaf 0xfac) (.leaf 0xa84))))) 1)
def b23HashSeeds : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x18c0a2503000500, 0x90b1f0c0d000021])) (.leaf (certificateNat [0x9d4012c00f07da46, 0xb33c20c966db318]))) (.leaf (certificateNat [0xb4013e02293302, 0x8a40041a00150b]))) (.branch (.leaf (certificateNat [0x2006d480412001d, 0x801040503071802])) (.leaf (certificateNat [0x444d5c000210a20e, 0x2664010406e01b])))) 8)
def b23HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x77956c40342554e8, 0x6580001aa50f03af, 0x6db582e4c00005c, 0x4f4e5d60380f5000, 0x4603])) (.leaf (certificateNat [0x1917dc94cce7a698, 0x6a2cc00014e37a, 0xa7e391dcf1661b00, 0x9b4b64466f68d718, 0x5f73]))) (.leaf (certificateNat [0xd88b8948000074b4, 0x31b2a5fb5738a18b, 0x6f3b483a6b0870fa, 0xe3ab7ec9c00005e7, 0x158a]))) (.branch (.branch (.leaf (certificateNat [0xe84cbb3f144f4b31, 0x17a79962522d6287, 0x3ec02ab423de5d1f, 0x4015252819084a99, 0x4112])) (.leaf (certificateNat [0x23e77266ae399e7f, 0x2bc484962670d4d, 0x57814cc0db773089, 0x92c1f2a641201a94, 0x7e44]))) (.leaf (certificateNat [0xf4729c31383ad6c1, 0x1680002ec53e0267, 0x5fbcd9a2d91044b, 0x5a0d000008604000, 0x189])))) (.branch (.branch (.branch (.leaf (certificateNat [0x80d7289491032af9, 0x33919c741e01441c, 0xf564daed4d6a646d, 0xe211a6886a879c93, 0x1425])) (.leaf (certificateNat [0x46d179a64e566248, 0x5c408700dc6c69c0, 0x832bfc000112b210, 0xac9ee0060b91b724, 0xa45]))) (.leaf (certificateNat [0xa3e8000260dec0cc, 0xaa90e2dc567e19c, 0x1eb4e24c2000001, 0x1a145054282db000]))) (.branch (.branch (.leaf (certificateNat [0xa2af626d3ccc0000, 0x780003b85d5aec4, 0xb8438bf01c611709, 0x420c71593625ad62, 0x5b63])) (.leaf (certificateNat [0x7566846800010705, 0x5800002f100b47a9, 0x16e6c19]))) (.leaf (certificateNat [0xd6f20bb99a1bce6a, 0x4ae782c00000000e, 0x79d33a665400005a, 0x4c9, 0x490b]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x394c4ccf71ba0000, 0x2f512b8000146bfc, 0x95a3ee8a40c209a9, 0x57ac45d8a14bd3b1, 0x4821])) (.leaf (certificateNat [0x26ac021800008cef, 0x7c00002596e04749, 0xd0838539a10e08f3, 0x4e1c80da28c0c385]))) (.leaf (certificateNat [0x265372d92e32190f, 0x10000033e5d7c568, 0xf65cefc4c53ac317, 0xb12871fd14c7591]))) (.branch (.branch (.leaf (certificateNat [0x82ce5ba9b8be7cfd, 0x9a0a20fb5191460c, 0x1a72d5d184e4683d, 0x50b96754e9c44541])) (.leaf (certificateNat [0x755390500455dc39, 0x9f6ba22b150ae50f, 0x68a1333d566e7534, 0x69bacad9aa01e002, 0xf137]))) (.leaf (certificateNat [0x8817b39834ef713d, 0x279a47e461d18a43, 0xfaf8f5bd4a653c3e, 0xa40360876ec408d1, 0x809f])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc8f2a85ca1764e45, 0x6cff3da706c30a9a, 0x492881d5e749f8a, 0x409262827de2cf66, 0xac5f])) (.leaf (certificateNat [0x911628d6a9e24e07, 0x7e478085e00e538a, 0xc6141b4d0e4cd866, 0xb8ceb593bf0940e2, 0xf10]))) (.leaf (certificateNat [0xd7bf5a4ee214fe85, 0x9671ba4c52d009a6, 0x185919ce09d, 0xb81d9b524de5c000, 0xda01]))) (.branch (.leaf (certificateNat [0x27a33cdc0001ec82, 0xfe928dc91f645b7, 0x5cf8f19648000036, 0xee27826307d03123, 0xf76b])) (.leaf (certificateNat [0x7e11ce021cf1d, 0x7d49c232d418d230, 0x7188cf0be1, 0x7737fc5b80000000, 0x665e])))))) 17)
def b23Links := stateLookup b23HasEdges b23HashSeeds b23HashSlots 80 361 9
def b23Sample : Nat × Nat := ((certificateNat [0x64642318894062b, 0xc540b00854621504, 0x2230285c06330082, 0x5088644223008645, 0xc03404071101c442, 0xe470390483430150, 0x2623098543419148, 0xb1489454230981c, 0x986470191483434, 0x88c261718864520b, 0x4703d0182c623301, 0x2390502c64330486, 0x314864120b098cc6, 0x48b462350982c622, 0xe80a07190e830191, 0x44230181c0a25150, 0x1502834343a1c0e8, 0xa]), 61)
def b23Tags := dagTraceTags b23Mask 61 (dagTagBases b23Stock (certificateNat [0x47b8db3d170197c5, 0xff1a60088551f846, 0x64e75fffffffffff, 0xb387175b71f83d14, 0xaa0f62d2dd6c0f42, 0xed69ab01a60]) (certificateNat [0x5a88b2c97c1c145, 0xcf0a000000000040, 0x24634ff2feaea0fe, 0x163131960be3f02, 0xa8ac60dcd56d3d62, 0x656caa6d861]) 61) 9 b23Data
def b23CutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x210f03, 0x23000000])) (.leaf (certificateNat [0x100000000000030, 0x100]))) (.leaf (certificateNat [0x10001, 0xb7000000000000c4]))) (.branch (.leaf (certificateNat [0x1898000000000c0c, 0x1000000000000])) (.leaf (certificateNat [0x236b0100, 0x2300000023020000])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf00010000, 0x900400c0c404044])) (.leaf (certificateNat [0x300, 0x100000000000000]))) (.leaf (certificateNat [0x8080000000105d21, 0x10000011100]))) (.branch (.leaf (certificateNat [0x4600000000, 0x402])) (.leaf (certificateNat [0x5c000000020000de, 0x13000002]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1000000, 0x10000000000])) (.leaf (certificateNat [0x5c0000005c, 0x1200000090de]))) (.leaf (certificateNat [0x2100008000000001, 0x2100010000]))) (.branch (.leaf (certificateNat [0x1402540000, 0x9800000000])) (.leaf (certificateNat [0x8202a440ce, 0x4000000200500000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x9880000000004401, 0x6000000020008])) (.leaf (certificateNat [0x800000df00, 0xccc100008c00005c]))) (.leaf (certificateNat [0x100000000dd00, 0x1000000009d0000]))) (.branch (.leaf (certificateNat [0x2, 0x485800])) (.leaf (certificateNat [0x1000000000100, 0xdd0000000000409c])))))) 8) i) b23Cuts
theorem b23CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b23CutsFor i) : x ∈ b23Cuts := by
  exact selectCuts_subset b23Cuts _ x hx
def b23Check (i : Nat) := dagCheckNode b23Mask b23Goal b23Chart (dagKnownCloses b23Goal (b23CutsFor i)) 320 b23States noMoves b23Links b23Sample b23Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b23Autos : DagMovesOK b23Mask b23Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b23Roots : dagCheckRoots b23Mask b23Goal b23Chart (dagKnownCloses b23Goal b23Cuts) b23Witnesses (dagRef 320 b23States noMoves b23Links 0) b23Stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b23Block0 : treeBlock 0 76 b23Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b23Block76 : treeBlock 76 76 b23Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b23Block152 : treeBlock 152 76 b23Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b23Block228 : treeBlock 228 76 b23Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b23Block304 : treeBlock 304 16 b23Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b23Blocks : treeBlock 0 320 b23Check = true := (@treeBlock_merge 0 152 168 b23Check (@treeBlock_merge 0 76 76 b23Check b23Block0 b23Block76) (@treeBlock_merge 152 76 92 b23Check b23Block152 (@treeBlock_merge 228 76 16 b23Check b23Block228 b23Block304)))
def b23Known : Known b23Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b8Bound) b12Bound) b22Bound) b18Bound) b10Bound) b14Bound) b3Bound) b5Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b23Bound : Lower b23Mask b23Stock b23Goal 10 := by
  apply lowerDag _ _ _ _ b23Autos _ _ _ b23Known _ b23Roots b23Blocks b23CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b23Stock; decide +kernel
  · decide +kernel
  · simp only [b23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def b24Mask : Nat := 0xccc0ccc0ccc0ccc
def b24Goal : Nat := 0xcc808c808800880
def b24Stock : List Nat := [0xc000c000c000c0, 0x888088808880888, 0xc000c000c000c00, 0xccc00000ccc0000, 0xccc0ccc00000000]
def b24Witnesses : List (Nat × Nat × Nat) := [(0xc000c000c000c0, 7, 3), (0x888088808880888, 7, 6), (0xc000c000c000c00, 11, 3), (0xccc00000ccc0000, 58, 42), (0xccc0ccc00000000, 35, 3)]
def b24Fact : (Nat × List Nat × Nat × Nat) := (b24Mask, b24Stock, 7, b24Goal)
def b24Cuts : List (Nat × List Nat × Nat × Nat) := []
def b24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 35, 38, 58, 23, 27, 39, 43, 51, 54, 55, 19, 22, 26, 42, 50, 2, 3, 6, 10, 18, 34, 19], rfl⟩
def b24Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x4c01290208012b01, 0x590720064d052a04, 0x610b440a28016001, 0xb00f9e0e740d2801])) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b24States := dagTrace b24Mask b24Stock 6 b24Data
def b24HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0x134b) (.leaf 0x0)) 1)
def b24HashSeeds : Nat → Nat := (packedAt (.leaf 0xc220) 4)
def b24HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x3eeb078003302000, 0x38416d8, 0x82db53246ae20000, 0xf055])) (.leaf (certificateNat [0x1b0c000ccd, 0xb8e965f7156a0000]))) 13)
def b24Links := stateLookup b24HasEdges b24HashSeeds b24HashSlots 4 27 5
def b24Sample : Nat × Nat := ((certificateNat [0x2c060b0301c0607, 0xc261b0b05c261705, 0xc261108c06230d06, 0x3098cc542b110980, 0xd0e864360b0d8643, 0x1c0407190e8543a0, 0x260b0102c2c07098, 0x170185c540b0d02c, 0x506c061b0905c0c, 0x8c26230108c241b, 0x82c2601098642315, 0xc270189c64261509, 0xb050ac062b1109c0, 0x10cc2433018cc442, 0xdc4436090d80c361, 0x143a190dc2c37098, 0x3b098ec443a090e8, 0x501c643b150ec34, 0x2c0c0b1101c2407, 0xc34170105c440b09, 0x41b0b06c041b1905, 0x30508c0c231906c5, 0x9098142601898242, 0x9c2c270989c04270, 0x262b010ac6427150, 0x33010cc642b0d0ac, 0x10d854330d0cc2c]), 96)
def b24Tags := dagTraceTags b24Mask 96 (dagTagBases b24Stock (certificateNat [0x80fc0fe038718c33, 0xfff073ff807f80e3, 0x7ffc7ffff8e3fe1f, 0x7f007001c78e10cc, 0xf80fe0f007800f1c, 0xf8000fe07fff8001, 0x7ffffffe000fff00, 0xfffff000]) (certificateNat [0x44044010408422, 0x4920215510101204, 0x108800008209204, 0xb100208886061088, 0x236be0f062212440, 0x375a4ac95ae90155, 0x64924998040d5a00, 0x44600c92]) 96) 6 b24Data
def b24CutsFor (i : Nat) := b24Cuts
theorem b24CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b24CutsFor i) : x ∈ b24Cuts := by
  exact hx
def b24Check (i : Nat) := dagCheckNode b24Mask b24Goal b24Chart (dagKnownCloses b24Goal (b24CutsFor i)) 16 b24States noMoves b24Links b24Sample b24Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b24Autos : DagMovesOK b24Mask b24Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b24Roots : dagCheckRoots b24Mask b24Goal b24Chart (dagKnownCloses b24Goal b24Cuts) b24Witnesses (dagRef 16 b24States noMoves b24Links 0) b24Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b24Block0 : treeBlock 0 16 b24Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b24Blocks : treeBlock 0 16 b24Check = true := b24Block0
def b24Known : Known b24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b24Bound : Lower b24Mask b24Stock b24Goal 7 := by
  apply lowerDag _ _ _ _ b24Autos _ _ _ b24Known _ b24Roots b24Blocks b24CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b24Stock; decide +kernel
  · decide +kernel
  · simp only [b24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b25Mask : Nat := 0xff00ff00aa00aa
def b25Goal : Nat := 0xe800e800a00080
def b25Stock : List Nat := [0xaa00aa00aa00aa, 0xcc00cc00880088, 0xf000f000a000a0, 0xff000000aa0000, 0xff00ff00000000]
def b25Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00aa00aa, 35, 34), (0xcc00cc00880088, 7, 5), (0xf000f000a000a0, 7, 3), (0xff000000aa0000, 21, 5), (0xff00ff00000000, 35, 3)]
def b25Fact : (Nat × List Nat × Nat × Nat) := (b25Mask, b25Stock, 7, b25Goal)
def b25Cuts : List (Nat × List Nat × Nat × Nat) := []
def b25Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 21, 35, 37, 38, 23, 39, 51, 53, 54, 55, 7, 5, 19, 49, 50, 1, 3, 17, 32, 33, 34, 36, 48], rfl⟩
def b25Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.leaf (certificateNat [0x8401490208012b01, 0x370720067a057904, 0x6101590ad8024801, 0x48019401610d440c])) (.leaf 0xb0137801a2117410)) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b25States := dagTrace b25Mask b25Stock 6 b25Data
def b25HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0xc92b) (.leaf 0x4)) 1)
def b25HashSeeds : Nat → Nat := (packedAt (.leaf 0x5578) 3)
def b25HashSlots : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0xf8bab500025de590, 0xc077eea22bb20a48, 0x1080000000000003, 0x574f])) (.leaf 0x0)) (.leaf (certificateNat [0x2015f38000000214, 0x8d97d1cc6b6cc000, 0xa64000000211a]))) 13)
def b25Links := stateLookup b25HasEdges b25HashSeeds b25HashSlots 5 33 5
def b25Sample : Nat × Nat := ((certificateNat [0x8540a150281c0607, 0xc42230188c261708, 0x825108940a251108, 0x3098cc4826110984, 0xa0d46235190cc623, 0x1c02071a0d864361, 0x6215098540215098, 0x170285c06171a054, 0x1008c26230088c22, 0x9402251908c6223, 0x840261a094622510, 0xa270189c68261909, 0x31209c44271089c0, 0x10cc4233088cc063, 0xd42235028d460331, 0x4436180d44835108, 0x37098dc6036120d8, 0x881c6837190dc62, 0x85448071101c4207, 0xc601512054421501, 0x8171905c62170085, 0x31208c22230288c6, 0x1094222501894602, 0x980a260189860251, 0x26270089c6026108, 0x271909c62271009c, 0x1a0cc4033008cc68]), 96)
def b25Tags := dagTraceTags b25Mask 96 (dagTagBases b25Stock (certificateNat [0xf8fffe3ffff3e7ff, 0xfc3cf8f3ff87ffff, 0xfff87f87ff07ffc3, 0xfff83ffc1fff1f1f, 0x1fcfe01c1fff87ff, 0xe00007f87fffc000, 0x7fffffffe00fffe0, 0xfffff800]) (certificateNat [0x9839ce157df1637f, 0x44a4a8b125b99999, 0x90a820a29025282, 0x424825200a0a1506, 0x53afe01890102c24, 0x9d455740fc9481b3, 0x77e739fb830fdec0, 0xde666777]) 96) 6 b25Data
def b25CutsFor (i : Nat) := b25Cuts
theorem b25CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b25CutsFor i) : x ∈ b25Cuts := by
  exact hx
def b25Check (i : Nat) := dagCheckNode b25Mask b25Goal b25Chart (dagKnownCloses b25Goal (b25CutsFor i)) 20 b25States noMoves b25Links b25Sample b25Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b25Autos : DagMovesOK b25Mask b25Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b25Roots : dagCheckRoots b25Mask b25Goal b25Chart (dagKnownCloses b25Goal b25Cuts) b25Witnesses (dagRef 20 b25States noMoves b25Links 0) b25Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b25Block0 : treeBlock 0 20 b25Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b25Blocks : treeBlock 0 20 b25Check = true := b25Block0
def b25Known : Known b25Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b25Bound : Lower b25Mask b25Stock b25Goal 7 := by
  apply lowerDag _ _ _ _ b25Autos _ _ _ b25Known _ b25Roots b25Blocks b25CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b25Stock; decide +kernel
  · decide +kernel
  · simp only [b25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b26Mask : Nat := 0xff00ff00f000f0
def b26Goal : Nat := 0xe800e800a00080
def b26Stock : List Nat := [0xaa00aa00a000a0, 0xcc00cc00c000c0, 0xf000f000f000f0, 0xff000000f00000, 0xff00ff00000000]
def b26Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00a000a0, 7, 6), (0xcc00cc00c000c0, 7, 5), (0xf000f000f000f0, 37, 33), (0xff000000f00000, 21, 5), (0xff00ff00000000, 37, 5)]
def b26Fact : (Nat × List Nat × Nat × Nat) := (b26Mask, b26Stock, 7, b26Goal)
def b26Cuts : List (Nat × List Nat × Nat × Nat) := []
def b26Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 21, 35, 37, 38, 23, 39, 51, 53, 54, 55, 7, 5, 22, 49, 50, 4, 6, 20, 32, 33, 34, 36, 48], rfl⟩
def b26Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x7c01490208012b01, 0x4407590620056001, 0x920b910a9c016108, 0xb00f9001a20d740c])) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b26States := dagTrace b26Mask b26Stock 6 b26Data
def b26HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0x4a1b) (.leaf 0x0)) 1)
def b26HashSeeds : Nat → Nat := (packedAt (.leaf 0x5c006) 5)
def b26HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xed6931c001f90, 0x6975296170000000, 0xe930d9043ff0f214, 0x7331])) (.leaf 0x6f7f68a654ce8)) 13)
def b26Links := stateLookup b26HasEdges b26HashSeeds b26HashSlots 4 20 5
def b26Sample : Nat × Nat := ((certificateNat [0x540a150301c0a07, 0x444231088c2c170a, 0xc261209442250289, 0x3188cc4826110980, 0xb0d86835188d4643, 0x1c08071a0d864360, 0x62150b05408150b0, 0x170305c0a171a054, 0x1908c62231008c28, 0x946225100940825, 0x840260b09808261a, 0xc270289c68261909, 0x31209c44271089c0, 0x28d46033110cc423, 0xd44835108d428350, 0x44360a0d80c36180, 0x370b0dc6036120d8, 0xa01c6837190dc62, 0x5448071101c4207, 0xc601512054421503, 0x8171905c62170205, 0x31208c0c230288c6, 0x1094282503094602, 0x9828260289860251, 0x2c270209c6026108, 0x271909c62271009c, 0x1a0cc40330b0cc68]), 96)
def b26Tags := dagTraceTags b26Mask 96 (dagTagBases b26Stock (certificateNat [0xf83ffe0ffff1e3ff, 0xfc3e7c73ff87ffff, 0xfff87f87ffc1fff0, 0xfffe3fff1fff9f9f, 0x1fcfe01c1fff87ff, 0xe00007f87fffc000, 0x7fffffffe00fffe0, 0xfffff800]) (certificateNat [0x100a4a044500a1a5, 0x88a64c5204280911, 0x2902920a294094a0, 0xcad627391efb169f, 0xd3afe018b199bcac, 0xbd554740fca501ac, 0x7739f9cee30dfb60, 0xde666777]) 96) 6 b26Data
def b26CutsFor (i : Nat) := b26Cuts
theorem b26CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b26CutsFor i) : x ∈ b26Cuts := by
  exact hx
def b26Check (i : Nat) := dagCheckNode b26Mask b26Goal b26Chart (dagKnownCloses b26Goal (b26CutsFor i)) 16 b26States noMoves b26Links b26Sample b26Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b26Autos : DagMovesOK b26Mask b26Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b26Roots : dagCheckRoots b26Mask b26Goal b26Chart (dagKnownCloses b26Goal b26Cuts) b26Witnesses (dagRef 16 b26States noMoves b26Links 0) b26Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b26Block0 : treeBlock 0 16 b26Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b26Blocks : treeBlock 0 16 b26Check = true := b26Block0
def b26Known : Known b26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b26Bound : Lower b26Mask b26Stock b26Goal 7 := by
  apply lowerDag _ _ _ _ b26Autos _ _ _ b26Known _ b26Roots b26Blocks b26CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b26Stock; decide +kernel
  · decide +kernel
  · simp only [b26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b27Mask : Nat := 0xfff0fff0fff0fff
def b27Goal : Nat := 0xee808e80aa00880
def b27Stock : List Nat := [0xf000f000f000f0, 0xaaa0aaa0aaa0aaa, 0xccc0ccc0ccc0ccc, 0xf000f000f000f00, 0xfff00000fff0000, 0xfff0fff00000000]
def b27Witnesses : List (Nat × Nat × Nat) := [(0xf000f000f000f0, 7, 3), (0xaaa0aaa0aaa0aaa, 7, 6), (0xccc0ccc0ccc0ccc, 7, 5), (0xf000f000f000f00, 11, 3), (0xfff00000fff0000, 21, 5), (0xfff0fff00000000, 35, 3)]
def b27Fact : (Nat × List Nat × Nat × Nat) := (b27Mask, b27Stock, 10, b27Goal)
def b27Cuts : List (Nat × List Nat × Nat × Nat) := [b1Fact, b5Fact, b24Fact, b25Fact, b26Fact]
def b27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 21, 25, 35, 37, 38, 58, 23, 27, 39, 43, 5, 19, 22, 26, 41, 42, 49, 50, 0, 1, 2, 3], rfl⟩
def b27Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x820041002b701, 0x83c141208f8021, 0x53e0044010b7075c, 0x84c39f218f80b618, 0x1000])) (.leaf (certificateNat [0x1024280cac041101, 0x41d01e2c0cd0013, 0x18800822023348a6, 0xbe00d6004ce01620, 0x6283]))) (.branch (.leaf (certificateNat [0xd86c3804ae172204, 0x8b0c42580490012, 0xa98c51f004740122, 0xbe008fa027416678, 0x3a8c])) (.leaf (certificateNat [0xa810a4059ec2f902, 0x80be19a980844031, 0x92c105606270209, 0x928084c02f96c800, 0x5c00])))) (.branch (.branch (.leaf (certificateNat [0xb02b1004c4064402, 0x9345a980e74068, 0x2be00ce804440110, 0xb100820023306108, 0x4e00])) (.leaf (certificateNat [0x201a200820030a08, 0x799006441b0e0c6, 0x1880082202c358a6, 0x9117a980b21043a0, 0x7c00]))) (.leaf (certificateNat [0x880be071b636b801, 0x8104c04406af91e0, 0x910158e08c30319, 0xbe425f010cf077c0, 0x109f])))) 17) (packedAt (.leaf 0x0) 1) 7 0 1
def b27States := dagTrace b27Mask b27Stock 9 b27Data
def b27HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf 0xa48f) (.leaf 0x1611)) (.branch (.leaf 0x3114) (.leaf 0xa995))) (.branch (.branch (.leaf 0xa184) (.leaf 0x8342)) (.branch (.leaf 0x4849) (.leaf 0x0)))) 1)
def b27HashSeeds : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0x6062c01c0800018, 0x4c008160c0c3])) (.leaf (certificateNat [0x1d2a783083058408, 0xe60]))) 7)
def b27HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x53a16b56e7c191, 0x2a10e1c15a361000, 0xb2f0000cf230466d, 0xab8630f5b730])) (.leaf (certificateNat [0x30001314add9dd1f, 0x593791]))) (.leaf (certificateNat [0x171a97ec70a61ecb, 0x9811c7ef94000660, 0x64961bdf2b335161, 0x1ace48d40001]))) (.branch (.leaf (certificateNat [0xf8f2a00f948d1c92, 0xc7778c523e636516, 0x17733743880004e, 0x1d69d5368])) (.leaf (certificateNat [0x1085252ffa03eb5b, 0xe9c0762f429ccde5, 0x6e8353c0002586d9, 0x29d701643cb1])))) (.branch (.branch (.leaf (certificateNat [0x1540f2540f41, 0x8699dc33280006d9, 0xd38179d96238a6e2, 0x14070eda1])) (.leaf (certificateNat [0x6b28eacb29027d7, 0xe809623a59c800, 0x9b0d2147580eae80, 0x3a5c0000ff0b]))) (.branch (.leaf (certificateNat [0x5246c04afca98e0b, 0x3c00000000f5befd, 0xd45c1b5ef01d91fd, 0xa5b98a080000])) (.leaf (certificateNat [0x4f94b09924520000, 0x85ca1384e8d90f84, 0xe3b0000000037, 0xd4be00022750]))))) 15)
def b27Links := stateLookup b27HasEdges b27HashSeeds b27HashSlots 28 134 7
def b27Sample : Nat × Nat := ((certificateNat [0x85426190088c0225, 0x42c360101c080709, 0x8360181c22150886, 0x31885452230188c6, 0x301c62190482c042, 0x2c30190309854230, 0x643312098520b150, 0x25098cc341912094, 0x190e86233190d852, 0x980a15150e84225, 0xc343a0182c542b15, 0x2390985c62390281, 0x289428151c0e85]), 46)
def b27Tags := dagTraceTags b27Mask 46 (dagTagBases b27Stock (certificateNat [0xfeeff28d328a2779, 0xae9eede72ded57dd, 0xcc35ca11c60210af, 0xe31710df46ed1125, 0xb56fe]) (certificateNat [0x6ee3f084028a0450, 0xaad2e4a6c9e95610, 0xcc316851d2400027, 0xf94d001b40ed1125, 0x346fc]) 46) 9 b27Data
def b27CutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.leaf (certificateNat [0x10002000000005ff, 0x3c0])) (.leaf 0x284070000000000)) (.branch (.leaf (certificateNat [0x3104001800008c60, 0x800])) (.leaf (certificateNat [0xf0000001c00788e0, 0x1])))) (.branch (.branch (.leaf 0x1fc4200002) (.leaf (certificateNat [0x40000f0010800000, 0xfc0]))) (.leaf (certificateNat [0x400002f200c20, 0x7802])))) 5) i) b27Cuts
theorem b27CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b27CutsFor i) : x ∈ b27Cuts := by
  exact selectCuts_subset b27Cuts _ x hx
def b27Check (i : Nat) := dagCheckNode b27Mask b27Goal b27Chart (dagKnownCloses b27Goal (b27CutsFor i)) 112 b27States noMoves b27Links b27Sample b27Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b27Autos : DagMovesOK b27Mask b27Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b27Roots : dagCheckRoots b27Mask b27Goal b27Chart (dagKnownCloses b27Goal b27Cuts) b27Witnesses (dagRef 112 b27States noMoves b27Links 0) b27Stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b27Block0 : treeBlock 0 76 b27Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b27Block76 : treeBlock 76 36 b27Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b27Blocks : treeBlock 0 112 b27Check = true := (@treeBlock_merge 0 76 36 b27Check b27Block0 b27Block76)
def b27Known : Known b27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b26Bound) b25Bound) b24Bound) b5Bound) b1Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b27Bound : Lower b27Mask b27Stock b27Goal 10 := by
  apply lowerDag _ _ _ _ b27Autos _ _ _ b27Known _ b27Roots b27Blocks b27CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b27Stock; decide +kernel
  · decide +kernel
  · simp only [b27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def b28Mask : Nat := 0xffff0000f0f00000
def b28Goal : Nat := 0xeee80000e0a00000
def b28Stock : List Nat := [0xaaaa0000a0a00000, 0xcccc0000c0c00000, 0xf0f00000f0f00000, 0xff000000f0000000, 0xffff000000000000]
def b28Witnesses : List (Nat × Nat × Nat) := [(0xaaaa0000a0a00000, 21, 20), (0xcccc0000c0c00000, 58, 56), (0xf0f00000f0f00000, 53, 49), (0xff000000f0000000, 58, 50), (0xffff000000000000, 54, 22)]
def b28Fact : (Nat × List Nat × Nat × Nat) := (b28Mask, b28Stock, 7, b28Goal)
def b28Cuts : List (Nat × List Nat × Nat × Nat) := []
def b28Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[21, 58, 23, 29, 30, 31, 51, 53, 54, 55, 57, 59, 22, 49, 50, 60, 20, 28, 48, 52, 56, 22, 22, 22], rfl⟩
def b28Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.leaf (certificateNat [0x90017d0208012b01, 0x4407850620056401, 0x910b540194016608, 0x740f6401920d9401])) (.leaf 0xb0128401a110)) 16) (packedAt (.leaf 0x0) 1) 5 0 1
def b28States := dagTrace b28Mask b28Stock 6 b28Data
def b28HasEdges : Nat → Nat := (packedAt (.branch (.leaf 0x561b) (.leaf 0x6)) 1)
def b28HashSeeds : Nat → Nat := (packedAt (.leaf 0x33cb0) 4)
def b28HashSlots : Nat → Nat := (packedAt (.branch (.leaf (certificateNat [0xeac2d780033c99cb, 0xad3dca3333c0abdc, 0x2a35c6f471d6c916, 0x7])) (.leaf (certificateNat [0x6acc442000, 0x10b0988db48000]))) 13)
def b28Links := stateLookup b28HasEdges b28HashSeeds b28HashSlots 5 25 5
def b28Sample : Nat × Nat := ((certificateNat [0x78381d0b05c2815, 0x46433188cc381e0b, 0x4360b0d86835188d, 0xa1c0e462391a0d86, 0xe0f8783d1c0e8643, 0x5462150e0542c151, 0x781d0a07428171a0, 0x1f0b07c781e0a078, 0x180d42835180cc38, 0xd860360a0d87835, 0xc6437188dc2c371e, 0x3a1e0e460391a0d, 0xb190ec623b1e0e86, 0xa0f4623d0e0f4703, 0xf8383e0b0f8703d1, 0x783f1c0f8683e190, 0x170e05c781518054, 0xb07468171905c62, 0x78701d1a074621d, 0xc281f1c078681e19, 0x331a0cc2c331e07, 0x5190d438350b0d47, 0xc0d862360e0d8703, 0xe47837180dc28371, 0x2c3a1a0e464390e0, 0x3b1a0e8623a0e0e8, 0x180f4283d1e0ec60]), 96)
def b28Tags := dagTraceTags b28Mask 96 (dagTagBases b28Stock (certificateNat [0xff07f3f1f9fd31e7, 0x3e42ce7af0fc7fc7, 0x3f1f87f879f87cfe, 0xffff80ffdfff0f9f, 0x1f83f01cc01ff8ff, 0xffe000ff81ffff00, 0x1ffffffe003ffe0, 0xffffff00]) (certificateNat [0x10011020001010a0, 0x804464a04010001, 0x1402908a0282050, 0xcd5a8a9b5fef0b1f, 0x150ba0146bb49bd2, 0x2232d4a40d94ca09, 0x77e77feda533fde0, 0xbcdb66bf]) 96) 6 b28Data
def b28CutsFor (i : Nat) := b28Cuts
theorem b28CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b28CutsFor i) : x ∈ b28Cuts := by
  exact hx
def b28Check (i : Nat) := dagCheckNode b28Mask b28Goal b28Chart (dagKnownCloses b28Goal (b28CutsFor i)) 19 b28States noMoves b28Links b28Sample b28Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b28Autos : DagMovesOK b28Mask b28Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b28Roots : dagCheckRoots b28Mask b28Goal b28Chart (dagKnownCloses b28Goal b28Cuts) b28Witnesses (dagRef 19 b28States noMoves b28Links 0) b28Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b28Block0 : treeBlock 0 19 b28Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b28Blocks : treeBlock 0 19 b28Check = true := b28Block0
def b28Known : Known b28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b28Bound : Lower b28Mask b28Stock b28Goal 7 := by
  apply lowerDag _ _ _ _ b28Autos _ _ _ b28Known _ b28Roots b28Blocks b28CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b28Stock; decide +kernel
  · decide +kernel
  · simp only [b28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b29Mask : Nat := 0xf0f0f0ff0f0f0f0
def b29Goal : Nat := 0xe080808e0a0e080
def b29Stock : List Nat := [0xf0f0f0f0, 0xa0a0a0aa0a0a0a0, 0xc0c0c0cc0c0c0c0, 0xf000f00f000f000, 0xf0f0000f0f00000, 0xf0f0f0f00000000]
def b29Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0aa0a0a0a0, 7, 6), (0xc0c0c0cc0c0c0c0, 7, 5), (0xf000f00f000f000, 13, 5), (0xf0f0000f0f00000, 21, 5)]
def b29Fact : (Nat × List Nat × Nat × Nat) := (b29Mask, b29Stock, 8, b29Goal)
def b29Cuts : List (Nat × List Nat × Nat × Nat) := []
def b29Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 14, 21, 35, 58, 15, 23, 29, 30, 31, 43, 5, 22, 41, 42, 49, 50, 4, 6, 12, 20, 28, 32], rfl⟩
def b29Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2002080108012b01, 0x907b00574044403, 0xb801270a13090f08, 0x4f0fb8014b0d2b0c])) (.leaf (certificateNat [0x4411e401c50fc10e, 0xd9157414d113cd12, 0xe919e518b017dd16]))) (.leaf (certificateNat [0x907b00574044403, 0xb8037c024c010f08, 0xcc0390026001130c, 0x9c0254012b112710]))) (.branch (.leaf (certificateNat [0x5723d8039c024801, 0xe403900278015b24, 0x7401442a8b298728, 0x672f632e452db002])) (.leaf (certificateNat [0x740144268b258724, 0xd001632a4529b002, 0x972f932ee401672c, 0x9f337532b0017430])))) (.branch (.branch (.leaf (certificateNat [0x9c01c4017b11e401, 0x44012016d8017f14, 0x331b211ab0037402, 0x371fc40388021001])) (.leaf (certificateNat [0x7b174f164b15d803, 0x4401201ad8017f18, 0x331f211eb0037402, 0x5b23c40157213720]))) (.branch (.leaf (certificateNat [0x7433973228019330, 0x4c019f367535b001, 0xb13bb03ab401a338, 0x200208010801b63d])) (.leaf (certificateNat [0xe01b773b035a334, 0x2a057c0126031202, 0x9c014e087c014a06, 0x200d90017e0b7a0a]))))) 16) (packedAt (.leaf 0x0) 1) 8 0 1
def b29States := dagTrace b29Mask b29Stock 7 b29Data
def b29HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf 0x4807) (.leaf 0x4)) (.leaf 0x4220)) (.branch (.leaf 0x821) (.leaf 0x2288))) (.branch (.branch (.leaf 0x10ed) (.leaf 0x40a0)) (.branch (.leaf 0x6a92) (.leaf 0x4a4c)))) 1)
def b29HashSeeds : Nat → Nat := (packedAt (.branch (.branch (.leaf (certificateNat [0x10309011b010000, 0x1a0226023f016003])) (.leaf 0xa81b26)) (.leaf (certificateNat [0x5000c2349080038, 0x40800023a040f2f]))) 8)
def b29HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x162ac1c762b, 0x81740000825c, 0x2955ef71960de012, 0x922ff1450000b709])) (.leaf (certificateNat [0x6416436cf2010000, 0xe767000091117d80, 0x494aec1bbb73f06f, 0x3954d27aed87]))) (.leaf (certificateNat [0x4621da0ed71fd17c, 0xf760d13e952c9c72, 0xb1379884fa1e2203, 0xe36d2f767b7f6b24]))) (.branch (.branch (.leaf (certificateNat [0xaa56811a323f0000, 0x416988594a829620, 0xa3130a0c3b3b7319, 0x5b15bf401b08420a])) (.leaf (certificateNat [0xc427ad0f9d100000, 0x350480332d26065f, 0x541d1905]))) (.leaf (certificateNat [0xec307e35a206404e, 0x3048ed5e00009a7d, 0x35020000132a887b, 0x7c57a38ae168d12d])))) (.branch (.branch (.branch (.leaf (certificateNat [0x917e0000fc38, 0x578e12550798d07, 0x1280000b3650000, 0x2d81d8229e640000])) (.leaf (certificateNat [0x5c4b0000b03d, 0x694900000000, 0x5c8cde0bc8230000, 0x568b2f537d6e8e70]))) (.leaf (certificateNat [0xf4664488655d7c6a, 0x5e3284775b4cc33a, 0x585182852839394f, 0x2b31b08389635258]))) (.branch (.leaf (certificateNat [0x5e3c0000682e6e34, 0xf0179a43d889cb4d, 0x21410000b4619786, 0xaa6b58426244e518])) (.leaf (certificateNat [0xf14639470000, 0xfe14000000005650, 0x3075fa520000, 0xb05a6c5b29294336]))))) 16)
def b29Links := stateLookup b29HasEdges b29HashSeeds b29HashSlots 35 170 8
def b29Sample : Nat × Nat := ((certificateNat [0x81c4407108344215, 0xc180e0b078522b10, 0xc3a060340a230308, 0x9030382c150e0542, 0xe03862331488c703, 0xe80a07148340c070, 0x380d190cc62391c0, 0x3a02854543a0b038, 0x1503828151088c64, 0xac52390e0780a0d, 0x621515]), 37)
def b29Tags := dagTraceTags b29Mask 37 (dagTagBases b29Stock (certificateNat [0x3bbb73f3cb1e3a6f, 0x33392adade97f3ad, 0x2165ce15c217cbb5, 0x1869c38b]) (certificateNat [0xb3023634b163fe0, 0x6528225a10d292a5, 0x3f253e35c2074295, 0x3969d380]) 37) 7 b29Data
def b29CutsFor (i : Nat) := b29Cuts
theorem b29CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b29CutsFor i) : x ∈ b29Cuts := by
  exact hx
def b29Check (i : Nat) := dagCheckNode b29Mask b29Goal b29Chart (dagKnownCloses b29Goal (b29CutsFor i)) 140 b29States noMoves b29Links b29Sample b29Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b29Autos : DagMovesOK b29Mask b29Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b29Roots : dagCheckRoots b29Mask b29Goal b29Chart (dagKnownCloses b29Goal b29Cuts) b29Witnesses (dagRef 140 b29States noMoves b29Links 0) b29Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b29Block0 : treeBlock 0 76 b29Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b29Block76 : treeBlock 76 64 b29Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b29Blocks : treeBlock 0 140 b29Check = true := (@treeBlock_merge 0 76 64 b29Check b29Block0 b29Block76)
def b29Known : Known b29Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b29Bound : Lower b29Mask b29Stock b29Goal 8 := by
  apply lowerDag _ _ _ _ b29Autos _ _ _ b29Known _ b29Roots b29Blocks b29CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b29Stock; decide +kernel
  · decide +kernel
  · simp only [b29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b30Mask : Nat := 0xff00ff0000f000f0
def b30Goal : Nat := 0xee00e80000a00080
def b30Stock : List Nat := [0xaa00aa0000a000a0, 0xcc00cc0000c000c0, 0xf000f00000f000f0, 0xff00000000f00000, 0xff00ff0000000000]
def b30Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa0000a000a0, 7, 6), (0xcc00cc0000c000c0, 7, 5), (0xf000f00000f000f0, 45, 41), (0xff00000000f00000, 21, 5), (0xff00ff0000000000, 45, 5)]
def b30Fact : (Nat × List Nat × Nat × Nat) := (b30Mask, b30Stock, 7, b30Goal)
def b30Cuts : List (Nat × List Nat × Nat × Nat) := []
def b30Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 21, 58, 23, 43, 45, 46, 47, 57, 59, 61, 62, 5, 22, 41, 42, 60, 4, 6, 20, 40, 44, 56, 5], rfl⟩
def b30Data : Nat → Nat × Nat := compactNode (packedAt (.leaf (certificateNat [0x4403200208012b01, 0x920791069c016604, 0xb00a74096401])) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def b30States := dagTrace b30Mask b30Stock 6 b30Data
def b30HasEdges : Nat → Nat := (packedAt (.leaf 0x123) 1)
def b30HashSeeds : Nat → Nat := (packedAt (.leaf 0xa0) 4)
def b30HashSlots : Nat → Nat := (packedAt (.leaf (certificateNat [0x218494bed66e95f7, 0x31a000aa3c0, 0xdc5511000e680])) 12)
def b30Links := stateLookup b30HasEdges b30HashSeeds b30HashSlots 3 15 4
def b30Sample : Nat × Nat := ((certificateNat [0x540a150301c0a07, 0x4542b148ac2c170a, 0x82e150b8582d148b, 0xa150e87039148e45, 0x201c783e1e0f4703, 0x5c2c15020542c070, 0x502b0a05c0c17028, 0x2e1e0b4502d028b4, 0x148bc782e140b80c, 0xe45039160bc542f, 0xc523b1e0e8503a1e, 0x83d148f4703b150e, 0xe150f82c3e1c0f45, 0xa01c783f1c0f8583, 0xac08171e0540c150, 0x542d020b4702b160, 0x2e0b0b8082e1c0b4, 0x30bc0a2f1c0b852, 0xe454391e0bc502f, 0xc583a148e82c3a16, 0x83d028f4783b140e, 0xe0a0f80c3e140f42, 0x50fc523f0b0fc503, 0x1c52071c0fc583f1, 0x5815148545807150, 0x2b028ac78171c054, 0xa0b40c2d1e0ac0c]), 96)
def b30Tags := dagTraceTags b30Mask 96 (dagTagBases b30Stock (certificateNat [0xc3ff0fcf8ffe99ff, 0xf1e76673ffff8f8f, 0x3c7ff1f3fc73f1f3, 0xff9ffe03feff879f, 0xf9f81cc7fffe03, 0x78ffffc001dfffc, 0xffe1ffffff01ffe0, 0xf80fffff]) (certificateNat [0x50000240822008a5, 0x1054225208910220, 0x5022901489043081, 0xccbf542a5aff851f, 0x4895d018fd44b75a, 0xa608a5122a4b9928, 0x3369efffed01ffe0, 0x27ff49ef]) 96) 6 b30Data
def b30CutsFor (i : Nat) := b30Cuts
theorem b30CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b30CutsFor i) : x ∈ b30Cuts := by
  exact hx
def b30Check (i : Nat) := dagCheckNode b30Mask b30Goal b30Chart (dagKnownCloses b30Goal (b30CutsFor i)) 11 b30States noMoves b30Links b30Sample b30Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b30Autos : DagMovesOK b30Mask b30Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b30Roots : dagCheckRoots b30Mask b30Goal b30Chart (dagKnownCloses b30Goal b30Cuts) b30Witnesses (dagRef 11 b30States noMoves b30Links 0) b30Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b30Block0 : treeBlock 0 11 b30Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b30Blocks : treeBlock 0 11 b30Check = true := b30Block0
def b30Known : Known b30Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b30Bound : Lower b30Mask b30Stock b30Goal 7 := by
  apply lowerDag _ _ _ _ b30Autos _ _ _ b30Known _ b30Roots b30Blocks b30CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b30Stock; decide +kernel
  · decide +kernel
  · simp only [b30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def b31Mask : Nat := 0xfffffffff0f0f0f0
def b31Goal : Nat := 0xeee8e8e8e0a0e080
def b31Stock : List Nat := [0xaaaaaaaaa0a0a0a0, 0xccccccccc0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00f000f000, 0xffff0000f0f00000, 0xffffffff00000000]
def b31Witnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaa0a0a0a0, 7, 6), (0xccccccccc0c0c0c0, 7, 5), (0xf0f0f0f0f0f0f0f0, 37, 33), (0xff00ff00f000f000, 13, 5), (0xffff0000f0f00000, 21, 5), (0xffffffff00000000, 37, 5)]
def b31Fact : (Nat × List Nat × Nat × Nat) := (b31Mask, b31Stock, 10, b31Goal)
def b31Cuts : List (Nat × List Nat × Nat × Nat) := [b26Fact, b28Fact, b29Fact, b19Fact, b30Fact]
def b31Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 13, 14, 21, 35, 37, 38, 58, 15, 23, 29, 30, 5, 22, 41, 42, 49, 50, 60, 4, 6, 12, 20, 28], rfl⟩
def b31Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x781024041002b701, 0x8ac144e0813030, 0x52dc24f6104f0790, 0x11004401914015d8, 0x3a01])) (.leaf (certificateNat [0x4811f405cffef902, 0x80be3fe9808b0034, 0x104805f3fe2b0209, 0x150]))) (.leaf (certificateNat [0x501020056ffe1001, 0x34500cc00508011, 0x5110261a11200127, 0x2c034e81834018a8, 0x9887]))) (.branch (.leaf (certificateNat [0x8972c0b42002742b, 0xd30c42002f82f9, 0x1180044002138808, 0x93004880b1403660, 0x3003])) (.leaf (certificateNat [0x2011e404b7ff4c11, 0xffbe015cc0891032, 0x9680c4004110143, 0x2c01ce80d0a05900, 0x9884])))) (.branch (.branch (.leaf (certificateNat [0xa01b3008c002360c, 0x9c8004b42256108, 0xbc3005842ae40145, 0xcb00a28030e18850, 0x220d])) (.leaf (certificateNat [0xa00b7c81f008b003, 0x12b9c91f002b0228, 0x10380443fef9267c, 0x480049c084a03090, 0x5b03]))) (.branch (.leaf (certificateNat [0x2064282e40025a09, 0x84c4086802610d2, 0xa480066224b0113a, 0x88004579b4c157c0, 0x9000])) (.leaf (certificateNat [0x805b682a5804e401, 0xffbe03a4003310c5, 0xb900d0a04790133, 0x3e006580ce605580, 0x7c04]))))) (.branch (.branch (.branch (.leaf (certificateNat [0x60139004ce40451f, 0x12c004e84893239, 0x1b38099a02dd277c, 0x45005be58f804580, 0x5817])) (.leaf (certificateNat [0x480883fe5a1cb001, 0x8289c1026060f020, 0x4b90049e0f200115, 0xaec316e1700013d8, 0x8a00]))) (.branch (.leaf (certificateNat [0x8019d0088802cc18, 0xb3479f00ae9045, 0x1110062842ce2090, 0xc5499f008b0033a0, 0x8b13])) (.leaf (certificateNat [0xa811100628064402, 0x84ac0222a0eb0034, 0x84c081e0244ff96, 0x93c18560a2704660, 0x3d83])))) (.branch (.branch (.leaf (certificateNat [0x8043741ce80cce05, 0x11f0049a20f8095, 0xb480049c2900035c, 0x2c00c880420013e0, 0x3e8d])) (.leaf (certificateNat [0x102ad00440071401, 0x99820ca0ec5066, 0x6ac030e817160a90, 0xd30405002f80e988, 0x1bff]))) (.branch (.leaf (certificateNat [0x200880049fc34c13, 0x8339004880885037, 0x5398256002e40748, 0xbf00410027bec7c0, 0x1501])) (.leaf (certificateNat [0x200b341186072001, 0x2b4411a00295022, 0x1a54088802ce0a7c, 0xac0419e1ee504580, 0x7c00])))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x893e0156008dd03, 0x8b480046e2833131, 0xb1c65863087172d, 0xb7408e802441b8a0, 0x5801])) (.leaf (certificateNat [0xdffd3045f0212001, 0x824b00a280220015, 0xc501e5802440584, 0x2c02e2a14b002220, 0x9606]))) (.branch (.leaf (certificateNat [0x8023740ce8044401, 0x127004c21af8055, 0x99848c42320036c, 0x36005222b20026c0, 0x9001])) (.leaf (certificateNat [0x8440587ff4c09, 0x968144008cc023, 0x52c024e811190790, 0xb1ffe9818f80b988, 0x7e80])))) (.branch (.branch (.leaf (certificateNat [0xc0fcc479603a741c, 0x820041eab4c207, 0x312815f806b40224, 0xb340c88042001260, 0x4a00])) (.leaf (certificateNat [0x99824c410fe07, 0x7458359c18960b9, 0x92c044e82114018d, 0x8cffe9828f813988, 0x880]))) (.branch (.leaf (certificateNat [0x91014aa083503, 0xc8025b41074079, 0x748435f006b0023a, 0x480066220b00f910, 0x7c09])) (.leaf (certificateNat [0x2018d408520293ff, 0x3c8006620ab0042, 0xac004e9ff4c089d, 0xb77fdf008e7037c0, 0x5b80]))))) (.branch (.branch (.branch (.leaf (certificateNat [0xc993e0c5ce60f801, 0x18a8084c0209347, 0x3ad81a40024e0425, 0xa2008b00232087f0, 0x8601])) (.leaf (certificateNat [0xe811d004881f2c02, 0x99c508a26b0036, 0x9d061262f2c0272, 0x33405ba36f802580, 0x6701]))) (.branch (.leaf (certificateNat [0x895ac0a890027428, 0xdbd30b9f05b14019, 0x1150045404080113, 0xa0056c0d1403300, 0x2c84])) (.leaf (certificateNat [0x800b742960027408, 0x87ac039be1af8025, 0x848081c0245ff73, 0xad818540a2604600, 0x5103])))) (.branch (.branch (.leaf (certificateNat [0xc8f130056c38b801, 0x1113005fc4100015, 0x23340c8804200180, 0xd8a46a510127580, 0x2215])) (.leaf (certificateNat [0xa024800488044901, 0x11d006400cda053, 0x64882e4214f80358, 0x4800a2803310d580, 0x7c08]))) (.branch (.leaf (certificateNat [0xf03c80049c0acc01, 0x8191008400300087, 0x7b3438881b010c66, 0xce84a6222b0103a0, 0xa609])) (.leaf (certificateNat [0xe80b7ffdf026e712, 0x8111006280709027, 0x4c5421ca08b0034a, 0xac3fe5a16e50a580, 0x7c00]))))))) 17) (packedAt (.branch (.leaf (certificateNat [0x94892244d1340501, 0x815bd6f5795e5254, 0x99e6459161d87605, 0x1dc76e1b86a1a867, 0x779de765d9741d07])) (.leaf (certificateNat [0x6806017f9fe7c9f2, 0x8260981a0]))) 20) 10 21 5
def b31States := dagTrace b31Mask b31Stock 9 b31Data
def b31HasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x5087) (.leaf 0x485)) (.leaf 0x1115)) (.branch (.leaf 0x46bb) (.leaf 0xb05))) (.branch (.branch (.leaf 0x2542) (.leaf 0x4528)) (.branch (.leaf 0xc422) (.leaf 0x4921)))) (.branch (.branch (.branch (.leaf 0x4244) (.leaf 0x9509)) (.branch (.leaf 0x8482) (.leaf 0xa84))) (.branch (.branch (.leaf 0x1440) (.leaf 0x3085)) (.branch (.leaf 0x624d) (.leaf 0x82a9))))) (.branch (.branch (.branch (.branch (.leaf 0x2840) (.leaf 0x8a31)) (.branch (.leaf 0x4841) (.leaf 0x808c))) (.branch (.branch (.leaf 0x90c0) (.leaf 0x8108)) (.branch (.leaf 0x608e) (.leaf 0xcc43)))) (.branch (.branch (.branch (.leaf 0x2229) (.leaf 0x4884)) (.branch (.leaf 0x45da) (.leaf 0xa8a))) (.branch (.branch (.leaf 0x2155) (.leaf 0x3047)) (.branch (.leaf 0x1c25) (.leaf 0xb04e)))))) 1)
def b31HashSeeds : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x8431201020f2505, 0x10b040718160901])) (.leaf 0x48120)) (.leaf (certificateNat [0x222000401110000, 0x3b0c0401160100]))) (.branch (.leaf (certificateNat [0x160b000138010022, 0x101133c0c040c])) (.leaf (certificateNat [0x80108261c37040d, 0x38e1592150e0f0c])))) (.branch (.branch (.leaf (certificateNat [0x10220328030107, 0x192603051d0e070c])) (.leaf (certificateNat [0x423408874d1e1c6c, 0x4c1f120017482022]))) (.branch (.leaf (certificateNat [0x380c0c3301190b1d, 0x110a160b0603570c])) (.leaf (certificateNat [0x1026937030000b6, 0xa1726c0116260f62]))))) 8)
def b31HashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x40a9149d75a1448a, 0xa011bb5226a0fd2e, 0x5506a1c215e6ae42, 0x7174866ded5c3698, 0xd56cf698])) (.leaf (certificateNat [0x52c30d69080700ce, 0x3893606753b1bcce, 0x2f9bbd472, 0x15318a1ac000000, 0xe8264000]))) (.leaf (certificateNat [0x7400000165340000, 0x4f26ad4f987, 0x19699b4b20000, 0xd190223d13362080, 0x2b4e]))) (.branch (.leaf (certificateNat [0x492a9a4e3360bc34, 0x5c00a00002b0d510, 0x8029479000002646, 0x3d24b1b420d84942, 0xc35e8549])) (.leaf (certificateNat [0x1a6cdd5f6026f0d3, 0x9b5812c4d1c1736e, 0x9ddcd6f80000dd3e, 0xcd2f3ed2bd007d0, 0xfb470000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x74a20480f81c686d, 0xca5f5ec2789d9422, 0x4c2f8820ddf25c7a, 0x4bd75ab431000001, 0xe65d9e1b])) (.leaf (certificateNat [0x586c9b865169406c, 0x32e041f724984bc0, 0x5053e73160aa457b, 0xfe07780000790711, 0xcc0de2d2]))) (.leaf (certificateNat [0x229c16e0e701b5, 0x7a5470d02efce300, 0x9400460a3d694f21, 0xb17669dcf000004, 0x1453]))) (.branch (.leaf (certificateNat [0x44a718c295dc74c5, 0x61e32c67400002f, 0x92a670fcc1c24710, 0x1a327ea015973072, 0x1f601586])) (.leaf (certificateNat [0x7ce2c46c70b2c195, 0x40000000005d3a11, 0x58e00001a843632a, 0xd4f5f40027774209, 0xd703d090]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x5505d64f3508c167, 0x7d157c69dfa09e3, 0x9446a6bfe10f0000, 0xcd385f166cb0373, 0xde0c859c])) (.leaf (certificateNat [0x1ad6478d943a9486, 0xa18e6fa39d20a078, 0x4ec9c004456f7b09, 0x48a4e01ccce41efa, 0x28328b58]))) (.leaf (certificateNat [0x5630d5100003f8d2, 0x40000a93015475b3, 0x83e0000329397944, 0x4000000000643ee5, 0x98f]))) (.branch (.leaf (certificateNat [0x372ddee3d5ee09f6, 0x1202086e50c47bc, 0x5a26141a90459018, 0xc8f038284263413c, 0xb277d4c9])) (.leaf (certificateNat [0x6c9920c9b111a553, 0x23de0f5063d43379, 0xdf09f7448416aa44, 0x70f717f5ad1476f7, 0x7f7fc8d2])))) (.branch (.branch (.leaf (certificateNat [0x153a571484506523, 0xeed59f50b8c4f8f3, 0xa6d547f2101e72b, 0xb2e158d0b1eb5b59, 0x45734d1c])) (.leaf (certificateNat [0x290ad7c9f7f6916c, 0x495bd4c66d890333, 0x4d07435e5165404d, 0xbe03c619fa9c0e19, 0x24236641]))) (.branch (.leaf (certificateNat [0x23a183ada427ed74, 0x29c9d0c5f9d56077, 0x589562312dda4e43, 0x9732e05c6a17125c, 0xb17becc2])) (.leaf (certificateNat [0x220a8771756ca880, 0xa014300000000096, 0x43500001b5ce6056, 0x63e6fd7d6b031326, 0xeb518746])))))) (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x74f48f7214c40d1, 0x59819a230e411a20, 0x1411440055a1f166, 0x891019842a756dd2, 0xfc312d9d])) (.leaf (certificateNat [0x18b31d7000002920, 0x2e487664dd9d7041, 0xdf41046094f01653, 0xd317ae02867523c, 0x8f4a1849]))) (.leaf (certificateNat [0x2b9ec732255800e2, 0xe6d160000178b73e, 0x883466803e039342, 0x241f591b1f22eb3, 0x43488000]))) (.branch (.leaf (certificateNat [0x7ed285b3b7a40000, 0x4dcdb1b3237196b1, 0x58f096ea544fb169, 0xfda3b990cd4425a6, 0xef3657cc])) (.leaf (certificateNat [0x260acea644ff9ce4, 0x181b09479494cbd1, 0x1978afcb4fa5e, 0x8c31fc00001c3780, 0x656acb5f])))) (.branch (.branch (.leaf (certificateNat [0x286b879830f27183, 0x398d421213ac36a4, 0xe137fb4c76b64, 0xea23cf0da80b0440, 0xdf72a514])) (.leaf (certificateNat [0x2f1527362820b5, 0x81a00d83f2c0bb00, 0xc9010719f924b, 0xe000000000000000, 0xf74ca45a]))) (.branch (.leaf (certificateNat [0x7117c10922aea9fe, 0x265c70000230e986, 0xc713f28c884d0000, 0xbba5cb6545b917f1, 0x2bd3])) (.leaf (certificateNat [0x61624eb3004df83d, 0xa4e8f2032c55ce5, 0x1b79e593c0000, 0x52b4cc00007d1f00, 0xc190ece]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x58f5129f11da6186, 0x81d1d6a1e848f6f0, 0xc97563f9c0accf12, 0x4b545c9c8b7758a1, 0xfa82ab41])) (.leaf (certificateNat [0x139e425bf2c108f7, 0xca598ea1ca41ea25, 0x430f1380653d421b, 0x7ce2e60c3bb770eb, 0xde26ed05]))) (.leaf (certificateNat [0x161cd4fd72040000, 0x2a02b00000000089, 0xde1191b800000000, 0xe0000000005964f3, 0x6a5a8193]))) (.branch (.leaf (certificateNat [0x6a760be134789d8d, 0xc2c1200002d02f7d, 0x19c211966867613f, 0xd4914450dd00000c, 0x5201fb05])) (.leaf (certificateNat [0x3bdc99ed36d85dfc, 0x530f5082542d4ab4, 0x859b708a6a05ca08, 0x266156cc1a4900ec, 0x3f1d2f45])))) (.branch (.branch (.leaf (certificateNat [0x621ed9a000000c68, 0x8a95dff74d64415f, 0x492cf65e2c24203c, 0x13016ed6eda18c5, 0x6d7e4000])) (.leaf (certificateNat [0x244a1f79e250c20b, 0x228a5a0642, 0xdaaf87c6d5550000, 0xdb0296b0b3bb07a8, 0x1e645b0b]))) (.branch (.leaf (certificateNat [0x5f545c00000c131, 0xc59791f41e2c7e07, 0x4a8180b5f58bd068, 0xdd8648000075773c, 0xb45d58d2])) (.leaf (certificateNat [0x1433d5ffd2b41d7f, 0x169261c55f555e0c, 0x5c67e2fe28a7857a, 0x90000000008808d2, 0x4d2db88c]))))))) 18)
def b31Links := stateLookup b31HasEdges b31HashSeeds b31HashSlots 131 592 10
def b31Sample : Nat × Nat := ((certificateNat [0x85c5223108b40c23, 0x8780e02034520d02, 0x80d0209452251009, 0x5020982c170e0785, 0xb0e80c0e0201c402, 0x1c58260309838150, 0x68151888c62250b0, 0x2b1e078703a1a0d4, 0x1c0e42c26150ac52, 0xd8522d1a0d82c1e, 0x87839148e40c0719, 0x239150380a071e0e, 0x30b0d862350b0546, 0x60380a0d18854643, 0xb8623302894543a0, 0x180d02854643a150]), 57)
def b31Tags := dagTraceTags b31Mask 57 (dagTagBases b31Stock (certificateNat [0x9b99dd74b3e4d73f, 0xffe8ecc736f97771, 0x186396aeec7d2df7, 0xf061808b38372de0, 0xdedb4c70ed4fceb8, 0xf8e9d]) (certificateNat [0x299952410c0011e, 0xf9a4c8d432c05620, 0xa06aa62ca74d2cfe, 0xfe618409301725e0, 0xd7fa08bac50fccbc, 0xe9add]) 57) 9 b31Data
def b31CutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x40000e7, 0xa])) (.leaf 0x1c007c00021e4)) (.leaf 0x1e0)) (.branch (.leaf (certificateNat [0x2f0280052c02, 0x2014])) (.leaf 0x100078002021a0))) (.branch (.branch (.leaf 0x1) (.leaf (certificateNat [0x1e4a800500400, 0x4000]))) (.branch (.leaf (certificateNat [0x21000000000400, 0x1e])) (.leaf (certificateNat [0x187400f909120090, 0x911b]))))) (.branch (.branch (.branch (.leaf (certificateNat [0x91000a024204, 0x2802])) (.leaf 0x1c40)) (.branch (.leaf (certificateNat [0x1800000000004, 0x2000])) (.leaf (certificateNat [0x7000c000100, 0x40])))) (.branch (.branch (.leaf (certificateNat [0x620800000000000, 0x4000])) (.leaf (certificateNat [0x508410000000000, 0x7880]))) (.branch (.leaf 0xf1200d20008001a0) (.leaf (certificateNat [0x20092000005500, 0x4dc])))))) (.branch (.branch (.branch (.branch (.leaf 0x5000000000200000) (.leaf (certificateNat [0x20004000060000, 0x6088]))) (.branch (.leaf 0x4800000000000) (.leaf (certificateNat [0x1e0, 0x4300])))) (.branch (.branch (.leaf 0x2800005e000000) (.leaf (certificateNat [0x40, 0x3c0]))) (.branch (.leaf 0x200000300000040) (.leaf (certificateNat [0x15e0085200000f, 0x6ca]))))) (.branch (.branch (.branch (.leaf 0x2000001000f25400) (.leaf (certificateNat [0x140484080000a0, 0x122]))) (.branch (.leaf (certificateNat [0x7a4600a001, 0x10])) (.leaf (certificateNat [0xf0142000405, 0x8000])))) (.branch (.branch (.leaf (certificateNat [0x8020004014000100, 0x1000])) (.leaf 0x10000018000000)) (.branch (.leaf (certificateNat [0x8000005000a00000, 0x212])) (.leaf (certificateNat [0x10bc00401290b521, 0xa9c2]))))))) 5) i) b31Cuts
theorem b31CutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ b31CutsFor i) : x ∈ b31Cuts := by
  exact selectCuts_subset b31Cuts _ x hx
def b31Check (i : Nat) := dagCheckNode b31Mask b31Goal b31Chart (dagKnownCloses b31Goal (b31CutsFor i)) 524 b31States noMoves b31Links b31Sample b31Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b31Autos : DagMovesOK b31Mask b31Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b31Roots : dagCheckRoots b31Mask b31Goal b31Chart (dagKnownCloses b31Goal b31Cuts) b31Witnesses (dagRef 524 b31States noMoves b31Links 0) b31Stock 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block0 : treeBlock 0 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block76 : treeBlock 76 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block152 : treeBlock 152 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block228 : treeBlock 228 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block304 : treeBlock 304 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block380 : treeBlock 380 76 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem b31Block456 : treeBlock 456 68 b31Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def b31Blocks : treeBlock 0 524 b31Check = true := (@treeBlock_merge 0 228 296 b31Check (@treeBlock_merge 0 76 152 b31Check b31Block0 (@treeBlock_merge 76 76 76 b31Check b31Block76 b31Block152)) (@treeBlock_merge 228 76 220 b31Check b31Block228 (@treeBlock_merge 304 76 144 b31Check b31Block304 (@treeBlock_merge 380 76 68 b31Check b31Block380 b31Block456))))
def b31Known : Known b31Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b30Bound) b19Bound) b29Bound) b28Bound) b26Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def b31Bound : Lower b31Mask b31Stock b31Goal 10 := by
  apply lowerDag _ _ _ _ b31Autos _ _ _ b31Known _ b31Roots b31Blocks b31CutsSub
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold b31Stock; decide +kernel
  · decide +kernel
  · simp only [b31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def rootMask : Nat := 0xffffffffffffffff
def rootGoal : Nat := 0xeee8e8e8eaa0e880
def rootStock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rootWitnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 7, 6), (0xcccccccccccccccc, 7, 5), (0xf0f0f0f0f0f0f0f0, 7, 3), (0xff00ff00ff00ff00, 11, 3), (0xffff0000ffff0000, 21, 5), (0xffffffff00000000, 35, 3)]
def rootCuts : List (Nat × List Nat × Nat × Nat) := [b0Fact, b1Fact, b2Fact, b3Fact, b4Fact, b5Fact, b6Fact, b7Fact, b8Fact, b9Fact, b10Fact, b15Fact, b21Fact, b23Fact, b27Fact, b31Fact]
def rootChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 13, 14, 21, 25, 35, 37, 38, 58, 15, 23, 5, 19, 22, 26, 41, 42, 49, 50, 60, 0, 1, 2], rfl⟩
def rootDataPart0 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x700824041002b701, 0x29d00604074c012, 0x4d300d6004740122, 0x3e00d600425013a0, 0xa602])) (.leaf (certificateNat [0xa0115c052806b001, 0x7fac421600e96063, 0x19f808540227013a, 0xa804960d4c04810, 0x8101]))) (.leaf (certificateNat [0x10131804afeb4c32, 0x364c15f008b003b, 0x11d004b7fbac07a6, 0xa1fff58094c037c0, 0x4500]))) (.branch (.branch (.leaf (certificateNat [0x601ac008e8024406, 0x1be0096002740aa, 0x8ce005461e750ea6, 0xac051b80323126d8, 0x7c00])) (.leaf (certificateNat [0xa0099c8960098001, 0xb9411600780013, 0x4d300960038006c6, 0xc68062a5b4c0ac08, 0x3a00]))) (.leaf (certificateNat [0x2008cc5a98087403, 0x19d006400237186, 0x108005863b4c0491, 0xd3015b80321033a0, 0x6391])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa0339004ce08f802, 0x8536c24ea10f8013, 0xb1475f218f80b6f, 0xc38869806b002870, 0x2200])) (.leaf (certificateNat [0x400b9f4f580b7401, 0xa80111206b0014, 0xa20065fb4a10658, 0xccf7d42088903580, 0xa880]))) (.leaf (certificateNat [0x2009f005ca14b009, 0xffeb03d70038e0d7, 0x19d008880228018b, 0x2581c520d3104580, 0x6904]))) (.branch (.branch (.leaf (certificateNat [0xd8dd3005f0333318, 0x8f924084a034c1c9, 0x1be009600245ffa6, 0x1d004500263ffd60, 0x5801])) (.leaf (certificateNat [0x810200496029401, 0x8095c18500291038, 0xa582ce812200208, 0x9d005a01c85023c8, 0x780]))) (.leaf (certificateNat [0xc00c941b18027404, 0x5e3829f0038c089, 0x102006a002c787d6, 0x8006100b51043a0, 0x3a01])))))
def rootDataPart1 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x280a745698027413, 0x80cb867180327173, 0x938056fff4c1b4a, 0xac010e8064402100, 0x9882])) (.leaf (certificateNat [0xf032c0092402dc03, 0x89c056164f8076, 0x1c0808fc02490314, 0xa005fe107b07a60, 0xa605]))) (.leaf (certificateNat [0xf126b035f018f801, 0x19d00a000249013, 0x453008e8027905a6, 0x600060614ff095d8, 0x1006]))) (.branch (.branch (.leaf (certificateNat [0x69d0940698713f37, 0x1d88098c0257ffa, 0xfeb01a980af80458, 0xac008880220012d7, 0x7c01])) (.leaf (certificateNat [0x801080050a02a227, 0xa1c1a9808f8035, 0x1ac008880291089c, 0xce005261b4c047c0, 0x3a07]))) (.leaf (certificateNat [0x201c240840030101, 0x841100a020220052, 0x6430046615540110, 0x1d0050a1cd8011b8, 0x2208])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa9fbe42df014eb09, 0x24c80c94040e013, 0xa8d18b2029f44a6, 0xb7d28b202db48a60, 0x7e80])) (.leaf (certificateNat [0x3ffad00894034d38, 0x80a2ffcea0474014, 0x1ac008e80208015a, 0x9381e980b3a04728, 0xa600]))) (.leaf (certificateNat [0xe00b1804af314d35, 0xc3015b00724014, 0x2c881248029e0222, 0x48006c4194c06580, 0xba01]))) (.branch (.leaf (certificateNat [0x58389c1820025602, 0x9ec2aa80428012, 0xd37fc5002b70c14, 0x894049c020fff3d0, 0x3f00])) (.leaf (certificateNat [0xc80d3072e803331a, 0x8093cccf0034d1e3, 0x2d300d6004740142, 0x2c00ce8047901220, 0x7202])))))
def rootDataPart2 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x798bacc1ce5eb12e, 0x1add00ad00333329, 0xccece1f26f4c017c, 0xd34f0f2034c3a9f9, 0x3c00])) (.leaf (certificateNat [0xb825300888029601, 0x819d00888031a054, 0x646c2e980af8046e, 0xa8c3e9804b0013a0, 0x9c00]))) (.leaf (certificateNat [0x601be0096002c001, 0xce0099802c205a, 0x1be0096002cc095c, 0x2e0067002ce0da60, 0x5808]))) (.branch (.branch (.leaf (certificateNat [0xc019100840028a09, 0x91005881d4c047, 0x99c148a08f8023a, 0x9d0252802cf07720, 0x7c00])) (.leaf (certificateNat [0xa873e0096002740b, 0x33be0456020a30f3, 0x1be00570020f013a, 0x5300a04022705a60, 0x2584]))) (.leaf (certificateNat [0x60213006ea047401, 0x1c0c089e0274baa, 0xe0804eb7f4d04a6, 0xeb0166006e802440, 0x91e2])))) (.branch (.branch (.branch (.leaf (certificateNat [0xe0091422980d2e05, 0xb34325802670a7, 0x2a8005ca06b0028d, 0xa745298027412a60, 0x3280])) (.leaf (certificateNat [0xbff9e0069ac4b707, 0x81d3004e80211012, 0x3d3019b80323043a, 0x1d00492025a09a68, 0xa601]))) (.leaf (certificateNat [0x200934044030f807, 0x80910169806b0022, 0x553011f006b00224, 0x4e0098002970b228, 0x6787]))) (.branch (.branch (.leaf (certificateNat [0x59122005ce40b11f, 0xccc9510032f237, 0x53e4a69802f827b4, 0xd30b67e58c4019d9, 0x2480])) (.leaf (certificateNat [0x680b6ffe9802a3ff, 0x811e404ca0685012, 0xfac0150e0885033d, 0x3e0041002fd016ff, 0xa601]))) (.leaf (certificateNat [0xa80a5fff58314c17, 0xc9413180274025, 0x4e3821f0038c069c, 0x5d0052c0317ffd60, 0xc001])))))
def rootDataPart3 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc0ab9c51f002b012, 0x11f8048a68f9167, 0xc8815b408e40151, 0x53025f010b007500, 0x339f])) (.leaf (certificateNat [0x90103804ea2af904, 0x80b6c6a980914019, 0xfc2009fa02df1c32, 0xc38058abcf9207c0, 0x7e80]))) (.leaf (certificateNat [0xa00a20058745ac07, 0xd44c41560088a033, 0x66b00d6004740163, 0x2c008e802880185d, 0x4502]))) (.branch (.branch (.leaf (certificateNat [0x1ffb74326002750a, 0x7fcc40d60048a016, 0x19d0096a02440163, 0x99c1df8024505a60, 0x9600])) (.leaf (certificateNat [0x4009ec569a274c12, 0x139006ac0738010, 0x48d0085002cd0696, 0xb10071c174c019c0, 0xa606]))) (.leaf (certificateNat [0x808800577fe1001, 0x23740ce80444018, 0x19d009fa0244067c, 0xcb81a580ab0046e8, 0x7c03])))) (.branch (.branch (.branch (.leaf (certificateNat [0x691ad408f2034c20, 0x808a40527feb401a, 0x9d0052ffedd0368, 0xd301718032703a60, 0x67ff])) (.leaf (certificateNat [0x600a8c2418027507, 0x872c037080730016, 0x94800a1003900158, 0xc500dfc04fc01988, 0x2200]))) (.leaf (certificateNat [0xc024cc0e9802b001, 0x845301e7e0d4c017, 0x148806f0029fffa6, 0xdd00a40037a04a60, 0xc103]))) (.branch (.leaf (certificateNat [0xd8cac010e8067e02, 0x9d00e580244015, 0xcb01dc802dd0596, 0x3c048846f809580, 0x2581])) (.leaf (certificateNat [0xf01938085402b71d, 0x80aec8e620ab0043, 0x43e011600674028a, 0x2dc0c96040f013a1, 0x5802])))))
def rootDataPart4 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x80112404e80b4c03, 0xa8c28ea134c035, 0xac039b803230c9c, 0xccc4a5e22b110a60, 0xa609])) (.leaf (certificateNat [0x480b9ffdf002b0ff, 0x80be3fdf00295024, 0x92c1174042a0113, 0xa804f60eba02150, 0x2701]))) (.leaf (certificateNat [0x9ffeb015f008b003, 0x253008e80234014, 0xfeb01d600d6e054b, 0xac008e80234018bf, 0x9881]))) (.branch (.branch (.leaf (certificateNat [0x7a55349298473f22, 0x25300df00474012, 0x1b6408e8027f4fd6, 0xaed57580b4c04580, 0x3a00])) (.leaf (certificateNat [0x600ac02606114c01, 0x753005f019330ba, 0x9540456534d0fa6, 0xac0169806b002100, 0xa600]))) (.leaf (certificateNat [0x23cd3014e8082801, 0x8253008e80211012, 0x453008e8027d0527, 0x1d42e98027409818, 0x9186])))) (.branch (.branch (.branch (.leaf (certificateNat [0x800c8045a003170f, 0xd30056028b1025, 0xccc665e30b1175a, 0x1e408f0034c1bba0, 0xa68f])) (.leaf (certificateNat [0x9842d0069802b005, 0x861e006981574019, 0x66b00b00024529a6, 0xc80044002c0014b9, 0x9001]))) (.leaf (certificateNat [0x280d30327e174c01, 0x9280563ff4d0e1, 0xfeb016d003920308, 0x1f40d60027c0173f, 0x5082]))) (.branch (.branch (.leaf (certificateNat [0xa01c3808b4030801, 0x3ce819ca0ab0043, 0x62c02e42147409a6, 0xc5fff581d8e0d728, 0x1400])) (.leaf (certificateNat [0x5933e0056048b804, 0x81a18041e02f8277, 0x92c182002860113, 0xb081202070002270, 0x3d85]))) (.leaf (certificateNat [0xc08e044270052c01, 0x809131698278c127, 0x2bf4109606270207, 0x4b80d6004b5013a0, 0x7c02])))))
def rootDataPart5 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x601be0096003151f, 0x9d095a0031723a, 0x51d4a69806f80258, 0x2c0b64658df2b519, 0x7c17])) (.leaf (certificateNat [0x382ac4129804f801, 0xbe0225e0ea0017, 0xa286e98173b0aa6, 0x1d00d600300013c8, 0x7c02]))) (.leaf (certificateNat [0xf845301160067402, 0x819d008880220097, 0x853019f00ab0046e, 0x15c4ee8023711108, 0x2d8a]))) (.branch (.branch (.leaf (certificateNat [0x20108004b40286ff, 0xc301a980874032, 0x8cc11f004440110, 0xbe004880ec306620, 0x2284])) (.leaf (certificateNat [0xbfc1a98027904, 0x5cfc2a9802f8088, 0xac5c69a1ab501a6, 0x6b01324064a02130, 0x73bb]))) (.leaf (certificateNat [0x8021d00c88045a01, 0x49102218022a065, 0x6ac008e803180a69, 0xbe041601ea20e8c8, 0x33b2])))) (.branch (.branch (.branch (.leaf (certificateNat [0x110b7c8298047401, 0x21d005400459019, 0x4ac01ce802dc0551, 0xd300df0047901581, 0x5896])) (.leaf (certificateNat [0xe01ad408fc02453a, 0x3cb005440b4c017, 0x5b90054002e50858, 0x99d23581adc01c70, 0xbd00]))) (.leaf (certificateNat [0x8833e014e808d801, 0x1544061fb98001c, 0xdd014e809740122, 0x5d4269806b0023a0, 0x5805]))) (.branch (.leaf (certificateNat [0x480d30d69802f833, 0x809f8e890034d372, 0x92411b0022b0213, 0xbe00888030002270, 0x8102])) (.leaf (certificateNat [0xc014500648026713, 0xa50059a3180046, 0xc5475600896033a, 0x630062e414c02580, 0x3a11])))))
def rootDataPart6 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x28cd3019f00b3204, 0x1468052236b4012, 0xa4c829808f80358, 0xc5c925802d3228c0, 0x8c00])) (.leaf (certificateNat [0x80b480070802a313, 0x80cc4672002b1175, 0x89c04e8ed4c0290, 0x1380492088402140, 0x3f01]))) (.leaf (certificateNat [0x50253009f0036801, 0xdd41c98037501b, 0x63e02c9803770926, 0xbe3fc2003ac0da60, 0xa600]))) (.branch (.branch (.leaf (certificateNat [0x601ac008e8030c03, 0x53e02560116207a, 0xa2804ada1ac0ba6, 0x53011f0064402100, 0x4583])) (.leaf (certificateNat [0x600ac0322e174c03, 0xac29a981ef80ea, 0xa2405cf52b1a87c, 0x89c05f15aebac668, 0x5d00]))) (.leaf (certificateNat [0x600ad40c9e040f01, 0x9d01f18030305a, 0x6d302f18032709a6, 0xbf00cfc040e01228, 0xa600])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc0957005be20750f, 0x116404120244ff7, 0x3d3015f008b00351, 0xd300df004b001078, 0x985])) (.leaf (certificateNat [0x6a013004f60b0001, 0x9e80c50020e01a, 0x82004f2025bff14, 0x938169806b0023a0, 0xa600]))) (.leaf (certificateNat [0xa029e41298040801, 0x24800e400220012, 0x12d0075817800aa6, 0xac008e80220012ab, 0x7c01]))) (.branch (.branch (.leaf (certificateNat [0xd00b700d60024c01, 0x43781d600686023, 0xac3fdf014b00192, 0xd300e04047e01128, 0x1382])) (.leaf (certificateNat [0x3ffac7fdf002b0ff, 0x80a540d82027d017, 0x2b0c118206b7025a, 0x83c05f1feebff7c0, 0x2780]))) (.leaf (certificateNat [0x607be039cc1b4c03, 0x8182006a002dfffa, 0xfd3008ca0323ffa8, 0xcb3fe9804fe01587, 0x977f])))))
def rootDataPart7 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1045300888027e05, 0x2250059a0444018, 0x9883df00cdd053a, 0xac010e8071a024b0, 0xa602])) (.leaf (certificateNat [0x9ca5300e9802b001, 0x253008e80294014, 0xc5e6f580cb0054b, 0xcc40d600474014a0, 0x4b02]))) (.leaf (certificateNat [0xe02d300d60047401, 0x49f8229804b0013, 0x6d300960029c0a5d, 0x96006ec1e58016d0, 0x5808]))) (.branch (.branch (.leaf (certificateNat [0x489420058e218c01, 0x822c00ce8045a018, 0x91066980cf80598, 0xac011ba0674027e8, 0x9602])) (.leaf (certificateNat [0xa00c995568034d03, 0x2ac011f004b0018, 0x1d3005f002b05b7c, 0x534196a034c049f8, 0x7231]))) (.leaf (certificateNat [0xa00b100f00028a01, 0x42c00658072c013, 0xda02d6004740186, 0x3e03d601cf802580, 0xc608])))) (.branch (.branch (.branch (.leaf (certificateNat [0x680d3025f0072102, 0x81134053fff4d0b0, 0xfd300547feb00132, 0xac004ca044d016df, 0x6fff])) (.leaf (certificateNat [0xa80a8d2b2210f807, 0x2ac005980628015, 0x4c8007080eb00667, 0x83c0560aa28017c0, 0x2600]))) (.leaf (certificateNat [0xc8292c12a8022702, 0xd37fd6e0e7b063, 0x92ffcf406780207, 0x2e005fe044b01270, 0x8182]))) (.branch (.leaf (certificateNat [0xc00c2005beae6501, 0x33e0162a090a037, 0x192c081e02f85ea6, 0xc0b089402f9623d8, 0x1580])) (.leaf (certificateNat [0x18bd301df00ce505, 0x80c8869b43338015, 0x2a8810e802a0022c, 0xbe008f202b020580, 0xa601])))))
def rootDataPart8 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa009102df008b003, 0x9d03e9806b0023, 0xa1d44e9806f80258, 0xc8c5db62d3801518, 0x6e00])) (.leaf (certificateNat [0xa80cc81698070202, 0x80d3025f00721028, 0x1164053fff4d0b06, 0x13405b7feb001328, 0x2c81]))) (.leaf (certificateNat [0x600e100546078c01, 0x4cc421600fec039, 0x913fe98178c0a7c, 0x9d4129804b0013a0, 0x5182]))) (.branch (.branch (.leaf (certificateNat [0x302d300df004b001, 0x111004400f4c011, 0x8c4329808f80358, 0x8cc429806f802580, 0x8600])) (.leaf (certificateNat [0x600a8804120244ff, 0x33e0169802b003a, 0x9f8089e020f08a6, 0x84004ac0b0304a60, 0x7c00]))) (.leaf (certificateNat [0x2012e404400eff06, 0x86d3015f008cd032, 0x8dd0046e1f140110, 0xb145298047401608, 0x848a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x39b2c4d69804f801, 0xcbce5400488017, 0x10a805f079333b44, 0xd310588033b3fa60, 0x1280])) (.leaf (certificateNat [0x8011d00410024901, 0x3ce004fe0b4c035, 0x9d02a0612740181, 0xa8c38ea1b4c02580, 0x6600]))) (.leaf (certificateNat [0xc07220065e18eb0b, 0xcec45f2214c017, 0xb340547ff4c1362, 0x4005f008b003140, 0x9c03]))) (.branch (.branch (.leaf (certificateNat [0xa035301160067402, 0x53e007001180013, 0xa4ffd6803ac0b7c, 0xa581298047401140, 0xb702])) (.leaf (certificateNat [0xa80c081298049101, 0x84d30229806f8028, 0x121404fc02270ba6, 0xbe409f002b804a60, 0x8103]))) (.leaf (certificateNat [0x200a8c44ea214c04, 0x1be009fa02b013c, 0xcc4672002b117a6, 0x53011f0071602850, 0x998f])))))
def rootDataPart9 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2008800577ff4c01, 0x2ac010e80715022, 0x515c25880233077c, 0x2c00e42047401608, 0x8487])) (.leaf (certificateNat [0x40089c06999dac07, 0x113804920884021, 0x50a004f61086035d, 0x9e8069bb428015b8, 0x19ff]))) (.leaf (certificateNat [0x99053009f002441d, 0x124fc8e9802f8216, 0x140804fe954d25a6, 0x4e00488098001ab0, 0x6683]))) (.branch (.branch (.leaf (certificateNat [0xc012c004882d7401, 0xa5c6c8a354c037, 0xc5c7da63ccf1d9c, 0x3e00560451802680, 0xa601])) (.leaf (certificateNat [0x80b7925b491ac04, 0x2d300d600420016, 0x4e30064e0f4c013a, 0x6b00a1202df53a60, 0x912b]))) (.leaf (certificateNat [0x8011d00422024436, 0xc0418fe0a4f045, 0x5ac004e812b0023a, 0xac439601aa30c3a8, 0x22a2])))) (.branch (.branch (.branch (.leaf (certificateNat [0x780917fc9402f95c, 0x1be009600212020, 0x1be00960022606a6, 0x9f830f616270aa60, 0x7c00])) (.leaf (certificateNat [0xe00b946e9802b019, 0x9028410fa06b0013, 0x12e4067445680199, 0x3c04884f4c256e8, 0x2781]))) (.leaf (certificateNat [0xc029d011b0024402, 0x84d300d600474016, 0x130f075816b00a6c, 0x480048804fd0163e, 0x3a02]))) (.branch (.leaf (certificateNat [0xa01c380914023113, 0x8d0cc66980ab0043, 0xf5300d600474012a, 0x9108420030b1f2b8, 0xa600])) (.leaf (certificateNat [0x20ed300e04044e01, 0x10cbc829802e51e7, 0x2ad4069846f80199, 0xc240576b4b401a69, 0x3a00])))))
def rootDataPart10 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa89d3004e8231b10, 0x1b7008980323143, 0x93ea69a334c1892, 0x1d00d22044401100, 0x7c02])) (.leaf (certificateNat [0xc011100634114c03, 0x8753004e8194c037, 0x937008c803230f3a, 0x8d4062cb54d13a60, 0x3a00]))) (.leaf (certificateNat [0x801b7408e8024c01, 0x42c0092402dc055, 0x109c0561fef8096f, 0xa005fe087b03258, 0x7c03]))) (.branch (.branch (.leaf (certificateNat [0xc012c004e8554c03, 0xa8cbcea5d4c037, 0xa16005b664c4019c, 0xac0ddb8045801919, 0x7c00])) (.leaf (certificateNat [0x60083804eb027a02, 0x9281698022603a, 0x1c840a2a033207a6, 0xa7e3a9a194c0b7c0, 0x2c80]))) (.leaf (certificateNat [0x58093804f7fe1001, 0x829d008880220022, 0x495c20e802550619, 0x1d0058a18740a220, 0x3a81])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa069100514172002, 0x88cc40d600501013, 0xac80070802a3123a, 0xcc4632002b116580, 0x9080])) (.leaf (certificateNat [0xa00b0415fe094c02, 0x851d00612114c023, 0x453035f018440b85, 0x2c00ce802d0018b9, 0x3a16]))) (.leaf (certificateNat [0xc115d00666412f1f, 0x80d309676494c017, 0x88504f0034d273c, 0x2c00ce8051a01480, 0xa602]))) (.branch (.branch (.leaf (certificateNat [0xb00a8fff58214c0f, 0x143805800738015, 0xb08229808f80358, 0xdd0070c16b00a9c0, 0x7c06])) (.leaf (certificateNat [0x48c5302df0152401, 0x253009f00220018, 0x43e01cb60d4c012d, 0x8800822030b21a60, 0x2d01]))) (.leaf (certificateNat [0x6013f8056012ff08, 0x789805f01b2e0ca, 0x1d48081c0275ffa6, 0xcc819f0050901980, 0xae00])))))
def rootDataPart11 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xc02be0056006b702, 0x14c804eaa8f9067, 0xb6d64ca029f57a6, 0xac00a2a02df5b328, 0x7c01])) (.leaf (certificateNat [0x6022c00ce8048a01, 0x11d004881d0b0da, 0x9d04f0002671158, 0x53011f006b0025a8, 0x3a8c]))) (.leaf (certificateNat [0x7845300960024d05, 0xc0c2e70027f092, 0x1be0096002740dc6, 0xac04e7002a311a60, 0x7c00]))) (.branch (.branch (.leaf (certificateNat [0xc010d004c618b002, 0x9d0446802930f8, 0xb2c0554628751358, 0xb180914030bff588, 0x5801])) (.leaf (certificateNat [0x39b53442981f4c01, 0x8800e700211014, 0x1cb009c80362059c, 0x6382e98033809c00, 0xa606]))) (.leaf (certificateNat [0x500b74826002751e, 0x2b98116006da028, 0x4d7005be4f4c067c, 0xcb0b29802b02a919, 0x9716])))) (.branch (.branch (.branch (.leaf (certificateNat [0x60340815f002b803, 0x1c080854024b08a, 0x19f8085402b70ca6, 0xbac49f002b0105c0, 0x7c09])) (.leaf (certificateNat [0xc80a28aa980d2205, 0x8292404880674013, 0x1930041e02743022, 0xe400898027b04258, 0x3f83]))) (.leaf (certificateNat [0x8ffad0069a16b501, 0x26000724040e015, 0xf9e0052802e7ffd6, 0xccffe5fffac0175f, 0xa880]))) (.branch (.leaf (certificateNat [0x39cd301d600ca001, 0xc980dc80274013, 0x42c01d38069c018a, 0x3942df004b001720, 0xa606])) (.leaf (certificateNat [0x82053015f008b003, 0x2225405ce84f8015, 0xbe51cf6044b017c, 0x2c004240245d9250, 0xa601])))))
def rootDataPart12 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x388d3011f006b002, 0x910521626c3124, 0xcd3011f006b00251, 0xb3c727002971a228, 0x698e])) (.leaf (certificateNat [0x687d303ae803330c, 0x81d300488027e11a, 0xc5341a980b170422, 0x99c0ce8024401810, 0xc000]))) (.leaf (certificateNat [0x88753009f002b00b, 0xcbc451002e70f5, 0xbe056e803331344, 0x5306588033b17a60, 0xa68d]))) (.branch (.branch (.leaf (certificateNat [0xa009103560047401, 0x8960004ce20b0023, 0x12c004e8298c014b, 0x48c65463075177c0, 0x580d])) (.leaf (certificateNat [0x604d3005f00f4c01, 0xa39880454027b44a, 0x9d00e9802c1013f, 0xadd3a980c9d05a60, 0x1500]))) (.leaf (certificateNat [0x40098e63581ab00c, 0x2d300ce80444011, 0xc6020880f0c0115, 0xdb83232174c023a0, 0x5806])))) (.branch (.branch (.branch (.leaf (certificateNat [0x60937008b003230f, 0x8091004b7ff4d13a, 0x91416980674023c, 0xac00a340291075a0, 0xa601])) (.leaf (certificateNat [0x780ac10d62060f01, 0x812d0069806ff020, 0xac52d68034d065a, 0x2d00758078001c90, 0x97a8]))) (.leaf (certificateNat [0xc81be00570033bff, 0x80d33fe7ffedd045, 0x9ec0457ff4dff06, 0x4880caa042001aa0, 0xa602]))) (.branch (.branch (.leaf (certificateNat [0x60083404e9ff4c09, 0x11f8044a081303a, 0x33e015600810012b, 0xa0049618270ba60, 0x2787])) (.leaf (certificateNat [0x480cc8369a0b4c04, 0xc5412980420018, 0x4d3006420f4c0222, 0x340698304a017c0, 0x1381]))) (.leaf (certificateNat [0xa880ea0040e01, 0x42c01f1802de05c, 0x11e404cfd18c097c, 0xb6006480980013a0, 0x3a00])))))
def rootDataPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x60339014e8089103, 0x81cb0048802bb13a, 0x39d01a2a0a940166, 0x91075f0132c086e8, 0x480])) (.leaf (certificateNat [0xa00c300e3002b501, 0xd881e9806b0023, 0x65302df014b009c0, 0x9d0048802c43dd60, 0x7c00]))) (.leaf (certificateNat [0xa809d09d2e4d8001, 0x2ba4116006b8015, 0x84c004ea5d4c067c, 0x48ccd6002dd31519, 0x581a]))) (.branch (.branch (.leaf (certificateNat [0xb91c600868026320, 0x93d3004e84a34018, 0x1b7008b00323283a, 0xa1ffe9a5b4c2c920, 0x4500])) (.leaf (certificateNat [0xdc53e6269802f887, 0x8130405b804c5019, 0x9e40699213f8f66, 0x9e404cfff4d935d0, 0x400]))) (.leaf (certificateNat [0x4009ec149e082801, 0xbeac42560107f071, 0x22e80c20024a013a, 0xa8e11f00ccc01750, 0x6000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x281ce004f60267ff, 0x23e00d60050e014, 0x5b4c2a70028708a6, 0xd3004e81b18018b8, 0x9307])) (.leaf (certificateNat [0x6009d1729810b001, 0x994089a029d5ea, 0xd70064ec6e50258, 0xe3016d2095e03100, 0x7c00]))) (.leaf (certificateNat [0xa00a5fe7580245f7, 0x2ad412980408015, 0xfeb022700f7401c3, 0x2005f802d3ff67f, 0xa601]))) (.branch (.leaf (certificateNat [0x28ed300df0044901, 0x10d3005f03f171e2, 0xae17a9a467901a6, 0x4080dc8027e01138, 0x3a02])) (.leaf (certificateNat [0x248530d49402f833, 0x1ac009440209012, 0x19880894021305a6, 0x89c2e980ab004660, 0x1500])))))
def rootDataPart14 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x93804f7c0b401, 0x31d0108806c5021, 0x51d005a210740122, 0x91004ffd8750b3a0, 0x3c80])) (.leaf (certificateNat [0x68d1e40698317401, 0x1ae80892027591a, 0xe081a7004d80175, 0x6b029f012e802440, 0x51ce]))) (.leaf (certificateNat [0x800910098e020801, 0x83a4c1a9806f8025, 0x13e0056013170867, 0xbac39ce1ab10ca60, 0x9787]))) (.branch (.branch (.leaf (certificateNat [0xc012c004c2314c04, 0x8f0d00526394c037, 0x9d0846803171f67, 0xa8c969806f802580, 0x9c00])) (.leaf (certificateNat [0x684d30227e0f4c01, 0x808983758020f0ba, 0x2ccc129802b00281, 0x53422980f4c017c0, 0x138b]))) (.leaf (certificateNat [0x880c9c9298027422, 0x2be00718076902a, 0xadffe9857ac06c7, 0x1100440044b01270, 0x3a01])))) (.branch (.branch (.branch (.leaf (certificateNat [0x88093c7a98073202, 0x91d3011f00674024, 0x11d004fe4a2a013d, 0xa8056e534c034e8, 0x3f01])) (.leaf (certificateNat [0x182bfc1298027902, 0x4d3004e80f80018, 0xad0048a434d0aa6, 0xeb01560097603a60, 0x4893]))) (.leaf (certificateNat [0xa0c4c40d60047401, 0x8e5300df004b0013, 0xce0096802a31d3a, 0x160064644db21620, 0x6e01]))) (.branch (.branch (.leaf (certificateNat [0xe00b9fff58076801, 0xffeb005d7fea1023, 0xccffd42047c0197, 0xbe008b4035c02a90, 0xa601])) (.leaf (certificateNat [0x58092c558c02860a, 0x813040574064f021, 0x8a804f638bb0666, 0x9fc041c02f9ff310, 0xaa00]))) (.leaf (certificateNat [0x607ccc3a5e1ab10c, 0x808ac4e9a224901a, 0x2d300d600474012a, 0xd300d6004a201220, 0x2284])))))
def rootDataPart15 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xe00c8c9e7002a325, 0x96530089202b0296, 0xd30be665d2f2d58, 0x8440467ff4d31248, 0x3a00])) (.leaf (certificateNat [0xd87d3005f01a9401, 0x80a8ede9822d0019, 0xbe011600628015a, 0xd3022720f3806140, 0xd604]))) (.leaf (certificateNat [0x9ffeb011f006f801, 0x19d008880228014, 0x42c01d2c0c2905a6, 0x1d005800297ffd60, 0x5801]))) (.branch (.branch (.leaf (certificateNat [0x6012c005ba60a32f, 0x1b4b0d56068df33a, 0x11d004520244ff7c, 0x9404e80b4c03580, 0x2481])) (.leaf (certificateNat [0x700d35d56e10b507, 0xffad811680626020, 0xad4052ffedd0149, 0x9fc129804b001040, 0x8102]))) (.leaf (certificateNat [0x608e3843181f7401, 0x96804aec9ac12a, 0x11d006d0090c03ba, 0x96db698107407a60, 0x3c80])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3ffac7fdf002b0ff, 0xffbe0052a047d017, 0x1c00041e02f8ff75, 0x4000d74042a01138, 0x8082])) (.leaf (certificateNat [0xa0082005fa02c7ff, 0x938169806b0023, 0x9d024fe104f07a6, 0x28c34ea194c02580, 0x5807]))) (.leaf (certificateNat [0x6009105ee8030f15, 0xe46009a0031719a, 0x5307e463d4c013a, 0x1d0056e030022a69, 0xa601]))) (.branch (.leaf (certificateNat [0xa01a2808b402c112, 0xc2462980ab0043, 0xec2c726206b0023a, 0x99c8160047401220, 0xc000])) (.leaf (certificateNat [0x6023e00d60050e01, 0x4c5c2270028706a, 0xc50064c174c013a, 0xbe0156008f802580, 0x5808])))))
def rootDataPart16 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x600ac041461e750e, 0x8b53051f0273312a, 0x1ac00888024e0107, 0x11006040d4c047c0, 0x3a01])) (.leaf (certificateNat [0xf010a8056e154c03, 0x80be03df002b00d3, 0xbe44cf6064b0207, 0x89804ebfe7a02250, 0x2700]))) (.leaf (certificateNat [0x102d3008e8036002, 0xb0fff580eb006b, 0x12280617feb00245, 0xc3ffdf008b003630, 0x3a00]))) (.branch (.branch (.leaf (certificateNat [0x78cb9c61622f4c02, 0x8ed3005f037331a9, 0x8ac869a3f4c1e9d, 0x938975806f802580, 0x400])) (.leaf (certificateNat [0x6032c4169802b003, 0x192c081e027434a, 0x1da006640275387c, 0x88006b802df3ca60, 0x7c1f]))) (.leaf (certificateNat [0x79391499f0024424, 0x80be0a9a00494016, 0xc0941f25a2b0209, 0xbf412980474015a8, 0x3a00])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc02ac011ba067402, 0x998a61e514c067, 0x12c004e8594c0258, 0x4e00546614c037c0, 0x5819])) (.leaf (certificateNat [0xc02be006d0062801, 0xf4530085402f8e57, 0x23140df002c4019d, 0xd37bc4a034ced6e8, 0x1bff]))) (.leaf (certificateNat [0xdffe442df014b009, 0x92804e9feb0018, 0xac0169806f80258, 0xb9c2562114c027c0, 0x4400]))) (.branch (.branch (.leaf (certificateNat [0xc03b481a9808f803, 0x5d300d600474018, 0x7be039601aa20cb7, 0xa1004cfffac10a60, 0x8700])) (.leaf (certificateNat [0x780ac04c1c027503, 0x11f0044e067c010, 0x1930041c02b11980, 0x83c04e9fe4c01130, 0x3f00]))) (.leaf (certificateNat [0xa008800613207408, 0x2be0126206b0023, 0x516c2698025a07a6, 0xcc4096002740b458, 0x7c01])))))
def rootDataPart17 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x881ac008e8024407, 0x9d0352e18670b9, 0xa8c44ea21310258, 0x640056228b013c20, 0x988b])) (.leaf (certificateNat [0x900ac6fe9a187901, 0xcbf0f58077401c, 0xda006678ca1023e, 0x5d416d4094c02330, 0xa603]))) (.leaf (certificateNat [0x885300df0044401, 0x8a5d009b00237111, 0xc5300df004740142, 0xc3c6e16352c01638, 0xc000]))) (.branch (.branch (.leaf (certificateNat [0x950046e0d4c04, 0x143804aa1580039, 0x853015f008b0033a, 0x480058e24d801458, 0x878a])) (.leaf (certificateNat [0x209ac0064c234c01, 0xbcbc5a9802e5147, 0xdd306a7e334c017c, 0xb34098202a343a68, 0x9c01]))) (.leaf (certificateNat [0x200c34a08a244901, 0xc5411600474012, 0x4ac004e80ef80258, 0xac0331802a30a3a8, 0x5886])))) (.branch (.branch (.branch (.leaf (certificateNat [0x602be01160071502, 0xa9ac549f002b050a, 0xbe159d6aa890173, 0xc000496070001138, 0x3d82])) (.leaf (certificateNat [0xa00c082cfe144f09, 0xad404e81d030d3, 0xb941560084c0214, 0x1d45e98113a07440, 0x518c]))) (.leaf (certificateNat [0x70961005cc20740f, 0xb53055f02982139, 0x1d3004b00287afd6, 0xa2ed7580b7401b10, 0x5a80]))) (.branch (.leaf (certificateNat [0xc02ac010e8070202, 0x8512c244e114c067, 0x88036e803030b7f, 0xac010e8069602220, 0xa602])) (.leaf (certificateNat [0x286d301e640ce505, 0xa44427004b4012, 0xa4c529806b0028d, 0xd3004e82f17169c0, 0x580c])))))
def rootDataPart18 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x201080049c024b8f, 0xc081a980874032, 0x5d3011f006440210, 0x99c3a98047401220, 0xc000])) (.leaf (certificateNat [0x78a2c44e9802b011, 0x80d305e662c94019, 0x8d405248d4d1924, 0x11004cc094c023a0, 0x3a01]))) (.leaf (certificateNat [0xc0a13006e8038611, 0xae006702c10017, 0xe5306d7003391958, 0x9d0049802dbffd60, 0x91ff]))) (.branch (.branch (.leaf (certificateNat [0xc0737c35b618750b, 0x1080061c3cf90f7, 0x32c015ba08740322, 0x1d004884d4c077c0, 0x5801])) (.leaf (certificateNat [0x6024080df002b801, 0xac03d7002b70da, 0x103c05f024eb117c, 0xbe45e00027b03258, 0x2500]))) (.leaf (certificateNat [0x2023700ce8024c01, 0x81c00044e034cca9, 0x9ec1aa804280125, 0x8400494034dd2140, 0x3d01])))) (.branch (.branch (.branch (.leaf (certificateNat [0x70ce300ab8032716, 0x80b0ffe983695019, 0x968116004740108, 0xcc41160067402220, 0x8a00])) (.leaf (certificateNat [0x200c2c18ae0a4b04, 0xc5c2a980244086, 0x7c8c3a9802740c68, 0xbf4061c354d10a60, 0x3a00]))) (.leaf (certificateNat [0x8009d045a003170f, 0xa7c569806f8025, 0xac0664630db17bc, 0xb9c7562394c027c0, 0x4a00]))) (.branch (.branch (.leaf (certificateNat [0xd0109404ebff4d2f, 0x34e0099802ea035, 0x5450066410880197, 0x4c00dd0048801c10, 0x7c07])) (.leaf (certificateNat [0xd8393c1a98024e04, 0x86128069812f8085, 0x25a0049c0408017f, 0xd00850036905808, 0xba84]))) (.leaf (certificateNat [0x83e3005600b8c03, 0x5d4005f012a001c, 0x89c081e0274ffc6, 0xad418960b2c015c0, 0xa600])))))
def rootDataPart19 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x802450064c047401, 0x43e01dca0ce4055, 0xa50059e909347a6, 0x9d135600896033a0, 0x2580])) (.leaf (certificateNat [0x8835300560087402, 0x345302510032f075, 0x1ac008e802fd0187, 0x15c1dfe0d4c047c0, 0x6084]))) (.leaf (certificateNat [0x7da3e01d600cc605, 0xda40f180244018, 0xe6301df00cb00514, 0xac008e8021101225, 0xa601]))) (.branch (.branch (.leaf (certificateNat [0x600c9c2e98027409, 0x9680615ff4c0dc, 0x32c010e806440210, 0x9102488042001450, 0x3a00])) (.leaf (certificateNat [0xa1497581efc01, 0x2d300df004b0011, 0x4c3c216004740187, 0xd300560165801918, 0x7c06]))) (.leaf (certificateNat [0x601540048a1f4c08, 0x1b600648026712c, 0x9d06318031716c0, 0xbe0125c06b0025a8, 0xa602])))) (.branch (.branch (.branch (.leaf (certificateNat [0x580a500d60022901, 0x42581ce80657022, 0x62c02cea04740168, 0xa8044e0274ff588, 0x3f01])) (.leaf (certificateNat [0x4809686a980d1605, 0x8292c11600474012, 0x4ac020e80e44062b, 0xc800e2c051401988, 0x3a00]))) (.leaf (certificateNat [0x1ffb6fff5812e801, 0x80ac3fdf004de019, 0xbfc120002270207, 0xcfc229802f806800, 0xa604]))) (.branch (.leaf (certificateNat [0xa032ec156e084f03, 0x8536c24ea10f8013, 0x8be435f01914016f, 0x3900544047e01229, 0x9102])) (.leaf (certificateNat [0xa983e41df00cf801, 0x24c80c94040e013, 0xb6cdcca029f35a6, 0x3f405be7465022c8, 0x8a81])))))
def rootDataPart20 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x8ad469a2a4901, 0x23e00d600444011, 0x1be00960023106a6, 0x954321802330aa60, 0x3a00])) (.leaf (certificateNat [0xff928084c02f9ff, 0x1d300464024e011, 0x3b40062e0b4c0122, 0xac02a46134c013a0, 0xa600]))) (.leaf (certificateNat [0xc042c01da40c9605, 0x8109c04e9ff91097, 0x30a004f6084c0125, 0x3fc245002b7073f8, 0x8185]))) (.branch (.branch (.leaf (certificateNat [0x702b941160072102, 0x8200604b9ac06c, 0x1110044008740222, 0x15c25f008b0033a0, 0x6085])) (.leaf (certificateNat [0x599d30265e10b107, 0x253008c4022a012, 0x93cea9a0d4c0599, 0xd300522074c01428, 0x3a02]))) (.leaf (certificateNat [0x6885303db8045801, 0x11d0042002458aa, 0x3d3008e802b804a6, 0xdd828b0029e08ab0, 0x2c00])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa0084404affe7801, 0x111004b4094c023, 0x1110061c114c033a, 0x53004e8194c037c0, 0x3a87])) (.leaf (certificateNat [0xa00e181ee80d4c04, 0x9c1e00758153809b, 0x22c0093c02d0018b, 0xc80fdf00cd801690, 0x5800]))) (.leaf (certificateNat [0xe00cbfff5802ebff, 0xffa8410fa06b0013, 0xda40df0035c0199, 0xd3005f1fef805140, 0x7cff]))) (.branch (.branch (.leaf (certificateNat [0x902a581160047401, 0xffe4421f00eb0066, 0x19d008b4035c018d, 0x5d41ce80d4c04580, 0x5804])) (.leaf (certificateNat [0xc80928084c02f933, 0x83804ebfe7a045, 0x2d301204074c0127, 0xd30049c022607a68, 0x8101]))) (.leaf (certificateNat [0x186cc004ea174c05, 0x88ac00a1202dd0e5, 0xad3009fc02b01291, 0x53061f02f2e16960, 0x22ef])))))
def rootDataPart21 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x10084c0441ff4c2f, 0x29d010e802cc023, 0x11100456114c0658, 0x910049e194c03580, 0x7200])) (.leaf (certificateNat [0x6011d004aa0f4c05, 0x86d3008e802850aa, 0x8d3009f002440e85, 0x5345298274c017c0, 0x4598]))) (.leaf (certificateNat [0x28c63005162d8001, 0x11d006123474016, 0x53015f009310358, 0x2c008e8024421859, 0x3392]))) (.branch (.branch (.leaf (certificateNat [0xc06b40092802cf0a, 0x81080061c2af90e7, 0x3340059a08440360, 0x1d004883b4c077c0, 0xa601])) (.leaf (certificateNat [0x8812140540048901, 0x80cbdf75802eb7b4, 0x1244090a02a00244, 0x5a40eba05500199c, 0x7c02]))) (.leaf (certificateNat [0x400a4da1f0047401, 0x2a5810e80444011, 0xb6408e802976e58, 0x9c04e8e6b004260, 0x2581])))) (.branch (.branch (.branch (.leaf (certificateNat [0x798bacc14002e72e, 0x1ad40066666a0019, 0xcece1f26f4c017c, 0x9e40698773f3a6e0, 0xa69e])) (.leaf (certificateNat [0x802b600db0036801, 0x84d300960032c065, 0xc68059aa7ac0a96, 0xb94169802b0033a0, 0x5000]))) (.leaf (certificateNat [0x6008380489d14c0b, 0x348c1698024903a, 0x55d00666114c0158, 0x530367e194c017c0, 0xa687]))) (.branch (.leaf (certificateNat [0x186bfc32980e7406, 0x111004401f80018, 0x116804aa263312a6, 0xc2c6298087403870, 0x220c])) (.leaf (certificateNat [0x6023e00e5c04b501, 0x80b74a660027527a, 0x2be011cc06da028a, 0x4b0c64660df2fa60, 0x9719])))))
def rootDataPart22 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x700ac0a298027426, 0x16cbcb2980702022, 0xbe0c1f004b00199, 0xad40698673f32a60, 0xa69a])) (.leaf (certificateNat [0x4009ec269808b003, 0x873fc35b0027f0b1, 0x11e4056021740181, 0x220065e28b113a60, 0x998b]))) (.leaf (certificateNat [0xe81be00570033bff, 0x92c084e034cff6, 0xadc1850027b0426, 0x84004f4034dff140, 0x13ff]))) (.branch (.branch (.leaf (certificateNat [0xc38258e113801, 0x2b7410e80644021, 0x953021f00ee90658, 0xac008e8024413878, 0x7c01])) (.leaf (certificateNat [0x1ae8089c024b03, 0xbe6d89c027b078, 0x838048bfe4a0213, 0xccc129802b002818, 0x7c02]))) (.leaf (certificateNat [0x6042c01e5802a205, 0xde808f2026716d, 0x3ac019b006d801b4, 0xcb42a9804b001960, 0xd605])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc022c00cc4044a01, 0x10a8044e234c057, 0xbd3015f008b0033f, 0x92c6a9804b001158, 0x1500])) (.leaf (certificateNat [0x1851d00604104f07, 0x87530096002740b8, 0xac0449803230f3a, 0x9105a9a294c13a60, 0x780]))) (.leaf (certificateNat [0x28443005160d4c04, 0x22c00ce8050e016, 0x82c008e8030e0da6, 0x3384e98029211878, 0x8b0a]))) (.branch (.branch (.leaf (certificateNat [0xd84c000850024b06, 0x6c00085002ff0a3, 0xd30427e1f4c017c, 0xac7fe9a264902128, 0xc900])) (.leaf (certificateNat [0xd82b34084c02ba02, 0x89c24200256065, 0xae812a8022b0215, 0xc0022a802bb06608, 0x8084]))) (.leaf (certificateNat [0x7fd33fc1c02f8ff, 0x112404e80213011, 0xa8c18ea0b4c0358, 0xac029b80323089c0, 0xa600])))))
def rootDataPart23 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa01c6808cc029215, 0x1198062c354c043, 0x4c415600874034b, 0x5300d600449013a1, 0x3a92])) (.leaf (certificateNat [0x884be021600ed206, 0x12c0041c0274a5c, 0x13e005600b4c037c, 0xa5005ce12b108a60, 0x9785]))) (.leaf (certificateNat [0x800987cf5826f812, 0x82ac4129804f8015, 0xbe0225e0e7c0173, 0x99ffe98173b0aa60, 0xc000]))) (.branch (.branch (.leaf (certificateNat [0x601540048a40f806, 0x1b600648026723c, 0x9d0a718029727c0, 0x9d4b5f006b0025a8, 0x9800])) (.leaf (certificateNat [0xe80cbd969802e563, 0x1d30056c02f8673, 0x103c0698d93f6ba6, 0x12c1670035401138, 0x3c83]))) (.leaf (certificateNat [0x4808dd456002c401, 0x2dd00488078c012, 0x24c40d60047401ba, 0xac0331803760aa60, 0x9886])))) (.branch (.branch (.branch (.leaf (certificateNat [0xc01168061204ff01, 0xc541e160d4c037, 0x6340062e154c027c, 0x9805f01d4c01580, 0xa608])) (.leaf (certificateNat [0x8ad9ec16a8024b03, 0x80e400c50020e015, 0x13f40662c32d0284, 0x48c16420917037f8, 0xa603]))) (.leaf (certificateNat [0xa0111004400d7401, 0x8cc2c42154c033, 0x9543e9802350d86, 0x43004ae254c023a0, 0x858a]))) (.branch (.leaf (certificateNat [0x700ad41096077401, 0x2ac010e8067e022, 0x1110044016ff0aa6, 0xd3015f008dd033a0, 0x2b88])) (.leaf (certificateNat [0x793a8005ce4ab124, 0x15d40066652a0019, 0x7b7006765b4c017c, 0x99ffe9a627901a61, 0x4280])))))
def rootDataPart24 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x88e53009f002b019, 0x104cc7e5e3ce71d5, 0x25308e76454c017c, 0x46804c402133ba69, 0x5801])) (.leaf (certificateNat [0x480b7ffd60026503, 0x82d300df0045a018, 0x4d3009f003150685, 0xbe0329802b00a8b8, 0xa606]))) (.leaf (certificateNat [0xc00c8c2188033801, 0x86d30056016dc022, 0x8ccc4110032f0e58, 0x34804c7ff4d12a60, 0xb701]))) (.branch (.branch (.leaf (certificateNat [0xb8ad300488270b12, 0x9d0623004d0018, 0xed30056037231aa6, 0xbe082e8056801998, 0xa600])) (.leaf (certificateNat [0x985d300560134c03, 0x7cfc3a9802f80c9, 0x8a8044e334d10a6, 0xac169806f802580, 0x3f03]))) (.leaf (certificateNat [0x58cd300e42047401, 0xeb40059a36441a8, 0xb100616df4c1e7c, 0x110061ee6b0033a0, 0xb481])))) (.branch (.branch (.branch (.leaf (certificateNat [0x480910046fff4d43, 0x2ac011600320022, 0x5600048a107801a6, 0x5d00e4002c0014b8, 0x9c02])) (.leaf (certificateNat [0x809b700646233802, 0xcbc59622b4c015, 0xe5346a983333183e, 0xc800e98024901220, 0x5800]))) (.leaf (certificateNat [0xfffeb02698113907, 0x80ac3ff5804b0016, 0x10a0049606b80113, 0xc00085002ff06800, 0x7c04]))) (.branch (.branch (.leaf (certificateNat [0xa5fff580eb006, 0x21d00e1c045a016, 0x4b6420e80f4c0558, 0xac0059fffac0a580, 0x69ff])) (.leaf (certificateNat [0x605d300df0050901, 0x80c080496314d0ca, 0x353015f007150284, 0x21404fc02b71fa68, 0x4881]))) (.leaf (certificateNat [0xd00c2ec69840f81f, 0xa2812e80568012, 0x9d02318078002ba, 0xe30056017750ac60, 0x9886])))))
def rootDataPart25 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x6023e00d60047401, 0x19d009fa024413a, 0x91466980af80458, 0xa5c770002671ba80, 0xc600])) (.leaf (certificateNat [0x6012d0058c021301, 0x3d300960030c046, 0x5be02ad0055001b1, 0x8803f581a2801a60, 0x5800]))) (.leaf (certificateNat [0xc053e0266410b007, 0xac6b0369819390b9, 0xe6b00d600556015d, 0xad40cfe044b01812, 0x3f00]))) (.branch (.branch (.leaf (certificateNat [0x59425005ce4cb125, 0x165d00666552f297, 0x84ecbdf25d4c017c, 0xd34ccf2034c319f9, 0x3c00])) (.leaf (certificateNat [0xa0198c08ae02a001, 0x4244090a02a2053, 0x62c02cea0474016e, 0x92c084e02b063588, 0x8000]))) (.leaf (certificateNat [0xf022c008e8021001, 0x11d006a80cba053, 0xb682cb0029e0958, 0x98d51f01cb00d2c0, 0x1400])))) (.branch (.branch (.branch (.leaf (certificateNat [0x108bfc416e1f4c02, 0x24980ce80491015, 0xcd301df00ce50572, 0x96405b4373801518, 0x6f0e])) (.leaf (certificateNat [0x600ad41454027903, 0x9d02718030307a, 0xc9c34b2029d0ba6, 0x224065c218c02b40, 0xa609]))) (.leaf (certificateNat [0x281ac008e8032005, 0x865301a740a94017, 0x825005ca1cb00d90, 0x1600617a9ac11c70, 0x6301]))) (.branch (.leaf (certificateNat [0x301be004f0029623, 0xc5ca6980b14019, 0xc8cb69802742b68, 0xcccc69802b02f6e0, 0xba00])) (.leaf (certificateNat [0xc80910169806b002, 0x2b7410e806fd025, 0x753021f00f2e0696, 0x2800640055001228, 0xc602])))))
def rootDataPart26 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa84c3004660f4c05, 0xa1432980474012, 0x8d3011f006b0023a, 0x9d008f2024412858, 0x5801])) (.leaf (certificateNat [0x200998166206b002, 0xcc411600674022, 0x7110052c1920028a, 0x4c40d600501013a0, 0x3a89]))) (.leaf (certificateNat [0x8ffd342698114c01, 0xffeb00ee80392015, 0xfa840d60027c0173, 0xa840d60027c0197f, 0x99ff]))) (.branch (.branch (.leaf (certificateNat [0x400b9ced62754c02, 0x204ccfd10032f3d4, 0x23100676854c017c, 0x2280467894d45a62, 0x6301])) (.leaf (certificateNat [0xdc9d300547229101, 0x80b7e59220259016, 0x1be008400309027e, 0x110062a0f0b06a60, 0x7c01]))) (.leaf (certificateNat [0x1891d408e802440f, 0x21d008880228013, 0xd1d065600c440515, 0x9fffdba3930013a8, 0x2200])))) (.branch (.branch (.branch (.leaf (certificateNat [0xe80910058fff4c02, 0x91415f00674027, 0xc542700026707a8, 0x9d0369806b0028d0, 0x7c00])) (.leaf (certificateNat [0xa985340e98050301, 0x23a009280382013, 0x19d004b0032335d6, 0x930041e034c396e0, 0x2581]))) (.leaf (certificateNat [0x9a56b021f00e7406, 0xc300db002c6011, 0x45d006c40d4c0258, 0x8dd5758154c097c0, 0x3c00]))) (.branch (.branch (.leaf (certificateNat [0x608d3042721f380e, 0x81b44049802dbffd, 0x1438061002dfff98, 0xeb019600b4c03580, 0x91ff])) (.leaf (certificateNat [0xc03dd41ae8056801, 0x13e0062a554c087, 0x83e009a003172da6, 0x9805f0654c01581, 0xa61a]))) (.leaf (certificateNat [0x600a8fff58134c08, 0x1be005fa02ddffd, 0x3bfc19600408017f, 0x2d8056012da08858, 0x7c01])))))
def rootDataPart27 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3b13e00560c14c04, 0x8109c05f0c895017, 0xf92805f2d07b0325, 0xac00888024e0110f, 0xa601])) (.leaf (certificateNat [0x400b746e28033001, 0x1048c7d6006b0018, 0x65308df0454c0158, 0x3e00d6005510187c, 0x3348]))) (.leaf (certificateNat [0x400b9c5d622d4c02, 0xe4cc6d10032f194, 0x31006763d4c017c, 0x9177e9a442501a61, 0x800]))) (.branch (.branch (.leaf (certificateNat [0x200880061dfef804, 0x2b7410e8072c012, 0x8dc25f00f2c0658, 0x60004b6198c02ba0, 0x4587])) (.leaf (certificateNat [0xd013f405a689ac0d, 0xc5d2758098c01b, 0x2ac011600474018c, 0xd3004e8a04c017c0, 0x5a80]))) (.leaf (certificateNat [0x400884c6985ef82e, 0x822c00ce8046601b, 0x4e3004e80f4c0598, 0x530331817310a580, 0x199f])))) (.branch (.branch (.branch (.leaf (certificateNat [0x582400044e040f01, 0xbe468f60d00012, 0x89804ebfe7a0225, 0xcc81698070202270, 0x8a80])) (.leaf (certificateNat [0x805ac00a12030108, 0x80cc43b2002b10c5, 0x83804ea834c0284, 0x36005d408ba03140, 0xc201]))) (.leaf (certificateNat [0x601be008e8037402, 0x4be022ec0f7506a, 0xfd3005f1ffac0aa6, 0xd33fe7fff3bff7cf, 0x780]))) (.branch (.leaf (certificateNat [0xb019d0052802cf46, 0x8103c04e896b0044, 0x8be415f008b70325, 0xd300e280332013aa, 0x6daa])) (.leaf (certificateNat [0x601be00960022604, 0x9f828f6122708a, 0x7bfc396e1b4c027c, 0x4980ce8049101510, 0x7202])))))
def rootDataPart28 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xa10c6009a003171e, 0x92d300df004b0013, 0x4d3009f002a2264f, 0x3e0056057232a6d9, 0xa601])) (.leaf (certificateNat [0xb019d0052802cd05, 0x12d404e814b0044, 0x84c004ea1cf80397, 0x3e04e5c2523116e8, 0x3116]))) (.leaf (certificateNat [0x600ba809740275ff, 0x3b10067006d8026, 0x1220070412880197, 0xeb03a981af80c740, 0x51ff]))) (.branch (.branch (.leaf (certificateNat [0xa811d00606f0f81b, 0x3f53015f008b003b, 0x19100840025a0119, 0xbe019600a74044b0, 0xa603])) (.leaf (certificateNat [0x8029f81160046201, 0xc240576ab31065, 0x353011f006b00210, 0x3e00d600444018a8, 0xa602]))) (.leaf (certificateNat [0x600a1004cf4fac0e, 0x31d004f8038003a, 0xc5ec02002b401d6, 0xac010e8044401140, 0x8dda])))) (.branch (.branch (.branch (.leaf (certificateNat [0x60753004e819170b, 0xffad0069a20b501a, 0xa2ffcea04740143, 0x1d00d6a047901220, 0x4e82])) (.leaf (certificateNat [0xa00ccd4db0027d01, 0x2dd81298047401b, 0x103c0698b5ac06a6, 0x1fc0826027803258, 0x3c83]))) (.leaf (certificateNat [0x88491022e8035606, 0xadc37581628014, 0xae805fe20910222, 0xa005220844036c0, 0x3a03]))) (.branch (.branch (.leaf (certificateNat [0xf890a004f6209001, 0x8b0a0056e28cc013, 0xc0c65fe3114015d, 0xbe0089202b01bb40, 0xa601])) (.leaf (certificateNat [0x68f1ec16a8024b03, 0xff9e80c94042601a, 0x9940d0a024d014f, 0xa1c110a067b023c8, 0x5802]))) (.leaf (certificateNat [0x8052c01560069d02, 0xe00371802e50b5, 0x953011f006e50258, 0x3e05718038213c08, 0xc70b])))))
def rootDataPart29 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x58289c1198021302, 0x849ec209e0e4b061, 0x12c004e816bb0a5b, 0xb6c413e1e750e7c0, 0x6f88])) (.leaf (certificateNat [0x383be015b6087503, 0x22c00ce80479013, 0x43941df004b00172, 0xadc081e027410a60, 0x7c01]))) (.leaf (certificateNat [0x61c3e0ddd26d4c01, 0x1da40888030395a, 0xa20050f34f80458, 0x5801514094c023a0, 0x5803]))) (.branch (.branch (.leaf (certificateNat [0x102d3008e8036002, 0xb0bff580eb006b, 0x29d00c880420012d, 0x8d004c60e7401220, 0x3a04])) (.leaf (certificateNat [0xd82d300df004b001, 0x84ac008e80302065, 0x6c90064616df0a81, 0xd3005f01f4c01580, 0x9f88]))) (.leaf (certificateNat [0x400b34118406b001, 0x4684005f00eb0061, 0x92c0ea802270158, 0xac650f60d0002140, 0x2500])))) (.branch (.branch (.branch (.leaf (certificateNat [0x8023e00960031401, 0x13e005602af8055, 0xdd3005ca32e418a6, 0xd30096c02f81c978, 0x9f8f])) (.leaf (certificateNat [0xe80cb9b358118e07, 0x38be009840295023, 0x9d0042202c3ffa6, 0x420066206b002068, 0x9001]))) (.leaf (certificateNat [0x800c5fff580afd04, 0x2ac00d3c0474016, 0x11d006300ed80169, 0xbe0309802b00a580, 0x3a7f]))) (.branch (.leaf (certificateNat [0x2008ac22980cb005, 0x92c329806b0022, 0x2be0088803000227, 0xadc52980e7406810, 0x2700])) (.leaf (certificateNat [0x602be01160067e02, 0x19380854024b11a, 0x1244049e2d4c0499, 0x9ec6e9808f8033a0, 0x2700])))))
def rootDataPart30 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x702a7410e806b502, 0x853f0048a114c069, 0x1468059a192c0133, 0x280092802e503580, 0xa603])) (.leaf (certificateNat [0x601ac00a3402cc01, 0x42c01e7002ce05a, 0x64e02df0157401c3, 0x930064755ac0d9c8, 0x5800]))) (.leaf (certificateNat [0xd89be44a9802f810, 0xae804562d4c149, 0x2da0119807140160, 0x5a00ab80356079c0, 0xba05]))) (.branch (.branch (.leaf (certificateNat [0x6013e0056050df27, 0x9722005ce58b12ba, 0x94ccc510032f2f75, 0xcecd5f2694c017c1, 0x6200])) (.leaf (certificateNat [0x5009ec6758042a01, 0x9e404fc39ac021, 0xbe01698028503a6, 0xa8056e494c07a60, 0x7f93]))) (.leaf (certificateNat [0x6008cc1c420cb003, 0x11d004aa1435098, 0xa2c3e1802570d58, 0xac04ce82444116c0, 0x3f0a])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa80aecba6208b003, 0x19be011600674028, 0x92c0d70020f013a, 0xac01d7002b7055c0, 0x7c00])) (.leaf (certificateNat [0x600ac00ce8031a01, 0x17ac0062e5b4c05a, 0xd340d6a034c013a, 0x92c081e034c345a0, 0x5a81]))) (.leaf (certificateNat [0x89453009f002b025, 0x96280091002e7295, 0xbe0be665c880197, 0x3100676654c02150, 0xa61a]))) (.branch (.branch (.leaf (certificateNat [0x604be022ea0f5e06, 0xffd3005f1ffac0aa, 0xfb740970033bff7c, 0x894081a034cff9ff, 0x5d00])) (.leaf (certificateNat [0xc81c0004fe022604, 0x4a085]))) (.leaf (certificateNat [0x800c5c327002970a, 0x88d30096002740e6, 0xad3005442778014f, 0xac4629802b016918, 0x978c])))))
def rootDataPart31 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x353011f006b002, 0x55300df004b0011, 0x75300df004440145, 0x9100588210c01458, 0x3a00])) (.leaf (certificateNat [0x581930041e02b0c1, 0x393005fe0ab8012, 0x59240698134c017c, 0x8a0041c02b1cda68, 0xc901]))) (.leaf (certificateNat [0x803ad004e80b4c03, 0xffac0059fffac085, 0x1ac008e803080169, 0x9d01e980b3a04728, 0x7e00]))) (.branch (.branch (.leaf (certificateNat [0xa85d3015f008b003, 0x87b6c3a7002a30c3, 0x1124056022dc0191, 0xb9c59622b4c037c0, 0x978b])) (.leaf (certificateNat [0x600ac022060e7401, 0x9d0369817330aa, 0xe300aa203270fa6, 0xd3057580b8e047c0, 0x67ff]))) (.leaf (certificateNat [0x9d01300024402, 0x4d300960038006c, 0x6d30331c178c01c1, 0x910096a028b7bd60, 0xc600])))) (.branch (.branch (.branch (.leaf (certificateNat [0xd010a80496128605, 0xbe7fc54027b0c5, 0x8980413fe4a0213, 0x1d00604074c01270, 0x5801])) (.leaf (certificateNat [0x400ccc4562214c01, 0x8103c04882b4c13b, 0x33e004e808fd0325, 0x540048a3af8073a8, 0x5101]))) (.leaf (certificateNat [0x3c24084002bb04, 0x9100d76042b011, 0x4250059e0c45057c, 0x188044222f9097c0, 0x8b01]))) (.branch (.leaf (certificateNat [0xc01ac0096a027422, 0xcc004ea4f4c047, 0x1ac0061002dd2a8a, 0xd3005605f232e580, 0x7c18])) (.leaf (certificateNat [0x28ab90529804f801, 0xbe0625e2f4c017, 0xead408f2034c1aa6, 0xb3ffd27feb401a68, 0x1480])))))
def rootDataPart32 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1510900484210109, 0x3d81ed0dd06ec2a0, 0x9944a025111808c4, 0x3c89e84ec2771320, 0xc41580ac452a2961, 0xbe3601908c885862, 0x1c20e146])) (.leaf (certificateNat [0xbbb0a82ee428abae, 0x2a8bbd0a9aef02a4, 0xf282babc60aaaef8, 0x5f32f9942ca15e52, 0x826c0b6059d4cea6, 0x2ee98085ba30202e, 0x93baa02]))) (.branch (.leaf (certificateNat [0x6fb17f9be05fc6f7, 0x62270a1819bf0604, 0x5820480e3861c30, 0x89207821a8190852, 0x43098a0f423c82a0, 0x9285509fa12c26e8, 0xb221c02])) (.leaf 0x2dd96ec))) (.branch (.branch (.leaf (certificateNat [0x56e0a3950022450b, 0x3145830be95d82ea, 0x6b03385950c7161c, 0xf797a03705b10d99, 0x1d109983041e6080, 0x7263211898a84486, 0x12218f44])) (.leaf (certificateNat [0x400afc0c82b502d, 0x2e70460b7c1082db, 0x4be0a70530bec140, 0x41ca0e43f21f897c, 0x6981cc0e5912c89, 0xc13e09bc4de260d3, 0xa1050827]))) (.leaf (certificateNat [0xa0708c27dc22c9f5, 0x26ca1509a284c250, 0x8d82a8a330a528a4, 0xb6292c2cca450aba, 0x570b9a9482e2a500, 0xa5f0bf29742f0a, 0xc0a9803]))))
def rootDataPart33 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x39c1c70e3c710389, 0x7883c51dc0ee4736, 0xf3c7943cb1e40f24, 0xf08f887be3e01e70, 0xe81f30f9c7c43e31, 0xf23f91fa8fd87ce3, 0x8594107])) (.leaf (certificateNat [0xec4099bad0262eb2, 0x294ecb0a3bb20286, 0xb4029cecf0a6bb38, 0x69bb4c2a2ed20a7b, 0xfe0953ff4216fde7, 0x9501d09a401c256f, 0xab40a42]))) (.leaf (certificateNat [0x89f0c822702e687f, 0x34e8b30cea2a4326, 0x2fc35e8bb0d5a2dc, 0xe223403848ce0d9a, 0xdf0e823703908d40, 0x89e307fa7791be8, 0x86a7b02]))) (.branch (.branch (.leaf (certificateNat [0x65712a993848c63f, 0x53069113419844bc, 0xae05766b41549a88, 0x689b2858c6bf15f9, 0xe51749b885ca6de1, 0xe26ea1771b9c5d86, 0x17e1bd45])) (.leaf (certificateNat [0x5e7ab6d5b69b34d9, 0xbff5ffaf4d7a6bcf, 0x9decab655b0ed876, 0x415a0ad01680b3bd, 0xc2b605b02d1768bb, 0x996ccb61db0ed856, 0xb66db36d]))) (.leaf (certificateNat [0xa680c3a99830ca65, 0x204b6b534a9a4312, 0xdfc212b72081adb0, 0x94ae4823eb8808b2, 0xa3096ae58254b930, 0x84bab09faea0274b, 0xa22eb42]))))
def rootData : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.branch rootDataPart0 rootDataPart1) (.branch rootDataPart2 rootDataPart3)) (.branch (.branch rootDataPart4 rootDataPart5) (.branch rootDataPart6 rootDataPart7))) (.branch (.branch (.branch rootDataPart8 rootDataPart9) (.branch rootDataPart10 rootDataPart11)) (.branch (.branch rootDataPart12 rootDataPart13) (.branch rootDataPart14 rootDataPart15)))) (.branch (.branch (.branch (.branch rootDataPart16 rootDataPart17) (.branch rootDataPart18 rootDataPart19)) (.branch (.branch rootDataPart20 rootDataPart21) (.branch rootDataPart22 rootDataPart23))) (.branch (.branch (.branch rootDataPart24 rootDataPart25) (.branch rootDataPart26 rootDataPart27)) (.branch (.branch rootDataPart28 rootDataPart29) (.branch rootDataPart30 rootDataPart31))))) 17) (packedAt (.branch rootDataPart32 rootDataPart33) 26) 13 193 8
def rootStates := dagTrace rootMask rootStock 11 rootData
def rootHasEdgesPart0 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x115f) (.leaf 0x437d)) (.leaf 0xdf7f)) (.branch (.branch (.leaf 0xa422) (.leaf 0xf299)) (.leaf 0x2478))) (.branch (.branch (.branch (.leaf 0x8a14) (.leaf 0xec9f)) (.leaf 0x3ae)) (.branch (.branch (.leaf 0x7f26) (.leaf 0xfda7)) (.leaf 0x462a)))) (.branch (.branch (.branch (.branch (.leaf 0xeba) (.leaf 0x42fa)) (.leaf 0x4235)) (.branch (.branch (.leaf 0x3836) (.leaf 0x4287)) (.leaf 0x5523))) (.branch (.branch (.branch (.leaf 0xaa14) (.leaf 0x83fb)) (.leaf 0x429d)) (.branch (.leaf 0xea92) (.leaf 0x11aa))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0xa120) (.leaf 0x9023)) (.leaf 0x62b3)) (.branch (.branch (.leaf 0xa8c2) (.leaf 0x37c2)) (.leaf 0x8d25))) (.branch (.branch (.branch (.leaf 0xa4a8) (.leaf 0x6a7d)) (.leaf 0x208c)) (.branch (.branch (.leaf 0x92a6) (.leaf 0x7aff)) (.leaf 0x62ab)))) (.branch (.branch (.branch (.branch (.leaf 0x952) (.leaf 0xfa95)) (.leaf 0x310f)) (.branch (.branch (.leaf 0xa31b) (.leaf 0x525a)) (.leaf 0x421d))) (.branch (.branch (.branch (.leaf 0xaed2) (.leaf 0xb3da)) (.leaf 0x2693)) (.branch (.leaf 0x4ab0) (.leaf 0x1082))))))
def rootHasEdgesPart1 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0xa84) (.leaf 0x49bf)) (.leaf 0x3f3f)) (.branch (.branch (.leaf 0x8214) (.leaf 0x8d49)) (.leaf 0xb331))) (.branch (.branch (.branch (.leaf 0x6ada) (.leaf 0x7ed7)) (.leaf 0x32ed)) (.branch (.branch (.leaf 0xfa03) (.leaf 0x3b7e)) (.leaf 0x18a9)))) (.branch (.branch (.branch (.branch (.leaf 0x80a2) (.leaf 0x3c91)) (.leaf 0x2020)) (.branch (.branch (.leaf 0x4986) (.leaf 0x892a)) (.leaf 0xf221))) (.branch (.branch (.branch (.leaf 0x1a51) (.leaf 0xd653)) (.leaf 0x95d)) (.branch (.leaf 0x2aab) (.leaf 0x48e6))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0xa850) (.leaf 0x4db7)) (.leaf 0xbfbf)) (.branch (.branch (.leaf 0xec2) (.leaf 0xefe8)) (.leaf 0x9aa9))) (.branch (.branch (.branch (.leaf 0x1074) (.leaf 0x8eb5)) (.leaf 0x36b1)) (.branch (.branch (.leaf 0x1dab) (.leaf 0xfdff)) (.leaf 0xf67c)))) (.branch (.branch (.branch (.branch (.leaf 0x852) (.leaf 0x1e3b)) (.leaf 0x5211)) (.branch (.branch (.leaf 0x815) (.leaf 0x27fa)) (.leaf 0xc95b))) (.branch (.branch (.branch (.leaf 0x7de8) (.leaf 0xde5c)) (.leaf 0x5a92)) (.branch (.leaf 0xa2cd) (.leaf 0x22d1))))))
def rootHasEdgesPart2 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x9888) (.leaf 0xde88)) (.leaf 0x9eef)) (.branch (.branch (.leaf 0x8851) (.leaf 0xcbaf)) (.leaf 0x1524))) (.branch (.branch (.branch (.leaf 0xa69d) (.leaf 0x8947)) (.leaf 0x4e94)) (.branch (.branch (.leaf 0x1b50) (.leaf 0x6789)) (.leaf 0xa28)))) (.branch (.branch (.branch (.branch (.leaf 0x120d) (.leaf 0x544f)) (.leaf 0x5522)) (.branch (.branch (.leaf 0x4885) (.leaf 0x351d)) (.leaf 0x5486))) (.branch (.branch (.branch (.leaf 0xc23a) (.leaf 0x651a)) (.leaf 0x5e12)) (.branch (.leaf 0xa102) (.leaf 0xd531))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x1e34) (.leaf 0xf344)) (.leaf 0x6fa3)) (.branch (.branch (.leaf 0xd5ec) (.leaf 0xe2ac)) (.leaf 0x722d))) (.branch (.branch (.branch (.leaf 0xb714) (.leaf 0xbe48)) (.leaf 0x1a94)) (.branch (.branch (.leaf 0x685f) (.leaf 0x7935)) (.leaf 0x9364)))) (.branch (.branch (.branch (.branch (.leaf 0x6a54) (.leaf 0xa41)) (.leaf 0xa2a2)) (.branch (.branch (.leaf 0x2aa4) (.leaf 0xa2b5)) (.leaf 0xb40a))) (.branch (.branch (.branch (.leaf 0xf232) (.leaf 0x2658)) (.leaf 0xd655)) (.branch (.leaf 0x15b1) (.leaf 0x6970))))))
def rootHasEdgesPart3 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x2080) (.leaf 0xb46a)) (.leaf 0xaebb)) (.branch (.branch (.leaf 0x549) (.leaf 0xeb75)) (.leaf 0x491e))) (.branch (.branch (.branch (.leaf 0x28f3) (.leaf 0x5add)) (.leaf 0x1fc7)) (.branch (.branch (.leaf 0x416f) (.leaf 0xd49b)) (.leaf 0xd62d)))) (.branch (.branch (.branch (.branch (.leaf 0xa168) (.leaf 0xf68b)) (.leaf 0x2419)) (.branch (.branch (.leaf 0xfb5a) (.leaf 0xee5f)) (.leaf 0x9349))) (.branch (.branch (.branch (.leaf 0x5216) (.leaf 0xcdfd)) (.leaf 0x7d1e)) (.branch (.leaf 0x3941) (.leaf 0x923b))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0xf50d) (.leaf 0xc935)) (.leaf 0x40b)) (.branch (.branch (.leaf 0x8a44) (.leaf 0x52a9)) (.leaf 0x5c6f))) (.branch (.branch (.branch (.leaf 0x4508) (.leaf 0x8d52)) (.leaf 0x4a11)) (.branch (.branch (.leaf 0x2b7d) (.leaf 0xec4b)) (.leaf 0x11d8)))) (.branch (.branch (.branch (.branch (.leaf 0xec3b) (.leaf 0x6dd5)) (.leaf 0x7835)) (.branch (.branch (.leaf 0x47c4) (.leaf 0x1f4b)) (.leaf 0xe4dd))) (.branch (.branch (.branch (.leaf 0x9f7f) (.leaf 0x88f)) (.leaf 0x6d2a)) (.branch (.leaf 0x9082) (.leaf 0xcd21))))))
def rootHasEdgesPart4 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x43c8) (.leaf 0xc8e4)) (.leaf 0xfcff)) (.branch (.branch (.leaf 0x8a40) (.leaf 0x6732)) (.leaf 0x9cfe))) (.branch (.branch (.branch (.leaf 0xecc0) (.leaf 0xe3fd)) (.leaf 0x88fe)) (.branch (.branch (.leaf 0xfc10) (.leaf 0xd65a)) (.leaf 0x220e)))) (.branch (.branch (.branch (.branch (.leaf 0x6c82) (.leaf 0x8ddd)) (.leaf 0x9121)) (.branch (.branch (.leaf 0x506c) (.leaf 0x2935)) (.leaf 0xa499))) (.branch (.branch (.branch (.leaf 0x5d60) (.leaf 0xa8c8)) (.leaf 0xd76e)) (.branch (.leaf 0xa00) (.leaf 0x4891))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x9086) (.leaf 0x4ed2)) (.leaf 0x7ed7)) (.branch (.branch (.leaf 0x4050) (.leaf 0xa7f3)) (.leaf 0x697b))) (.branch (.branch (.branch (.leaf 0x89d3) (.leaf 0xdaa8)) (.leaf 0x888a)) (.branch (.branch (.leaf 0x1526) (.leaf 0x2762)) (.leaf 0x9b54)))) (.branch (.branch (.branch (.branch (.leaf 0x8e25) (.leaf 0x3b4)) (.leaf 0x38be)) (.branch (.branch (.leaf 0x90ea) (.leaf 0x511d)) (.leaf 0xb64))) (.branch (.branch (.branch (.leaf 0x7bcb) (.leaf 0xbe18)) (.leaf 0x2ab9)) (.branch (.leaf 0x5510) (.leaf 0x4a15))))))
def rootHasEdgesPart5 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0xa219) (.leaf 0x957e)) (.leaf 0xb5fe)) (.branch (.branch (.leaf 0x4c0) (.leaf 0x5b38)) (.leaf 0xa27d))) (.branch (.branch (.branch (.leaf 0x444d) (.leaf 0x936d)) (.leaf 0xeb1a)) (.branch (.branch (.leaf 0x4361) (.leaf 0x6def)) (.leaf 0xf224)))) (.branch (.branch (.branch (.branch (.leaf 0xc4af) (.leaf 0x5225)) (.leaf 0x2055)) (.branch (.branch (.leaf 0xc452) (.leaf 0x32a5)) (.leaf 0x4b19))) (.branch (.branch (.branch (.leaf 0x4953) (.leaf 0xae2b)) (.leaf 0x952f)) (.branch (.leaf 0x452) (.leaf 0xc1a1))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x490a) (.leaf 0x6528)) (.leaf 0x6ae7)) (.branch (.branch (.leaf 0x2009) (.leaf 0x2fb2)) (.leaf 0x15b2))) (.branch (.branch (.branch (.leaf 0x9041) (.leaf 0xab24)) (.leaf 0x3214)) (.branch (.branch (.leaf 0xc922) (.leaf 0xabe2)) (.leaf 0xac7f)))) (.branch (.branch (.branch (.branch (.leaf 0x1042) (.leaf 0x747e)) (.leaf 0xc91f)) (.branch (.branch (.leaf 0x8b65) (.leaf 0x377f)) (.leaf 0xa15b))) (.branch (.branch (.branch (.leaf 0x5785) (.leaf 0xddb2)) (.leaf 0x4a85)) (.branch (.leaf 0x409) (.leaf 0x9556))))))
def rootHasEdgesPart6 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x7902) (.leaf 0xaf1b)) (.leaf 0xfa4b)) (.branch (.branch (.leaf 0x9494) (.leaf 0x4d26)) (.leaf 0xefe5))) (.branch (.branch (.branch (.leaf 0xb5ae) (.leaf 0xb494)) (.leaf 0xa591)) (.branch (.branch (.leaf 0x741e) (.leaf 0x78f1)) (.leaf 0x689e)))) (.branch (.branch (.branch (.branch (.leaf 0xa821) (.leaf 0xd927)) (.leaf 0x9111)) (.branch (.branch (.leaf 0xa144) (.leaf 0xbb33)) (.leaf 0xea43))) (.branch (.branch (.branch (.leaf 0x5110) (.leaf 0xceae)) (.leaf 0x7e12)) (.branch (.leaf 0xaad6) (.leaf 0x5108))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x2094) (.leaf 0x1488)) (.leaf 0xb3fd)) (.branch (.branch (.leaf 0x75ae) (.leaf 0x43bd)) (.leaf 0xfc3e))) (.branch (.branch (.branch (.leaf 0x8a8d) (.leaf 0x7735)) (.leaf 0xd4be)) (.branch (.branch (.leaf 0xc77e) (.leaf 0xf7c9)) (.leaf 0x716c)))) (.branch (.branch (.branch (.branch (.leaf 0x345c) (.leaf 0x7d5b)) (.leaf 0xd5a8)) (.branch (.branch (.leaf 0x4a1e) (.leaf 0xd996)) (.leaf 0xf41f))) (.branch (.branch (.branch (.leaf 0x8c95) (.leaf 0x4db2)) (.leaf 0xfd82)) (.branch (.leaf 0x3447) (.leaf 0x10c2))))))
def rootHasEdgesPart7 : Packed := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0x4212) (.leaf 0xd446)) (.leaf 0xb54f)) (.branch (.branch (.leaf 0x307) (.leaf 0x10f9)) (.leaf 0x9b6f))) (.branch (.branch (.branch (.leaf 0x1954) (.leaf 0x251b)) (.leaf 0x4c9a)) (.branch (.branch (.leaf 0x2955) (.leaf 0x5f52)) (.leaf 0xb7a8)))) (.branch (.branch (.branch (.branch (.leaf 0x402) (.leaf 0x3118)) (.leaf 0x8cbd)) (.branch (.branch (.leaf 0x51a2) (.leaf 0x5421)) (.leaf 0x8b69))) (.branch (.branch (.branch (.leaf 0x2673) (.leaf 0x4f38)) (.leaf 0xa51c)) (.branch (.leaf 0xa288) (.leaf 0x8420))))) (.branch (.branch (.branch (.branch (.branch (.leaf 0x2540) (.leaf 0xfba3)) (.leaf 0x29e2)) (.branch (.branch (.leaf 0x9a44) (.leaf 0x6ae9)) (.leaf 0xea48))) (.branch (.branch (.branch (.leaf 0xab08) (.leaf 0x2b6b)) (.leaf 0x4d22)) (.branch (.branch (.leaf 0xf7fc) (.leaf 0x36)) (.leaf 0x252a)))) (.branch (.branch (.branch (.branch (.leaf 0xd110) (.leaf 0x7557)) (.leaf 0x8374)) (.branch (.branch (.leaf 0x530) (.leaf 0x8bc9)) (.leaf 0xad2a))) (.branch (.branch (.branch (.leaf 0x5fa4) (.leaf 0xe669)) (.leaf 0x5492)) (.branch (.leaf 0x56c2) (.leaf 0xd299))))))
def rootHasEdges : Nat → Nat := (packedAt (.branch (.branch (.branch rootHasEdgesPart0 rootHasEdgesPart1) (.branch rootHasEdgesPart2 rootHasEdgesPart3)) (.branch (.branch rootHasEdgesPart4 rootHasEdgesPart5) (.branch rootHasEdgesPart6 rootHasEdgesPart7))) 1)
def rootHashSeeds : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x505c00004060000e, 0x18004060000400c0, 0xc01008])) (.leaf (certificateNat [0x7048080a4173e800, 0x1a03401020100001, 0x3780a044]))) (.leaf (certificateNat [0xe1900400c3d07811, 0x42000220180304c0, 0x4003000]))) (.branch (.branch (.leaf (certificateNat [0xc0000303000, 0x1c09c0200c010080, 0x5800010])) (.leaf (certificateNat [0x9168672743101035, 0x45154b20b50716c2, 0x34130fc]))) (.leaf (certificateNat [0xc198170002907c00, 0x4ac3f04c020002, 0x41700c])))) (.branch (.branch (.branch (.leaf (certificateNat [0xa0000303414, 0x4b00000050300140, 0xa0d0])) (.leaf (certificateNat [0xd034150085900001, 0x3a140260640501c0, 0x4006004]))) (.leaf (certificateNat [0x9018101bc1705ca9, 0x100000000110000, 0x1006188]))) (.branch (.branch (.leaf (certificateNat [0x2000190240000c00, 0x20f00208c031382, 0xd4110d4])) (.leaf (certificateNat [0x73406b0448800853, 0xc2004680bc1a0280, 0x29c09060]))) (.leaf (certificateNat [0xa0000280001c02, 0x7000e7030001c80, 0x17802020]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1008520240008807, 0x702c17000070180, 0x800000])) (.leaf (certificateNat [0x4144180903b26811, 0xf7240160441f0040, 0x436000]))) (.leaf (certificateNat [0xe004050000501411, 0x10c42104c000300, 0x81108c]))) (.branch (.branch (.leaf (certificateNat [0x206c030400001042, 0x8e00c020000800c1, 0x2c32038])) (.leaf (certificateNat [0x40f4330180903c79, 0x509cba104114f02, 0x38cf020]))) (.leaf (certificateNat [0x40c52e0502004829, 0x102871008050880, 0xe019004])))) (.branch (.branch (.branch (.leaf (certificateNat [0x30c81a0100017c02, 0xf04804008250003, 0x2407104])) (.leaf (certificateNat [0x9000d40000416419, 0x1d01800004200181, 0x840138]))) (.leaf (certificateNat [0x60ac330101001419, 0x2105400008581640, 0x14401000]))) (.branch (.leaf (certificateNat [0x606c2d0843400015, 0x2401018240101, 0x21c03010])) (.leaf (certificateNat [0xe1a8091900305c63, 0xf300451034200003, 0x103702c])))))) (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xb0180101c0721401, 0x17008020640a0081, 0x6824014])) (.leaf (certificateNat [0x5014190b06708014, 0xe0002e000010540, 0x1c2801c]))) (.leaf (certificateNat [0xd2c0140380400003, 0x1500025008000040, 0xa014]))) (.branch (.branch (.leaf (certificateNat [0xf03c3407c0f07817, 0x101c010240a0080, 0x30450b8])) (.leaf (certificateNat [0x40440b00c0007053, 0x5b0583d000770040, 0x142a00c]))) (.leaf (certificateNat [0x2024160580304c05, 0x1098610000a0980, 0xc800024])))) (.branch (.branch (.branch (.leaf (certificateNat [0x10bc220000000401, 0x3028000080001c0, 0x4c09000])) (.leaf (certificateNat [0x602437008370041d, 0x109813020100a81, 0xc17030]))) (.leaf (certificateNat [0x80041201c010040d, 0x20884c0001700c0, 0x5402004]))) (.branch (.branch (.leaf (certificateNat [0x803c020000508408, 0x90583f000860000, 0x2c80004])) (.leaf (certificateNat [0x90e8100a81500006, 0xb8000e602c071905, 0x2984800c]))) (.leaf (certificateNat [0x90640e1101c04004, 0x7300004018111201, 0x4407018]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x201c0e0f00c0080c, 0x1060130287304c0, 0x1c00020])) (.leaf (certificateNat [0x72643701c0923cab, 0x140940b008200001, 0x60000a4]))) (.leaf (certificateNat [0x204401024011382d, 0x350c04606c000000, 0x1c800154]))) (.branch (.branch (.leaf (certificateNat [0x701c040186911c11, 0x225014090080184, 0x1b4a0080])) (.leaf (certificateNat [0x4048070189208407, 0x35088290544a10c1, 0x414658]))) (.leaf (certificateNat [0x503c89004270d430, 0x403000090140, 0x403034])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1000000901900806, 0x3c00c08000021740, 0x2802000])) (.leaf (certificateNat [0x100c6e0280a00435, 0x40d004028170248, 0x8c0300c]))) (.leaf (certificateNat [0x10140101402, 0x11058000541901c2, 0x40036ac]))) (.branch (.leaf (certificateNat [0x4014020040100006, 0x1c04c0803c0, 0x80712c])) (.leaf (certificateNat [0x2004030043b09400, 0x19000813200a0081, 0x3f010]))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x151242801404, 0x440c4480301f0480, 0x240c000])) (.leaf (certificateNat [0x600c322701c0101b, 0xc1142700c010000, 0x1d8120a4]))) (.leaf (certificateNat [0x14060000100009, 0x2c49004070081, 0x700c010]))) (.branch (.branch (.leaf (certificateNat [0x405c00000080a806, 0xd0680000c0a0000, 0x12c04038])) (.leaf (certificateNat [0xc114d44e00040, 0x3000002540701c0, 0x2780a000]))) (.leaf (certificateNat [0x50bc37020041f402, 0x160380e000220081, 0x2843054])))) (.branch (.branch (.branch (.leaf (certificateNat [0xb004160000c00401, 0x80a80602c0b0300, 0x1c01098])) (.leaf (certificateNat [0x10c3e0000022434, 0xe323c0808c020040, 0xfcde0cc]))) (.leaf (certificateNat [0x4038051201102000, 0xd04c010c40c1b07, 0x6c0d120]))) (.branch (.branch (.leaf (certificateNat [0x43d01c3411c05, 0x1b000480180a11c5, 0x808014])) (.leaf (certificateNat [0xb5700a2282507808, 0x19180510a0030001, 0x3c551c8]))) (.leaf (certificateNat [0x501801004000080d, 0x63004001300002c0, 0xc890a0]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x509000038770580b, 0x10403040160003, 0x82b010])) (.leaf (certificateNat [0x109c0402c120788e, 0x8410000041e40, 0x504302c]))) (.leaf (certificateNat [0x20003f08c0400832, 0x2c0140b018060080, 0x243a1cc]))) (.branch (.branch (.leaf (certificateNat [0x60a47b0300501840, 0x20380202c1c0487, 0x314000e8])) (.leaf (certificateNat [0x70147c00816b0844, 0x9005ce8030001313, 0x6835128]))) (.leaf (certificateNat [0xc0f03d0908400, 0x30340005c070280, 0x4020e4])))) (.branch (.branch (.branch (.leaf (certificateNat [0x68060740301803, 0xb01c2f000000e40, 0x2001020])) (.leaf (certificateNat [0x240011c1011027, 0x7029180b8390140, 0xc03080]))) (.leaf (certificateNat [0xd138280400a07c00, 0x105067008120140, 0x1401268]))) (.branch (.leaf (certificateNat [0xa030000a40501400, 0x9f02c00014b, 0x14150e4])) (.leaf (certificateNat [0x1200f05c8309006, 0x7084020046f0140, 0x1981004])))))) (.branch (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x703c2200c0100011, 0x281c0081f07c0, 0xc811050])) (.leaf (certificateNat [0xc1ac1d30c0005c00, 0x412c833068531e45, 0x385208c]))) (.leaf (certificateNat [0xa03c040181f0a828, 0x1800425030010240, 0x4005134]))) (.branch (.branch (.leaf (certificateNat [0x782901c1900800, 0x15008000843702c0, 0x14020b0])) (.leaf (certificateNat [0x264120842200414, 0x22000000181f02c0, 0x46c0a224]))) (.leaf (certificateNat [0x209814100c50282e, 0x16000ec024040242, 0x184a014])))) (.branch (.branch (.branch (.leaf (certificateNat [0x100c0b0001f00002, 0x300004150020804, 0x3410038])) (.leaf (certificateNat [0x10e8134543600c85, 0x1437004240882, 0xc82d018]))) (.leaf (certificateNat [0x80442e0004f03800, 0x307c000284c0106, 0xa401020]))) (.branch (.branch (.leaf (certificateNat [0x40c4740002a01c00, 0x1c090000000c3, 0x39c44008])) (.leaf (certificateNat [0x904c02038000e8c8, 0x14045a4370200, 0x6fc]))) (.leaf (certificateNat [0x7004020007700c03, 0x916c0000c0f0680, 0x580b020]))))) (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x30fc240b80102411, 0x30a44a000030100])) (.leaf (certificateNat [0x6008d508cc2004a0, 0x10000380fc080100, 0x45030]))) (.leaf (certificateNat [0x1030040ac7859445, 0x230180d018240284, 0x18008]))) (.branch (.branch (.leaf (certificateNat [0x106829038010d00f, 0x420140100c1a05c0, 0x14c07118])) (.leaf (certificateNat [0x811c410040007401, 0x2b0141c1684300c0, 0x421230]))) (.leaf (certificateNat [0xa018550200400c00, 0x3300409000891080, 0x268bc000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x802000098060543f, 0x311406004070101, 0x40c000])) (.leaf (certificateNat [0xa058020d83c0680a, 0x1a0a82c0404501c4, 0x1c3b170]))) (.leaf (certificateNat [0x70100303c0f04c25, 0xf60048f020152082, 0x1c15010]))) (.branch (.leaf (certificateNat [0xb000060502c01003, 0x10090047d1382, 0x14007020])) (.leaf (certificateNat [0x7050090a4161d409, 0x400025064040283, 0x3ac0e0bc])))))))) 10)
def rootHashSlotsPart0 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xb141c88e53a00000, 0x9e4b0800000181b2, 0x5b8e48cc9572615c, 0x30000023b1b7d53d, 0xcf89a8479be618e9, 0xe3b0])) (.leaf (certificateNat [0x3acf9689385da5ed, 0xc5a3b70cf386536d, 0xa6b3734815695462, 0x3145b555b5b14cc8, 0xcc135c100feb4518, 0x7aa7]))) (.branch (.leaf (certificateNat [0x28295e097600a881, 0xa1a44a284783d031, 0x380cd3d50a8432e6, 0xb8448df20746d45, 0x121bcf0051fd2cd1, 0x3422])) (.leaf (certificateNat [0x44823c79ab6f13d5, 0xbf04c400000ccaaa, 0x9e022608439d6c36, 0x1fc9f213bf10981b, 0x88fccdf2807b84f1, 0xc107])))) (.branch (.branch (.leaf (certificateNat [0x9d0a86dc57bc36ce, 0x48202c07df65574, 0x3e8d8e4d8b496ca3, 0x4b91faea0aee227c, 0x650c639f479e046d, 0xb948])) (.leaf (certificateNat [0xe530bc00000222c1, 0x27cefdee7f8f4ad3, 0x4000002e24d39a3c, 0x2288d73b445781bc, 0xaeab069ce7f45eff, 0xaf74]))) (.leaf (certificateNat [0x2dc9e11ea18, 0x86812600000cc878, 0xd8e93f61380421e5, 0xd1311ce8338eac01, 0x3e885fa1930696ca, 0x1ba0]))))
def rootHashSlotsPart1 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xaf29fc00000a07a9, 0xb848533017b39a99, 0xa735d97a14d92962, 0xdc8a23be1cae708c, 0xe8992b6ad843dcec, 0xbc97])) (.leaf (certificateNat [0x7d92740000096ff7, 0x3a4f6ac0fff152d5, 0x71f5ab6821dc74e3, 0xb00000612c094126, 0x8f9c2ecf20392acc, 0xff4b]))) (.leaf (certificateNat [0x800001a4dccc6e5f, 0x400001e0fe507328, 0xb85ff9815b22372, 0x26f95f8b3eec0000, 0x2d9ccbb03b]))) (.branch (.branch (.leaf (certificateNat [0x6537b0f20f13e899, 0xb2da3c3962d3380d, 0xcaa2b19f27d6a953, 0xf8c3143a81273572, 0xbb52fd4b5e459ed5, 0xcf03])) (.leaf (certificateNat [0x8419489ad060d5a8, 0x6a09fa4f03fe2a0, 0x76e88a90652bac06, 0x9d6916cc91cbad15, 0x5d02a7662fc035f]))) (.leaf (certificateNat [0xa6a2934153a61244, 0xfdd205182ac148ef, 0xb35639f678c31949, 0xbdf983210ca1f16c, 0x35918180c5015215, 0x929f]))))
def rootHashSlotsPart2 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x821f2ec8cfc14c69, 0x4b06a3a0ffe5c593, 0x5c464add85293d69, 0x8bb6bf00000288a5, 0xf2b07dbc5fbf24ac, 0x204a])) (.leaf (certificateNat [0x3d438141ec5667ce, 0x4e453c0000000000, 0x547a1d289fb59f5, 0x2f6b31ab57b00000, 0x1088f, 0x9a9e]))) (.branch (.leaf (certificateNat [0x461299b58d964da7, 0x8886442ab3c867c8, 0x93a21a201b5d2b19, 0xc6a0e2ff134110dc, 0xdf517e06c40f260e, 0x9012])) (.leaf (certificateNat [0x2eb27df860bb2398, 0x1288200000, 0x658a16fb2ec8a21b, 0xbc24358d0c675074, 0xcb65a55062f468a6, 0x2f69])))) (.branch (.branch (.leaf (certificateNat [0xaf167a424f000000, 0xb009a4006e20a569, 0x6e40060000009c9b, 0xbee0351325c0acc3, 0x88000022a40fda07, 0xdf0b])) (.leaf (certificateNat [0x80000034d3e00000, 0x2396f34a9f1b58da, 0x14d23ed0759a2d71, 0xb9f13816422e3e7a, 0x5ba43f228e85a68f, 0xe00b]))) (.leaf (certificateNat [0x45c3cb9c9082f315, 0xee0c7c0000000000, 0x23e80cbb3d6a605b, 0x3388a9bf9952f2a0, 0xd490f4db4a91bf55, 0x2f35]))))
def rootHashSlotsPart3 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xff36e560061689c1, 0x1ee45200000ed645, 0x7cf401875e300000, 0x835853e5c4d9f44e, 0x35c2716a0af3d410, 0x4509])) (.leaf (certificateNat [0x2b89aeece8c4c80d, 0x34c8c05212761ac6, 0x66f0e453726521c9, 0x6054d6d1a8312d85, 0x2f115f3bcdecf649, 0x6083]))) (.leaf (certificateNat [0x6c43d96e5f74e422, 0x1066b49240b1469a, 0xaf640642a600000, 0x9ab19b4bcfc00000, 0x498d0e800000d919, 0x6b07]))) (.branch (.branch (.leaf (certificateNat [0x864fa610cd0f7255, 0x1d21720c21ede375, 0x9b4ec08044bb3959, 0x6532247f2fe7f17b, 0x6d32ae19eba93320, 0xff85])) (.leaf (certificateNat [0x1bb1c0042858bb5, 0xc7122ba8a71a867b, 0x8000003d1e512cd6, 0x83c0e36e13fec57d, 0xaeeca39497c2cadc, 0x50b1]))) (.leaf (certificateNat [0x782eb32d03cc0aaf, 0xe22bca000000005a, 0xc97224d4b0e6bc65, 0x4f76a7a4233f446a, 0x3a3417f31b20ded6, 0xa004]))))
def rootHashSlotsPart4 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x80000044a14275a4, 0x9dc2b470595d5229, 0xabb0acd04bd4042c, 0x2fa4f000000f0ec, 0x7594ce8000000000, 0x8b34])) (.leaf (certificateNat [0x625ac53d6becad72, 0x4f6c44000001a93e, 0xd642d7011dec095, 0xe00000722c0c0000, 0xd53838544c42e48a, 0xf773]))) (.branch (.leaf (certificateNat [0x4a2c40c83854d18d, 0xadec1ef204d13894, 0xc66b6f705fb76af7, 0xdd4029a73dad65c0, 0x12499ec6c4e84251, 0xfa6b])) (.leaf (certificateNat [0x7a065cf4ea5accaf, 0x25573bd2f69a9aa8, 0x600000fc9a9ad94b, 0xebdac2a02f617805, 0x2442df4656e1fc40, 0x8115])))) (.branch (.branch (.leaf (certificateNat [0x81b93a30b1dc5377, 0xca90c17209645893, 0x6f052ecbb12fac5e, 0x4326b85ac835243, 0xb6f27c1696ec50ad, 0xb69f])) (.leaf (certificateNat [0x6e460a0ecee9e637, 0x1e09e600000d45f5, 0x1c63ce1465880000, 0x20e4db13ca080000, 0xdbecf2cd579afd3e, 0x15a8]))) (.leaf (certificateNat [0x1a9b643c30a14751, 0x18d0ec0000000000, 0x23833f00000162b0, 0x8b0461faa7d3ee67, 0xe000003d6431f4e9, 0xa47d]))))
def rootHashSlotsPart5 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x99453d7193778adf, 0x9ba0c400000644bd, 0xb9f357dc21b7ab0e, 0xa7a70712b285b964, 0xbeb06c3c00727922, 0xb96b])) (.leaf (certificateNat [0x220ef12c5505a8a1, 0xed9c8cdcf47ef9e1, 0x38b05681399113dd, 0xfb0adb2538f8aa10, 0x55fc83ce4f4ca4d1, 0x7cb4]))) (.leaf (certificateNat [0xcd180c1201638e9b, 0x4753112e080d9838, 0xe00000306262120a, 0x9eb78e134496748c, 0x654ad4a873fea07]))) (.branch (.branch (.leaf (certificateNat [0x8d02711a4391e339, 0x8facc208a20dc27d, 0xba837fb2545bc86c, 0x69c30c30cccc4cb1, 0x4dd41fd38450795c, 0xde6a])) (.leaf (certificateNat [0xc9d09545237ecc27, 0xb4ea1676cf7f9872, 0x19ccd75415520072, 0x1ae63e13c6a00000, 0xd5ad9ebbca5f895f, 0xf7a3]))) (.leaf (certificateNat [0x9082ca9c56862671, 0x2f8d049e1f08542c, 0xde96d7e12d375b04, 0xce75abb1ce932e8d, 0x1df9e2a2dc949cbf, 0xdf35]))))
def rootHashSlotsPart6 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1fb803acffd450d5, 0x574763c01d2dd9a7, 0x4b0a30068b3e20ba, 0x4dd9660844b520d9, 0xd470cddbc443d671, 0xb331])) (.leaf (certificateNat [0x304d7b7d866389e7, 0xac965630d40afa03, 0xf584266a94dc0543, 0x46177ff78398383c, 0xe4bcc2300317f461, 0xa124]))) (.branch (.leaf (certificateNat [0xf6c2b800001dd025, 0x1627dc3f584ff3a1, 0xe000000000051416, 0x26204311d79686a, 0xb00000091a8a0000, 0x7954])) (.leaf (certificateNat [0x8000019990b25514, 0xd55974a0dbeca6a5, 0x22d14000004ec98, 0x68d390800002e8f8, 0xa00000000001348f, 0x2390])))) (.branch (.branch (.leaf (certificateNat [0x7f2b5c00001a8f39, 0x145d91f6300e9cd, 0x936a06e778ddfc47, 0x4b3a6c7341d254e9, 0x14e2be55d8d6e697, 0xba84])) (.leaf (certificateNat [0xe4379d3d84409456, 0xe757873476fd94bb, 0x8c36afc85e8d0272, 0xbab48ebf9ac88681, 0x140406650a6e7483, 0x182e]))) (.leaf (certificateNat [0x81d6004dcf03662, 0x74d030d65c494959, 0x17611dc8806923c1, 0x86a4fe2000f00000, 0x9f9981060a741c90, 0xc603]))))
def rootHashSlotsPart7 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x12a161983e2e167f, 0x800000f2958e4789, 0x7e06bb9719615a15, 0x8000001cd53e3cef, 0xa86a68989c8fd23a, 0x250e])) (.leaf (certificateNat [0x3b9f0a5c4fef3e7, 0x6e22297461c890e4, 0xfe030986b065fc51, 0x3513820f0b0b4a63, 0xd8ca957a413f452f, 0x3486]))) (.leaf (certificateNat [0x93d7e90850c00000, 0x3b917e00000b4364, 0x4872000000, 0x4000001895400000, 0x2000000000011348, 0xa69e]))) (.branch (.branch (.leaf (certificateNat [0x401a34e92acb4438, 0x4bc76cfa0f272b47, 0x95132e98834523dc, 0x56487f13b3a160a2, 0x7c8c309c909ef141, 0xbfb1])) (.leaf (certificateNat [0x6807a3469c861329, 0xf0c4830f31a2596f, 0x7a61bb3f4f250952, 0x91eb0ef83aa441a8, 0x3800001b5e5ba72e, 0xed1a]))) (.leaf (certificateNat [0x6bb38495e8c00000, 0x6a47f81044900000, 0xc7482e7e80181a5d, 0xdfb51cc835849d67, 0x5e11b13719fe826b, 0x614b]))))
def rootHashSlotsPart8 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x18d4ded72bc, 0x1d0889bc8f563193, 0x600ad87ba29c2dbc, 0x6bd8e7e4b4049d35, 0x4022339a07d00c21, 0x992f])) (.leaf (certificateNat [0xfc0a43fdbe000000, 0xc472ca5167, 0x6a8240be10800000, 0x87a0666bc1af6956, 0x7b2289904d1aa9f]))) (.branch (.leaf (certificateNat [0xe6457a54102dd0d9, 0xb116bca320264bf, 0xc60cabdaaec581f, 0xe7009eb3098d704c, 0xc89c4759ed11cc86, 0x435c])) (.leaf (certificateNat [0xac14c26036908378, 0x90167543177afb09, 0xe24387979c5f8553, 0x5b9762000003c6d0, 0x9943b8940c9386b3, 0x3b3d])))) (.branch (.branch (.leaf (certificateNat [0xff2381618fd9afe9, 0xced56082db634900, 0xe000000000074941, 0x99d128503c0269a4, 0x782f9b4d530d56a])) (.leaf (certificateNat [0xf94ccba2d4eaa27e, 0xee1ebeec34e3d4b1, 0x81910fe77f865921, 0x399bcf02b3458c7, 0x6d9092770b2d4129, 0x6958]))) (.leaf (certificateNat [0x16948950778, 0x20e18a00000292d4, 0x2aec68527cd80000, 0xd5443c4b87976c9d, 0xf5901b1dea528c53, 0x404f]))))
def rootHashSlotsPart9 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x62d50726a75131e4, 0x6ad59ef7046ac27f, 0x8a71a7b003061367, 0x3e9008a44c3c3102, 0x4b35412f27e2684d, 0x8167])) (.leaf (certificateNat [0xfcb1d27d53e86261, 0xb116b7a539262562, 0x73e6b450313fed85, 0x4f11650000013213, 0x654a8e88d3219b6a, 0x8327]))) (.leaf (certificateNat [0x573e10000017141d, 0x1885ae65267, 0x86e48f4e74772a76, 0x39bb27e6ae05e1d7, 0xd02ead607e7125, 0x6a25]))) (.branch (.branch (.leaf (certificateNat [0xae2304ad890b692d, 0x66c861fc895be644, 0xfde5d17b9d7f6437, 0xef3b231321eccd05, 0x61cd5c35dc550e4d, 0xdbb3])) (.leaf (certificateNat [0xd7cd22eabcf5b37a, 0xb1954e781dc107fd, 0x4c964efa9a59406d, 0xfee62dc64c8229bb, 0x6b516f464d2d9eea, 0x695f]))) (.leaf (certificateNat [0xee84d285a64a6817, 0x848696f42d21ea89, 0x51609e1628757059, 0x3ef61561452ca930, 0xce902e2d84e452dc, 0xa325]))))
def rootHashSlotsPart10 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1f1cac00000, 0x28472daea5623913, 0x132e67e526d74886, 0x8777a973e3e5c24, 0x752361400000fad3, 0x7c])) (.leaf (certificateNat [0x839d5d914046b655, 0x4028bdb768664b08, 0xfb2e773db0a975ae, 0x3c6acf441ff6a5da, 0x273c7d98a4cfca38, 0xdf16]))) (.branch (.leaf (certificateNat [0xba27000000000000, 0x1dc3b1543c4364da, 0x2ed102e68132ac66, 0x16e7e841a169d071, 0x1f84ae3e84b182ac, 0x22b1])) (.leaf (certificateNat [0x6ad482a4bb44e30b, 0x82639def5af1d438, 0xd811c70000022aec, 0xd40aa8e33aba20d, 0x48d8dbc31bac0000, 0x8361])))) (.branch (.branch (.leaf (certificateNat [0x2940b1f9465, 0x221c12000002c952, 0xa684eed18f700000, 0xf2337570939c5621, 0xe800001f20673322, 0x9d91])) (.leaf (certificateNat [0x5cce98f592e14341, 0xa5adb4d695b326b4, 0x3aa3dd5588237076, 0xa337c98fb7074c42, 0x3f63314b5325c440, 0x545b]))) (.leaf (certificateNat [0x4e87e8e1a1374b85, 0xc00000552dc00000, 0xb08a01a1398262df, 0x69798b000001e42d, 0x253b4d246e567, 0xd516]))))
def rootHashSlotsPart11 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xfcbd55950d4ccf83, 0x400001926831f983, 0xda8d451616f43d1, 0x3e916f498ac00000, 0x6c7abc3255bb60e5, 0x9101])) (.leaf (certificateNat [0x9d8b9d96f040a1f, 0x55dfa9b8d6300722, 0xe8207d9c306fdd0f, 0x3000003b9179a1e7, 0x37db06c8897cf69, 0x6f57]))) (.leaf (certificateNat [0xf6d30cd1d498a39d, 0x6ce3b982de13f480, 0xed142f6b39fddc2f, 0xdb997c91b947ca2d, 0x74cd60bd0991d833, 0x1747]))) (.branch (.branch (.leaf (certificateNat [0x8605e43539c945ef, 0x2598a960faf9f528, 0x2052aa05057f2c05, 0x69aae1ce9704ce48, 0x18000031179dcb06, 0xd342])) (.leaf (certificateNat [0xad735c34a0251f, 0x4000008ea6ab966d, 0x8000003a76e9ab12, 0x2e192, 0x37e0d6c1291c0000, 0xc224]))) (.leaf (certificateNat [0x9b355a7961229551, 0x8293c04078b2f2cc, 0xba2d89be9453ed47, 0x519387ff04df8d09, 0x94b3b981bd05d6e, 0xbb7b]))))
def rootHashSlotsPart12 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1ab4ec00001ff44f, 0x69610fba87216961, 0x9975cbde5d121471, 0x4000004c2cc0bd8c, 0xef710f3cdb0cd493, 0x8d46])) (.leaf (certificateNat [0xa14337988ae70143, 0x8c6d5098678d1a7a, 0x96cf3ab29c1cdba2, 0xaf167a02ad9a3e1a, 0x66ec488d4f7736e6, 0xcd66]))) (.branch (.leaf (certificateNat [0xabc6eba94fa081f2, 0xdee2cda966, 0x40000000000512f4, 0x500000000002e63a, 0x1c10aabde77c060])) (.leaf (certificateNat [0x362680ce275296ec, 0x400001034fa019de, 0x78a67c8077404839, 0x85d76c81395c2cb0, 0x2be50fa655a5babc, 0x817b])))) (.branch (.branch (.leaf (certificateNat [0x1240a7, 0xe0e180000000000, 0x1d8b220000000000, 0x585d40000, 0x25cd97ea3f80000])) (.leaf (certificateNat [0x554e2692c7be279a, 0x1c61df060c, 0x82ae45000003258b, 0x24f65a290cc20519, 0x30291878e4d60d03, 0xa2b7]))) (.leaf (certificateNat [0x6750a4e2180c4675, 0x72d4a2d00e, 0xfcb5f60000000000, 0x11f9959027266c00, 0x3c6126000000a4d5, 0x6e7c])))) (.branch (.branch (.branch (.leaf (certificateNat [0x800002208cd5457f, 0x37d87f7acde8a546, 0x6000005ab63d9373, 0x60000063a1854a8f, 0x3f18e3c00000274d, 0x6e79])) (.leaf (certificateNat [0x75bc82da4a2e108f, 0x3084f1fe25fc4b6a, 0x616c04da51ee5d33, 0x9cf6c19a33fa6d5e, 0xf20f9c63e77128]))) (.leaf (certificateNat [0x4710dde9af6191cc, 0xb9c4776a4000000, 0x1492e2e63dcf6c7e, 0xb5b5750f8e2c0000, 0xd91b3e2708a3ea92, 0x2bac]))) (.branch (.branch (.leaf (certificateNat [0x81199c357e361194, 0xdd99b15959892401, 0x8fb40af80f5c3bf8, 0x3d1640525908f466, 0xb4e0eb40000030a3, 0xd04c])) (.leaf (certificateNat [0x851960cdb2a00000, 0xbe836a156d85387d, 0xf8d12351a5995312, 0x5a80780fd58a55ef, 0xb2d1acdc6ab570e0, 0xc23e]))) (.leaf (certificateNat [0x273057267676ed9f, 0x24282eff240b845d, 0x58072512a33ca3f6, 0xd2f2bdb2c2345c62, 0xfa5af5b683198472, 0xfd07])))))
def rootHashSlotsPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1712d4e479f, 0x8dce044070800000, 0x1b8989720873bbd2, 0x70512b5a157b7827, 0x53d1b6cbc0a8d0e1, 0xebad])) (.leaf (certificateNat [0xf524f369b7eba62e, 0xcd97c60000072339, 0x120baa5ba7b4eda3, 0x22b8d5fe86b00000, 0xc32b3f174425f87f, 0x267a]))) (.leaf (certificateNat [0x8000005adc9f46ef, 0x3f193a6076016628, 0x5c843f0000000000, 0x8913e7391b9d544, 0xa800000927e60000, 0x4114]))) (.branch (.branch (.leaf (certificateNat [0x7091be65c61e5d4, 0xf2c97b3ea853f9c2, 0x99c4c62172d92b41, 0x4506fa24da15a820, 0xefecf6c000012b2d, 0xab55])) (.leaf (certificateNat [0x5285290ec6789530, 0xd0a4748f418cb542, 0x22660f4eb5dc1196, 0xb826b980000312a3, 0x35cd03a9422f56f2, 0x643e]))) (.leaf (certificateNat [0xa78cd724593d6f3d, 0x986477f08a77e7c6, 0x6ec32d7999daea76, 0xc453cad1dd98604, 0x7163b58dc77a0000, 0xa39])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3c302d44b18ec8e3, 0x11233c945cb00000, 0xad20ee93ad72548a, 0x885a093ca0d0d013, 0xe2ecdc400001161f, 0x1c86])) (.leaf (certificateNat [0xcd0a37541600000, 0x4e4d7d1cfb7546f3, 0x233607f8e5fdc5f, 0xd0000064b82e407e, 0xfe68288d52491e7b, 0x3d9e]))) (.leaf (certificateNat [0x4f4a7c5c48a02cbb, 0x329353e4c300b7aa, 0x4000000000000000, 0x8beade7d51d20e3e, 0xcf45af6e4b36f913, 0x804]))) (.branch (.branch (.leaf (certificateNat [0x2ed4f000001b331b, 0xd87d5b752f00000, 0x178b8f00000108f7, 0x10b04d5a9eca482, 0x8914c4f16db80000, 0x543c])) (.leaf (certificateNat [0xbad889eb6bf8b4c, 0x4000004f2ca2ab09, 0xd0243000006314e, 0x7d0ffac9df00000, 0xcbb91048d2c8ea82, 0xb3ab]))) (.leaf (certificateNat [0xda5a3ccd4bc50be, 0x6dc8fc76def3a6fb, 0xbbb01521981e44b4, 0xfa918397d248ddb1, 0xe7e06425d534eb66, 0xb168])))))
def rootHashSlotsPart14 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xfe86ac541f50e7d4, 0xe46877de2ae3a442, 0x4be03f0b20a9d9c7, 0xf0688dc0597fb889, 0x87d972000001b2c5, 0x944d])) (.leaf (certificateNat [0x62051a2c725fcc76, 0xc5fae954b546b04, 0xd4e4f57f8ab00000, 0x5de45848d80eacce, 0x22399ac48a4a0cad, 0x241d]))) (.branch (.leaf (certificateNat [0x2140b2a45e0, 0x800000864a2d33a4, 0xd22abcc13f0e4bf1, 0xd6fa5ffb9b1d5977, 0x23cb783ddc37f0dd, 0x1059])) (.leaf (certificateNat [0x413be8613a8c1319, 0x15507e8e0b0, 0x282b153b34cd32f1, 0x7d2b1e6f30fb6d90, 0x99e23f0c174fd0a6, 0xb691])))) (.branch (.branch (.leaf (certificateNat [0x888486f15469cbd7, 0x184a19da52f, 0xb2951dc30724b47b, 0x8ad8b6c3cc50e89d, 0x38000012cbaef27c, 0x457b])) (.leaf (certificateNat [0x9d543c8edc3a21cd, 0x52003731172802ee, 0xccc086a515ea9a, 0x11f370b939d9c4a3, 0x9c8d74800001a806, 0x576a]))) (.leaf (certificateNat [0x46d1fbe69c47d0c7, 0xc53c4388e96502d, 0x3c384605736e8f0, 0x60e8b9d1404f522b, 0x1a5966a62ccfe4d]))))
def rootHashSlotsPart15 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x819e4dfeb358d511, 0xf48281a96d23f048, 0x1b86cb000002381a, 0x800000471bd62e04, 0x62e8a99097d2a500, 0x6a32])) (.leaf (certificateNat [0xd4aa05d1a501ce83, 0x166974267318738d, 0xe000000000008821, 0x2725d2c5506f0c55, 0xf0000028ebfd4514, 0x3f86]))) (.leaf (certificateNat [0xab21f80000000000, 0x8e7f2d8d8c1d16b, 0x98c244ca4d970b77, 0x3f1b204d72b7e80, 0x7c8ad4000015ae6]))) (.branch (.branch (.leaf (certificateNat [0x1881f8c16eec6136, 0xbbdc77eb5a2d5a88, 0x5fa58fa1118ed564, 0x110ab7d94c62e6c6, 0x45c14591c052268d, 0x3706])) (.leaf (certificateNat [0xc1c46b8d5c93e2a0, 0x20962703073f8998, 0x7cd36f8b881b838f, 0x700000721b63f9df, 0x5c5193f23217769]))) (.leaf (certificateNat [0x6fc6b23200b94de9, 0x5f53e5900e0ca9d7, 0x601164000004fd51, 0xcd3ab0393d3e96d6, 0x31315b8be5177445, 0xe91e]))))
def rootHashSlotsPart16 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x4d290b50ea00000, 0x4f58caf6b216cafc, 0x6000005d6fe0e4ec, 0x643941dac7c19e74, 0x7734be8d2344b275, 0x186e])) (.leaf (certificateNat [0x3ac01bee308d2d7d, 0x51ab9a2d2ea00000, 0xa3b391e38e2765bc, 0xe0dabadd865540e6, 0x614875800000f4a3, 0x2490]))) (.branch (.leaf (certificateNat [0xf593135a1d0ee29f, 0xef1a55583ab8643f, 0x1330ed000000a25c, 0x5f719cd83380000, 0x45350ae8d900000])) (.leaf (certificateNat [0xf9d840285fdf441c, 0x5b9ff1c7101fc4ce, 0xa00000e04a4f0d14, 0x983888c22ef92cb, 0x5a8b9c0065ce23b])))) (.branch (.branch (.leaf (certificateNat [0x1738bfd537fbe7c1, 0xdf44dbfce26eb82e, 0xabed9bc742bba44b, 0xe690d9839f75cc92, 0x18000017c47d167b, 0xdd51])) (.leaf (certificateNat [0xcc22caf9a1b8f524, 0x150fa71ebee017f7, 0x7f138d590afe8bc1, 0x3ef258d38f4026af, 0xc898a3efcaa39c12, 0x7a08]))) (.leaf (certificateNat [0x143cc71e413944ef, 0x59c2b11b174b07bd, 0x800000ff84c19a0c, 0x6baa5a68ba32352d, 0x8810f1cc4f3d90f3, 0x7486]))))
def rootHashSlotsPart17 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xd80434cc69428343, 0x8f48d80aa89755ef, 0x73c3631976d462b5, 0x530a57a72a47bcd5, 0x6e41f72107a5e474, 0x2a99])) (.leaf (certificateNat [0xc20e8770c160a5a4, 0x7c1482d16ef3d973, 0x2d949d8b6c24a8e9, 0x95ea67bcaf9d868c, 0x2d81843960209a34, 0x1b09]))) (.leaf (certificateNat [0x45972ae40df776e7, 0x7726f6000008681e, 0xde04b53113fdeb48, 0x900000605ad71e3f, 0xe20804ba9a74d222, 0x4d43]))) (.branch (.branch (.leaf (certificateNat [0x3ed655e49ed06674, 0xc1a740495b8566e3, 0xd72c43cd664054ff, 0x87530d05577555a8, 0x4eb28b0ca3269899, 0xf692])) (.leaf (certificateNat [0x99aee87a35496019, 0xdf8ac70a4f811a4c, 0xe6252d7a9955e962, 0x2be2594ca1798926, 0x118b0ca196f7ee59, 0x380]))) (.leaf (certificateNat [0x8db28cde6e994412, 0x514618466c1fa06d, 0x270e347ca4783c9c, 0xa286562fdb7792d3, 0x3a52dac729ee6ca1, 0xbc52]))))
def rootHashSlotsPart18 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x111be0c5c05806cf, 0xbac963337068472, 0x8e494bbb2400000, 0x183abf5084ae7496, 0x780000000001d21b, 0xe31f])) (.leaf (certificateNat [0x4bd6a57150000000, 0x6da3bcc6f0c00000, 0x93915a3b187d1538, 0xd04498a8c0aee84b, 0xc1cf64f0f457630, 0xb160]))) (.branch (.leaf (certificateNat [0xce3b62f5e5e1a499, 0xd95070e9542a599f, 0xe05028162d6f88cc, 0xb00000178d158418, 0x6bd551c00000fa63, 0x2c06])) (.leaf (certificateNat [0x53a3e01c4f3009bc, 0x600f4840c413809f, 0x18d67ef530107461, 0x42d7927320d861d5, 0x9fe9b0000001665e, 0x371a])))) (.branch (.branch (.leaf (certificateNat [0xca1008414241d493, 0xef6638c053f0b23a, 0xc000002e3a9ff96f, 0xad7b4000002ed9a, 0xeba987e442720000, 0x440d])) (.leaf (certificateNat [0x30ab4000000, 0xd6a23caae4f00000, 0xe5112c99abe7d855, 0xe952198b34b4f51c, 0x6e3c332099c8d64a, 0xebb3]))) (.leaf (certificateNat [0x2e980745fd06e917, 0x22050e0000000000, 0x7290bf000006482b, 0xd7665272d45cbe93, 0x29a2e2883bf00e3]))))
def rootHashSlotsPart19 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x5cd325c0e51e68be, 0x446ab1782ff153e2, 0x16483f3329442498, 0x8af3f5be3ed08242, 0xca59c8efc0476ea5, 0x1431])) (.leaf (certificateNat [0xa5150884689df649, 0x984ac0f887ade748, 0x52653b2e1fc4f37b, 0x7509e61b9d75a9f4, 0x60f111d8ed301b4e, 0x663c]))) (.leaf (certificateNat [0xb4c8de9a6f96875b, 0x8107583409b3e87c, 0xf254db507340fa42, 0xec35417c9178cc7, 0x118acc2cad20000, 0x1774]))) (.branch (.branch (.leaf (certificateNat [0xf422e44464600000, 0xde56e949390b95fe, 0x30f2db1c5d4772ff, 0x380212d4b49392c5, 0x24c25bd81bca2105, 0x5a4e])) (.leaf (certificateNat [0x85b7c80000044894, 0x2bcb3ad28228315c, 0x60ebad1f6dacd944, 0xf1831a66cad27859, 0xfae373e1d60900af, 0x184]))) (.leaf (certificateNat [0x548426e1a89ccace, 0x83080aa91e5db855, 0xcee575cc982a6d70, 0x1f98833e0ded6dfd, 0xbc08a2d162734ecc, 0xd53d]))))
def rootHashSlotsPart20 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x4c12ea169d9695dc, 0xb02cb87ad67d470e, 0xc00000b20aecf2ff, 0x2faaa5bb4b030832, 0x413176f2ccc84eaf, 0xc5b6])) (.leaf (certificateNat [0xb1cfa844b68ea20f, 0x11d8183cd7ffaa02, 0x62ef261b558b525f, 0xfb0a61480e5ca686, 0x1661afe2a34d4ce1, 0x8a1c]))) (.branch (.leaf (certificateNat [0xf09904000008eae2, 0xf7e3e3f5189a8006, 0x5cc4201a2002819f, 0xf567d0d05e062af, 0x71825a62500c052b, 0xf589])) (.leaf (certificateNat [0x2c580000000305e, 0x25c220d4ec1fd630, 0x475afa6e9c11d1, 0xf9b0fcd53c080000, 0x31567000000742d])))) (.branch (.branch (.leaf (certificateNat [0x723606c1d5bf1381, 0xda24bcb0005d93ef, 0xddd496dc25db6904, 0x7c844409ad0481cb, 0x301377eb9d43f269, 0xe345])) (.leaf (certificateNat [0x7316fa2a7d1df544, 0x6c4b430e790bb895, 0xf3a0c519476a9d29, 0x4044247f8f6c3135, 0xb28a91a301435cb9, 0xc193]))) (.leaf (certificateNat [0x7d1455bd88a40116, 0x914cae000009c47a, 0x6000002218affd44, 0x8d411edf48fc1021, 0x8800002b02e62ed0, 0x85b]))))
def rootHashSlotsPart21 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x7e3b9bfd52785458, 0x85915fd847700000, 0xd5e4b82234a2b830, 0x26e312cb863435df, 0x3bb8050a2669ff4d, 0x677d])) (.leaf (certificateNat [0xc50fc4ac2a6d0dc0, 0xf811d60000005969, 0xa0000000000149a1, 0xfd66ad000002f620, 0x1cf0488c84012546, 0xa092]))) (.leaf (certificateNat [0x94d6cb6d45f107a8, 0x30ad3fa2e730e3cb, 0x9220f7160cdc19f6, 0x2000000000038a75, 0x4c94247d0547509]))) (.branch (.branch (.leaf (certificateNat [0x6388bf21caa8e2dd, 0x195399b0e300000, 0xa0000056318978d6, 0x33f81c08adcdec3d, 0xeb4532e9eccb6249, 0x9b41])) (.leaf (certificateNat [0x881e76cddbc5f135, 0x8000011249259873, 0x7dab2c6b49776857, 0xc2311c5889a4b855, 0x12ab244b4f2876db, 0xb960]))) (.leaf (certificateNat [0x78d003e6d2d5e24a, 0x5764d046ea6779ca, 0xc2b3684486c44f0, 0xc989849540e976bb, 0x60fd78b9826b7abc, 0xf4d]))))
def rootHashSlotsPart22 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x4dbd4d34e3c7d13e, 0x4b2760640fd00000, 0x968b18000000fa42, 0xb7916182f77269a, 0xeb0470bc2c6c0000, 0xa49e])) (.leaf (certificateNat [0x97bdef95ba000000, 0xd35a7c0e8986250e, 0xaf5ee3cb6b4bb62, 0xdd0a8c75a6440000, 0x33d08825a1446f25, 0xe00f]))) (.branch (.leaf (certificateNat [0x3bdb8b206900f4da, 0x18263002f000000, 0xbe5441ff82900000, 0x9a65cd4ba, 0xc8000017d2280000, 0x3635])) (.leaf (certificateNat [0x354d150c847e2ef6, 0xc00001f8562c0a0a, 0x94602e11777d439f, 0x5e2b7af4c08b2081, 0x9e41997d61872e09, 0x5884])))) (.branch (.branch (.leaf (certificateNat [0xcacf6394e7180d59, 0x5652fc2539894a13, 0xec0a7e00000659da, 0x30000039558eb048, 0xb502aa87860388ac, 0x1157])) (.leaf (certificateNat [0x8000000000000000, 0x4b4b599969008564, 0x42280f00000639de, 0x3e9ad1ac862b09e3, 0x14185606b833ccc]))) (.leaf (certificateNat [0x62d10355eb66235e, 0x92ad015ed9a67970, 0x7011377694b44365, 0x1d255b9f0821b9dc, 0x63413717c11d815e, 0x1a09]))))
def rootHashSlotsPart23 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1db2a4ba257aae28, 0xc00001a2ac28a84f, 0x276cd4f6483a1cc8, 0xa835a69c956a5de4, 0x880a6dcc0d37a4e5, 0xde2d])) (.leaf (certificateNat [0x39346d78dbcd03c2, 0x1ce0222887773391, 0x38b28f8248d0e846, 0xf4865f8a93831103, 0x4240974353d3d00c, 0xb97]))) (.leaf (certificateNat [0xb83dc942a06441ec, 0xc64f6d452f66f11f, 0xcd567cffb50c1a17, 0xa0c27a5e164768fe, 0x6ce83e2145f8607b, 0x586e]))) (.branch (.branch (.leaf (certificateNat [0xd8331dc56db293d7, 0x845ab196fea288ae, 0xb6a1624f159604da, 0xbf22190585841252, 0x8db0b8fb9836c4ed, 0xd89a])) (.leaf (certificateNat [0x29c164c1fa2ca008, 0xa91ec6883fd00000, 0xf44ff3000003352b, 0x78d263800000a58a, 0x80000349bb1cb64, 0x73a9]))) (.leaf (certificateNat [0x844cf6126e400000, 0x7060fb2a06d38977, 0xc1ccc245785b1886, 0xbb99212143997ad6, 0x2dfbc36fd024f510, 0x4b6d]))))
def rootHashSlotsPart24 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x111153c16769e59a, 0xc000004e6fb35935, 0xc000002f9e3439f9, 0xe1b2a50000012ccd, 0x2a9ad932c8f37e4b, 0x7e17])) (.leaf (certificateNat [0xa9092c0000196c72, 0xa5ce76400b00763a, 0x62a411d078cf48ff, 0x6058434e39776641, 0xc44b1639cd6f1c6a, 0x6e94]))) (.branch (.leaf (certificateNat [0x1faae58693012890, 0xf9ead0d708ef7779, 0x60d643eb2bea3496, 0x6000007100be1df1, 0x4ddbac80000056f1, 0x4b60])) (.leaf (certificateNat [0x3611a12d49c185e6, 0x765d6c0000000000, 0x5001f40000026450, 0xc0000059364788be, 0xf9b84d94a])))) (.branch (.branch (.leaf (certificateNat [0x272013aa7db62e96, 0x728de19008ced0cf, 0xea8ea6e4915db5e, 0x3f511b2b35d40000, 0x87c51b2abc96cbf, 0x7249])) (.leaf (certificateNat [0x962879de0cf9aaa8, 0x171e664efe41875f, 0x8daa344d46c00000, 0x1aa16649a9ebd610, 0xb37535f3017f72ff, 0x694b]))) (.leaf (certificateNat [0x264cfbcdd9c2a62b, 0x3f1b9448a14ee184, 0x19cf945c2fe00000, 0x3144e3a55cc0000, 0xa359dc8e233e0000, 0xef73]))))
def rootHashSlotsPart25 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x7d266dd4999846d7, 0xeb54b71a0c1156ef, 0xd041766c65c7a3c8, 0x20000019957d487a, 0x9760195b0a7cf52d, 0x4994])) (.leaf (certificateNat [0x1d5b8095d280352d, 0xf6dda76cf52fc482, 0xeb46ede3b50390ec, 0x3000007347507aa3, 0x3800000000004aa4, 0x525e]))) (.leaf (certificateNat [0x2a0e8e72918, 0x42c9be4d229b8ae, 0xe1a4d451a748cd7c, 0x24caadd41ccead33, 0x424219bf95db4017, 0x902c]))) (.branch (.branch (.leaf (certificateNat [0x36acd3aa79018e69, 0xd114920000000000, 0x926f0a85a8b13889, 0x8614b8a953725ee, 0xd8734add8adf1409, 0xd58f])) (.leaf (certificateNat [0x342c8c2181fb8f1e, 0x1aa2124cf8cf9550, 0xe000008646457177, 0x71f5969556f490c0, 0x1a29d]))) (.leaf (certificateNat [0xb8d7ae7dd770f232, 0x8b222e2c05d119dc, 0x37875428b6215d59, 0x616366370f8f3255, 0xc2c9ac31cbe74b4e, 0x427b]))))
def rootHashSlotsPart26 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x5e39d54c5a8384c3, 0x209f51c451300000, 0x8d727ef99ed00000, 0xe603207a315aed56, 0x4000000000012e6a, 0x1c6a])) (.leaf (certificateNat [0xc2d5838d4eb4cf2, 0x21043e6161bc72f6, 0x91d4c04f85bf4910, 0x19a67ebd9c776e11, 0x6698b0f1632a7481, 0x2498]))) (.branch (.leaf (certificateNat [0x20c14c8a767, 0xc0000164719f67e9, 0x1f6ed29653c082c2, 0xc986829bc9200000, 0x272297800000aab0, 0xb53b])) (.leaf (certificateNat [0xf29c1eb619c00000, 0x78d0f366bb42e1c9, 0x2000000000075881, 0x50000007363c9662, 0xd44c3b3b5c482756, 0xb0a0])))) (.branch (.branch (.leaf (certificateNat [0x3827de141a800000, 0x1816a200000, 0x9e60f9000003384c, 0x90000028204239fb, 0xa51b6508409d9ef2, 0x578a])) (.leaf (certificateNat [0xa291ec0000115505, 0x3d59a45f5acb06c9, 0x706995e0201cc20b, 0x2a483b85db1856a7, 0xc9c32a1617a4889d, 0x1e9a]))) (.leaf (certificateNat [0x2cc39764c0e, 0x79219f9aed1217af, 0xe1558b000006945c, 0x18d3fd6a57ca9986, 0xcd49e0d1cb67eafc, 0xb788]))))
def rootHashSlotsPart27 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xb1bf67b8fca00000, 0x800000f2af70f955, 0xc68c62000005622d, 0xa048fd5fce7dd880, 0x463c72259636ec89, 0x5d57])) (.leaf (certificateNat [0xa3119000000df482, 0x2bcfeecca83a89d0, 0x3cc662b81bbd72c5, 0xa0014d000001b0f6, 0x474d7becad978702, 0x4976]))) (.leaf (certificateNat [0xbf87f2027de3e1ba, 0x6e81e3664670b68, 0xb5efe0711fd78c98, 0x2542a2204d9fcd9d, 0xfeb06a4017ca454f, 0x9169]))) (.branch (.branch (.leaf (certificateNat [0xc30ea66922d1a93d, 0xdc440200000d422a, 0xcf800b2d63ed220d, 0x7c987799920fce6, 0x6273807110980000, 0x9312])) (.leaf (certificateNat [0xd052e6658e00000, 0x81ce526a15c00000, 0x1886b3295e, 0xf79701d22d1e09da, 0x28d218a4eb95c24, 0xa31c]))) (.leaf (certificateNat [0x67d4aa4ab3eb208b, 0x1cc7236a65e375bd, 0x158a15f48f3c6b1c, 0xba25079f213bbeba, 0xbf725139e6cdd80c, 0x7b2b]))))
def rootHashSlotsPart28 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x87060195d4000000, 0x281a59892c9d1510, 0xbb35c000000c12d, 0xae618a0e839d14fd, 0x70cd4d501f4dc413, 0xd064])) (.leaf (certificateNat [0x570a0800001d14ca, 0x21d38746e39819c1, 0x10640900000233d2, 0x9157369ec0b00000, 0xdd981921acaec8f4, 0xb816]))) (.leaf (certificateNat [0xd3b8a4000017a23c, 0xd61d87d88d0004f1, 0x116c3000001d361, 0x9000004f249af408, 0x4b4441d4b283a37, 0x6db6]))) (.branch (.branch (.leaf (certificateNat [0x2c1e2184e922a5e2, 0x221af9c11c9b38dc, 0xeb8653a70ec80000, 0xd640a10000039c34, 0xd4b4a46a420e514b, 0x4eb1])) (.leaf (certificateNat [0x1ba43e00000, 0xdba1333cadc5e1aa, 0xf4210000028d34, 0x5e275a6929c0000, 0x6b145a05deb9a86a, 0xde1b]))) (.leaf (certificateNat [0x294247b8efe7d5bb, 0x938bbc3edb1fe18d, 0x50e824c46a77b826, 0xec25c70844802631, 0xa4fada1401d4a076, 0x60a1])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1dbe7c60c4d76490, 0xac0466000006c649, 0x28ca8cb8b02588da, 0xb3a0c08b1ab00656, 0x8938ae8345c0544a, 0xe889])) (.leaf (certificateNat [0x3847af70dba8ca52, 0x10e1bfe4ea32d029, 0x600000bd12c80000, 0xe641420000034c5e, 0x370b5800001d09a]))) (.leaf (certificateNat [0x8000014cf57d28d3, 0xbd18f69830431459, 0x3c69e8ad40dfecef, 0x913ab660a4187174, 0xbd5d96c499942915, 0x679d]))) (.branch (.branch (.leaf (certificateNat [0x32bf341c832120c0, 0x676042d6fe200000, 0x9d479c4d3f6bcd9c, 0x6ad4dd934e0285b8, 0x51fc3e868b2782f6, 0x878e])) (.leaf (certificateNat [0xadac1a60ddc08068, 0x3e1d41315f, 0x26e6698f4321444d, 0x56c5c9a357a60de1, 0x36fc63d09931ccf7, 0xff59]))) (.leaf (certificateNat [0xfca7840c4273065f, 0x759f2de60a3b0b69, 0xecc992f195b0aa8, 0xbcb3892bce9660ed, 0xd6351df7529f0cfc, 0x2328])))))
def rootHashSlotsPart29 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xfed232fcf9e2121d, 0x8d8034dc0017e31a, 0xa0566b448a6e78af, 0xdcd4edcc54285853, 0x43691c6509948467, 0xaa])) (.leaf (certificateNat [0x1a5b3c6c5398d5a1, 0x64fd57a96d62a44, 0x773480f20eb80000, 0xe30acb76a8b581bd, 0x5dfd4d824cf2f95d, 0xd855]))) (.branch (.leaf (certificateNat [0x5e8895bda1e1e1ee, 0xa850c65236e8706d, 0x2c124d499ad9040, 0xe0000050b1fd0e30, 0x440282000001a136, 0xdf90])) (.leaf (certificateNat [0x15a6b2a77400000, 0xd397f4aa54fb439e, 0xc155876e9d933a02, 0x6f93330e32cca5ad, 0x4e0ca9ec6b1ad661, 0xd024])))) (.branch (.branch (.leaf (certificateNat [0x6bb54194dac807a, 0xc229794356ad4736, 0x15e13bde8ddc3925, 0x9c833600000094f7, 0x1f3a2ee834d4c00])) (.leaf (certificateNat [0x469827257099e281, 0xc068c79ecb9ff245, 0xe000007e273088ff, 0xe4d1872051f594de, 0x6ced0fdd910df6b9, 0x8a92]))) (.leaf (certificateNat [0x9ac58dbd832a92cf, 0x4ed58913d1837cb, 0xadd6c23bb323a55e, 0xf6b817a4d19a0ca0, 0x2fa0ae3fa27a7d63, 0x21b6]))))
def rootHashSlotsPart30 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1f2f64, 0x3ea0927f3216fa39, 0x17b1d87801c6ca44, 0x58b2e30000000000, 0x3000003c8104768c, 0x2655])) (.leaf (certificateNat [0x7c1bf8fa914d049b, 0x8b65cdba033c1069, 0xdb6a1b7557a161a4, 0xfe334adf3be0b221, 0xb28a5061d498ed55, 0x739b]))) (.leaf (certificateNat [0xba7ac76793e91bf, 0x3e2614f950000000, 0x2e0608411e680000, 0xd00000311c5d5d60, 0x845c764d837eac4d, 0xde54]))) (.branch (.branch (.leaf (certificateNat [0xc8b62861d685f0d3, 0x1c7e7f73ec62149, 0x43479bc52a92dcb6, 0x7928185978d047c, 0x6608f6270c58265c, 0xb6a])) (.leaf (certificateNat [0xc63db919233a4289, 0x1d1c2a0000022a9e, 0x3a240fe1a15ad3fd, 0x2721f90c988158dd, 0xa81a101fdf02c230, 0xc1e]))) (.leaf (certificateNat [0x360e72556901707a, 0x21e318f82a7c252d, 0x883728882822237, 0x75359e90ae7e758f, 0x300000276c0c3a7a, 0xdb8f]))))
def rootHashSlotsPart31 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x80000000000f6133, 0x3185ec00000f0b4d, 0x7b4b1f879a00000, 0xad83bb8000000000, 0xad606be00a460d21, 0x8c40])) (.leaf (certificateNat [0xc60d83fc7c3e7531, 0x77c90212f07852a4, 0x5d05bba76595ab66, 0xe18317ab0f9965ce, 0x5125bcc69c45885f, 0xa627]))) (.branch (.leaf (certificateNat [0xb53791e256d7a862, 0xd16bf744c1350314, 0x192b69549a308c74, 0xee53c2b626140000, 0x38da5cbf971b8a9d, 0x1519])) (.leaf (certificateNat [0x5cba757dbf000000, 0x2dd50da07bf04136, 0x800000848e000000, 0xe0444eaa481bc6d, 0xb0000026a9020000, 0x1b69])))) (.branch (.branch (.leaf (certificateNat [0x12aee73cb65ba5d2, 0x400000727caf4ac8, 0x6cd678feb34a801c, 0xe1a7edfa6aa1171, 0xeefc5fc000000000, 0x5769])) (.leaf (certificateNat [0x79987846d132d250, 0x208c87eefc2ff34c, 0x61d527e81031fd14, 0xadd0cff9a1740d11, 0xf31cb67b2d036a70, 0xb81b]))) (.leaf (certificateNat [0x51b460000005f0ab, 0xded851331b300000, 0xdec3bb05c019381, 0xaa15aeaddaaed86d, 0xcd5255f9e07d76df, 0x434e]))))
def rootHashSlotsPart32 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x68d171a111f9519a, 0x36c6be0000000000, 0x6601560000000000, 0xead82a80000079cf, 0xec00edcace035c1d, 0x6166])) (.leaf (certificateNat [0xf83d6800000fe0d3, 0xc000001c30aa4356, 0xa12a39cb5d59192, 0xe58e83057dd91ac, 0x60f8be051978da8a, 0xf45c]))) (.leaf (certificateNat [0xa2309921544b2373, 0xbc86f9a6538df489, 0x1e737f507e036bcc, 0xc3cb0fa49216142d, 0x83bd1240000096c8, 0x8fa0]))) (.branch (.branch (.leaf (certificateNat [0x7ba01e2db8b3ecec, 0x72e0688e762a918b, 0x4ce6a49ab3ef42e2, 0xe2d673dba0e78d52, 0x1ffb24d9421eb4fc, 0x4533])) (.leaf (certificateNat [0x3a1dc13542e, 0x21182fe874d00000, 0x81eba4b527880000, 0x6b25e9a32b95ece6, 0x5334102ad841beca, 0x8339]))) (.leaf (certificateNat [0x9c0f27d9e5cf3408, 0x2d6400d47f4cd163, 0xd7542a6b718e6813, 0x18445196184dba54, 0x26332f9848ad2ead, 0x5325]))))
def rootHashSlotsPart33 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xeb07139d4847b1ff, 0xbe81c4000002097b, 0x836b4f2a305679fb, 0x17c5788618473814, 0x208d0c42e86b8b69, 0x2944])) (.leaf (certificateNat [0xd04b5ff1b704c4c0, 0x9b46987f4fb814aa, 0x2cc565253bd2998d, 0xf000005d2beea5d7, 0x19e2096355b2b46d, 0x8261]))) (.branch (.leaf (certificateNat [0x7b98a8b19e60213f, 0x56c4c924eedb760f, 0x93e4f2d9a09e1a84, 0x8409b1800001fabf, 0xa7bc139168bb1ad3, 0xa229])) (.leaf (certificateNat [0xcccd63913e752da2, 0x298b007a502d98e0, 0x5313c769b75ba538, 0x6be2822984a608de, 0x39e4be130fd3acbb, 0xab03])))) (.branch (.branch (.leaf (certificateNat [0x97a117ea8a448459, 0x39d70fbec0ac630b, 0x84ad1a4a52800000, 0x1f977e95136c15b6, 0xb4ca1e4947fcf36, 0x9a6a])) (.leaf (certificateNat [0x2355f53818df2ac4, 0xf5254a5cfed9e956, 0x7c74eeb00a4f3c6d, 0xc184d36e0cfa2043, 0x17fbca0c05c3f899, 0x6447]))) (.leaf (certificateNat [0x2228d3845ea, 0x4483df6f6e8125ea, 0x695327b195f6d822, 0x3000005429c95422, 0xea04b751e4d96c83, 0x282a]))))
def rootHashSlotsPart34 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x8141e77c0ff3113c, 0x4000009e03b8b93f, 0x4bc6d20000073c28, 0xb9a44693d9336de8, 0xa30550c6a8442411, 0x54a2])) (.leaf (certificateNat [0x6dc3be3096d12f40, 0xaed319e10292562e, 0x6267400973c4fd5b, 0x2c05e03a5167d9c2, 0x1f824e7ad40f3946, 0xd672]))) (.leaf (certificateNat [0xe990b33e2609f3e0, 0xb8110080cc4119e6, 0xf811330000048214, 0xd4545bb1a99aed65, 0x4d1ba211d8be841]))) (.branch (.branch (.leaf (certificateNat [0xf443cf2c40540046, 0x73cf605148333a76, 0x79a35ac24fafbc0e, 0x166b03b9a8c6a6db, 0xaa63df104d5f7238, 0xd16])) (.leaf (certificateNat [0x604183255753f2df, 0x1c633116979, 0x88337500000318cf, 0x740379b5263ca698, 0x5ee2ef5164c8f0f1, 0xc352]))) (.leaf (certificateNat [0x7ad50b08de1abc2, 0xdba03e354a08c145, 0xf812c6e9aab4a907, 0x47484ee214069dd0, 0x1a7aef0b28994216, 0xb2b7]))))
def rootHashSlotsPart35 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x8d59b98a2e14ab45, 0x836d92d6a59dd68b, 0xe25047aa57eeac91, 0x2b648f460909e804, 0x80000129239fa51, 0x7fab])) (.leaf (certificateNat [0xee8dd13ec35f4399, 0xc51d96cd67b59046, 0x2dcb53e82ba68c25, 0xe560e7b22007ea4f, 0xb6100a0e8f4172a8, 0x139c]))) (.branch (.leaf (certificateNat [0x44965c00001071f7, 0x37652658dff0d5b9, 0x1462fd0eafa393bf, 0x87795dd041f00000, 0x9800001e955a20e1, 0x7d77])) (.leaf (certificateNat [0x214c34000003f34d, 0x8a5c1b054dcae3b5, 0xacafc281474e0e1, 0x9999ceef4fc90ea5, 0x4c82c140000010b2, 0xfb49])))) (.branch (.branch (.leaf (certificateNat [0xec06e5b4cf400000, 0x2c128ead035dc021, 0xa669e65440d30947, 0xa2a1f62b979695a2, 0x395047046068efd, 0xb68f])) (.leaf (certificateNat [0xfe527edad7c853b5, 0x478530e63c878965, 0x9ee6664ae400556, 0xfe63191abd058aa7, 0xad9c1ed288e02f24, 0x24a4]))) (.leaf (certificateNat [0x81dae38a97dfd39c, 0x5f64cabc41b97778, 0x2b6660d947d7847b, 0xda7323ba53a8a8fa, 0x2d3226c8a1c40b5e, 0xd404]))))
def rootHashSlotsPart36 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x91a5f415af17ccd9, 0x1da7a548e3828190, 0x47614e72a195c215, 0x64ab2202420d4804, 0x46d21085c4685c5d, 0x119d])) (.leaf (certificateNat [0x513f14c90430a285, 0x3c6b745139ee1447, 0x642dae6c189c31bb, 0x3ea725c89013e4da, 0xf7c2a1d61650a965, 0xd87d]))) (.leaf (certificateNat [0x8000034d35000000, 0xc16462000004d1b8, 0xb2c2f583772fbd8d, 0xc1411aadd73cfea9, 0x880000305d6a0e7b, 0xf947]))) (.branch (.branch (.leaf (certificateNat [0x84b37fbe5ca680b6, 0x2d9c220000070821, 0xe78e6ee96d800000, 0x26d01d78a8e0ba86, 0xc382f0d27f69815, 0x4a3c])) (.leaf (certificateNat [0x800002a088a014d5, 0xb85dee02b831b804, 0x1607da9f45e8f82f, 0x1a85443571, 0xc6301c9ee9820000, 0xeca1]))) (.leaf (certificateNat [0x7734661aa7fd8b1c, 0xa91ec0dc16521519, 0x967354d619226066, 0xd0469ae52a6df90b, 0x1f20d88f6dbc2c9f, 0x9d0f]))))
def rootHashSlotsPart37 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x583f2419736fb0eb, 0x2513a634458848c9, 0x6000000552e80000, 0xa87a383813928e19, 0xf671c181a9c70d6e, 0x9379])) (.leaf (certificateNat [0xe0861a7a01eb03b4, 0x84425c0711f0a1df, 0x1aa8c4f60aa04d10, 0x531ecc9ac780000, 0x6f0bcd40000102b4, 0x287b]))) (.branch (.leaf (certificateNat [0x34262be9e9a00000, 0x3d8dff02da035345, 0xf3646377ab25a853, 0xd0000010d37b1430, 0xe7b8810bda461e70, 0xa535])) (.leaf (certificateNat [0x8000005da3a4239a, 0xef6dd3caa037d697, 0x62f56bdf00c4ed12, 0xe4902800001a177, 0x5dbd5dfcd88c0000, 0x475a])))) (.branch (.branch (.leaf (certificateNat [0x2222a378ab8b01f3, 0xd3934f3ed1300000, 0x1140fc3f91c52b6b, 0x5f4aae34acdc0000, 0x5e2401c000009096, 0xa49f])) (.leaf (certificateNat [0xb93b18f0279644c1, 0x39e4b54c2eaffabf, 0xe00c7cba9a, 0x9caf1a838b80000, 0x5000000359069072, 0x2e86]))) (.leaf (certificateNat [0x34b570000003ae97, 0x15d4e0befd600000, 0xc94485a409c98ee, 0x9dc0b4c2859c0000, 0x37c2c141b8f4139]))))
def rootHashSlotsPart38 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x940bedc48432d44e, 0x590f582952cdf3e4, 0xb24903907552797a, 0x68172108a7daea37, 0x9b69d40847da6aff, 0xa229])) (.leaf (certificateNat [0x19a9972dad26e2f1, 0x4055d63023222875, 0xfa064d2f3b99b89c, 0x19caffbcc91e39dc, 0x291b6ce6aa80be4a, 0x1927]))) (.leaf (certificateNat [0x10862791b1148de3, 0x37e4e58a04788244, 0x3d4b322010657940, 0x192336dab2df11e0, 0x840038e7bda6c3]))) (.branch (.branch (.leaf (certificateNat [0x3a419002858875c7, 0x549f48145f7cba13, 0xc20e12233f1d430f, 0x1a4188cea1a43891, 0xd4087a53d78bccdf, 0x8b32])) (.leaf (certificateNat [0xb6d899a47bcf87cc, 0xe3014aec2ebcc3e3, 0xe301d36a3027117, 0xd7565cf97d80000, 0xd64a882dd4e0000, 0xcd77]))) (.leaf (certificateNat [0xd693f4ba64d1c590, 0x3d515228aa98f2e6, 0x732633efb2a00000, 0x278088b587d5893f, 0x6b5d60ef12ccec7c, 0xda6d]))))
def rootHashSlotsPart39 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xe1cea995aa000000, 0xe56956000007d1fc, 0x37f1088176128155, 0xf6998200000216a1, 0x8800000021ddf8ba, 0xc03f])) (.leaf (certificateNat [0xfc393698e9433088, 0x6acd55a7181a0a22, 0x418277c993805a7b, 0x1ef4f28000031ab1, 0x78a5334000014a3d, 0xee2d]))) (.branch (.leaf (certificateNat [0xeb162649f64102f2, 0x5624b8d8dd7f8653, 0xe494f00d2ab19af0, 0xc148d93901d42d39, 0xb624029ce7c6ab46, 0xfb7a])) (.leaf (certificateNat [0x5d2ab366572962e2, 0x71e1c39d3ad3db57, 0xe20f150000055877, 0xb000006a281381e1, 0xc02afa1a86b9ccbd, 0x8975])))) (.branch (.branch (.leaf (certificateNat [0xb3dac3241a27698e, 0x50406dc47980c7e1, 0xa00000b5937cd1f3, 0xa6e51b6c24f8b4da, 0xebdd74caa8e30a9f, 0x189a])) (.leaf (certificateNat [0x10105d51e962e800, 0xf0dba862cdcb9836, 0x9f10b6499b683bb7, 0xde581d95333a65e2, 0xfca3db37841c9044, 0xd33a]))) (.leaf (certificateNat [0x3fbeda12c7000000, 0xe25d21d041a00000, 0x8126c1f8ce, 0x24fab4b148480000, 0xdd11a6970416d629, 0xb093]))))
def rootHashSlotsPart40 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xb2a09ee5a8f0a823, 0x6284ca90c9c96456, 0xbf65247854bada3f, 0xc22978da8b98c82f, 0x94690528ea2a5b32, 0x17b3])) (.leaf (certificateNat [0x1ea8ed06461925f4, 0x1ee29272eeebeb0f, 0x9c93a77b1d050109, 0x9002d29a4bd505de, 0xfe807f450e1312c3, 0xf397]))) (.leaf (certificateNat [0x800000823c2e8e16, 0xb79b5200000457ee, 0x32644cbb51ba63e6, 0x496525278d00ea15, 0x1ded24400001b961, 0x4c1e]))) (.branch (.branch (.leaf (certificateNat [0xf1c18c0000158e9e, 0x1aa009caff5fb844, 0x1bc5829a22ec642a, 0x304aeb00000394bb, 0xe70bee2b2415a69b, 0x9f36])) (.leaf (certificateNat [0x1c9b361db59aa650, 0xfbebd00000000000, 0xd9644f000000fd31, 0x4d567ab495c42aa0, 0x1c83b5b87d7b48b]))) (.leaf (certificateNat [0xf1bc95622c4768bc, 0x51616a00c879b1f4, 0x4568d5510c97355c, 0x3000001e5941b1a2, 0x21958625561e0f0a, 0x8951]))))
def rootHashSlotsPart41 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x3cba70d0901b011e, 0xc3c06e00000439dc, 0xe6358f8d26ac5a52, 0x288d80000031a42, 0x88000039049a0000, 0xb8ad])) (.leaf (certificateNat [0xcc6dbc12a63e1f7, 0x1c2a69fea09e901f, 0xa664017860b0db5d, 0xf1d99120938ea548, 0x294f212a5d634f, 0x421f]))) (.branch (.leaf (certificateNat [0x8f46f2041f7b2209, 0x839cf200000913c6, 0x8a8656000002cad1, 0x1aa1e, 0xa7dc44b860b60000, 0x231e])) (.leaf (certificateNat [0x28196595ae25614d, 0x15c99a7e6a200000, 0x1de0ae9d9a640070, 0x26c8840000, 0x5edaa79384ea0000, 0xb92d])))) (.branch (.branch (.leaf (certificateNat [0x2c2bd619c3b4601f, 0x1297f6d4f30d50cc, 0xbd74680000, 0x415416e74efc859a, 0x4dd49ea5ede5fe18, 0xd88d])) (.leaf (certificateNat [0xc81a034d94409191, 0x9c891710c1c52737, 0xe4c3ae9c2d0348d4, 0x35e3c3f281560438, 0x6349a26952f16ca1, 0x7530]))) (.leaf (certificateNat [0x139f7aeb5c9, 0x7b9cd656bbf00000, 0x74dbd1952464588, 0x6d4aa97282d40000, 0x5d9c3e00e533f4d2, 0xbca3]))))
def rootHashSlotsPart42 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x1e950400000, 0xf7a5fda886d44013, 0x400ec9687d2a25af, 0xcb95ac7ad2851811, 0x2f49, 0xf162])) (.leaf (certificateNat [0x5915cedc4aea75ad, 0xae48d5b6b49f9291, 0x9834202011216526, 0x5fea79a9425222d1, 0xd5a52e5cc99e1d04, 0x6c56]))) (.leaf (certificateNat [0x35e9296a7c5, 0x5a81de40a99c03f1, 0xe0000037a253cca3, 0x3a00547623bdca0a, 0x6e10e3389f947ce6, 0xae6a]))) (.branch (.branch (.leaf (certificateNat [0xd91741a9ea3435be, 0x90c234860c3fa079, 0xc8b455da84011c7a, 0xc000005c993f59bf, 0xda939672563e4c95, 0x399d])) (.leaf (certificateNat [0x4c01b94e18d156cc, 0xb7098ad66b6c5aed, 0xbb6c12091744990f, 0x49f92cd5068dc058, 0x82652dc00001f127, 0x6996]))) (.leaf (certificateNat [0x3016e9ee03683641, 0xbbe8735a5855b223, 0x87cfa9171c853c83, 0x49697251d54cc12, 0xc7b7f522189e4f1, 0x54ac]))))
def rootHashSlotsPart43 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4fd98088d16a29d6, 0x16c544193c3d6565, 0x11d0f5961ace89bf, 0x3d851717101ce81a, 0x19caea92b0c181c])) (.leaf (certificateNat [0xf44a71ba82c00000, 0x3662a000000331d3, 0x1eb5230b133ec966, 0xa000004bd8080000, 0x6a552a1818894f10, 0xe63b]))) (.leaf (certificateNat [0x4603591c2f59eda1, 0xbeccdf0d980c70d, 0x9403550000000000, 0x5187564116e7a11d, 0x300000000000af4e, 0x2946]))) (.branch (.branch (.leaf (certificateNat [0x628448e8ad776c08, 0x2044b5571ef2503c, 0xd1c51ef74a500000, 0xe6a59771004fd230, 0xda79cbe5ed4a7ca6, 0x846d])) (.leaf (certificateNat [0xf6aa92690a777526, 0x5fc415044762a826, 0xc483ee3ea996bd55, 0xea3e8258a661e70, 0x23a503646ba0000]))) (.leaf (certificateNat [0xfcb8c935e8794681, 0x75845af63754847c, 0xefc9518d08fbf583, 0xe19b45c3316b041b, 0x45b80ca1d74d06d9, 0xf025])))) (.branch (.branch (.branch (.leaf (certificateNat [0x24211902689b89ee, 0x2ad200b2961985bf, 0xfafae000003004a, 0x922b1a47937e9cc0, 0x3185345f12232c78, 0x9951])) (.leaf (certificateNat [0xa815b4fecd1e0868, 0x8641ea46e50f2101, 0x8ca332af7bc90a32, 0xeae08a980b663e13, 0xa800002fc42e70eb, 0x27af]))) (.leaf (certificateNat [0x6c01c2fd8dfc805c, 0xceeb66bd1d59a3f3, 0x84b38ec56728e3ec, 0x2abb2c283d339d39, 0xc0ed9cc00000b6c4, 0xf05c]))) (.branch (.branch (.leaf (certificateNat [0x35b20bf8dcaab485, 0xe3d3ab0d048b57a2, 0x547f0000057167, 0x790d47057540000, 0x89b4d7f828124762, 0x51a7])) (.leaf (certificateNat [0x30d652a47987c739, 0x2fc35bb02ceb9005, 0x34e1b71553b00000, 0xfec5d1d7b2c0e260, 0xde0d7ab59aae6242, 0xf89]))) (.leaf (certificateNat [0x34ae47e431000000, 0x51e06c1a3d783655, 0xa383be401bd5d1f6, 0xd8f034fc974c1817, 0x2800000cd90c28c4, 0x554d])))))
def rootHashSlotsPart44 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x3a9e10ae11c, 0x17863c694436338b, 0x4cb397f1a51bcbb9, 0xd89744932a3ebdca, 0xc70a603701b0372a, 0x6a5d])) (.leaf (certificateNat [0x3f9f4a39a0760506, 0x358e4f300aa2d49c, 0x48da6aba8380000, 0xdd18a46e91ea18ad, 0x70b648f624ceb20]))) (.branch (.leaf (certificateNat [0x47d82ef533237203, 0x70c16e6ee812b72a, 0x1275b4b01d144388, 0x9e84e8654b128a1b, 0xad2cd0f6043ab019, 0x4510])) (.leaf (certificateNat [0x11500800001ba4a9, 0x2ad374fec14fa50e, 0x75647d5d4bc932be, 0x19f1d57aa953256c, 0x951272aa154b2303, 0x7448])))) (.branch (.branch (.leaf (certificateNat [0x979f90e216970e92, 0xfca7fdb60160891c, 0x5e7395c57042f8f9, 0x9000006341071ad5, 0x5182986998231e2a, 0x382b])) (.leaf (certificateNat [0x9144619e1fa00000, 0xe00acf5a4fc0659c, 0x468570000001688d, 0xd00000325322cdf5, 0xd008684fc91b6756, 0xe857]))) (.leaf (certificateNat [0x1a3221d83c0ec945, 0xd127a9ef489015a5, 0xe5f6940800f15c78, 0x2000007eb2f679c6, 0xb581436dab26b120, 0x5668]))))
def rootHashSlotsPart45 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x35968ec6286a104a, 0xcec3c26f4976a942, 0xe0000058a0fa517a, 0x500000130a303801, 0xfa52828fd67f7a55, 0x8555])) (.leaf (certificateNat [0x75105a154c11e624, 0xc9d1068169c31a7a, 0x14667f3c5a, 0x0, 0x49d781dd26c0000, 0x515d]))) (.leaf (certificateNat [0xa6c9dd19c5a84586, 0x595aaa1f56793a46, 0xa000004d6d57e083, 0xae4940a9ffd3e0d, 0xc96a9354e15e0000, 0xe58]))) (.branch (.branch (.leaf (certificateNat [0x8d227a468d568086, 0xe60459db679ad479, 0x498fe7837020e8cb, 0x5f04e8a92b6f82a3, 0x1619a40754507890, 0x8e11])) (.leaf (certificateNat [0x990262a98d54c024, 0xb25083c69b, 0x1e0d975631e8841c, 0x7000000000011df6, 0xd79b991c62889710, 0x666d]))) (.leaf (certificateNat [0x9f8b1800000dc56c, 0x24ed8b534a8e3ed, 0x3686883f506f7207, 0x2587fd097ebb09a, 0xbc38f2dd86525cd8, 0x2a94]))))
def rootHashSlotsPart46 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x80000229f14ce703, 0xa7cf54000007d77c, 0xa00000f8a54ea3e0, 0x75c00a964bad268d, 0xd800000000000315, 0x8d8a])) (.leaf (certificateNat [0xf38158c202400000, 0x4340be4f280db15b, 0x5d8d76000007d277, 0x4c22b0923adf085f, 0xf51d0710e3738299, 0xa534]))) (.branch (.leaf (certificateNat [0xb7b1e5341407f58e, 0xb4cb82684105470, 0x2000001809680000, 0x300000000001603a, 0x5f2a43800000e27f, 0x8c7f])) (.leaf (certificateNat [0x400e2332817fe5b0, 0x10df758e435ae8f1, 0x430c9eaf0e87ccda, 0xff9ee679ff009f2, 0xbb6d8283ac4e0000, 0x5a17])))) (.branch (.branch (.leaf (certificateNat [0xe08032e80b7e2cd1, 0x6806cd0a0e3b0598, 0x510b0a0000017bee, 0x2d71f8000004e44, 0x7252aec000000000, 0xf921])) (.leaf (certificateNat [0x3e9cdc6d8f52cf88, 0xe2d4a6a4a7700000, 0x2234a7956174a812, 0x4d402f252d7914d5, 0xb1948ac208a1db3b, 0xb7a1]))) (.leaf (certificateNat [0xe158fb329658efe6, 0x23acb, 0xb6ee0c02ae700000, 0xae08eb1542e34d0f, 0xb000001be3eb983b, 0x8899]))))
def rootHashSlotsPart47 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xefa9d2820a2bb254, 0xf50021df1e98339e, 0xc9c3fb70a92bf8c6, 0x5ea98bac32b840ec, 0xabfd646ca14d90d2, 0x2a90])) (.leaf (certificateNat [0x5e9f8010b45f32a8, 0xf82849b4a2be84b7, 0xa4f30bc7b5be04ea, 0x5664d25fc44f0cca, 0x3e1c9b77edab26d6, 0x9781]))) (.leaf (certificateNat [0x8000004c98518b50, 0x3c04a5631a0705ec, 0x6000003504bdd85b, 0x8aa8308000018077, 0x78000010cd3a0ee5, 0x8a5e]))) (.branch (.branch (.leaf (certificateNat [0x6f4bc0e560f92c3c, 0x55dbb7bb17ca2022, 0xcf0f59c498f689ad, 0x3c789220c879ee5d, 0xfb20e6d121afe019, 0xffa6])) (.leaf (certificateNat [0x1ce343be177, 0x3751d1bf4fe00000, 0x6c6ae77a3d280000, 0xf8b0828936dc91d5, 0xaf79908e695516d6, 0x872f]))) (.leaf (certificateNat [0xc2c07989d4b40ba9, 0xa5d8dd9e62d11957, 0xf96b863e168d785b, 0xa26a635c575e7075, 0x8c64de1f51b484d6, 0x2bb2]))))
def rootHashSlotsPart48 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x7b53e0a9908d0780, 0x8000019affd00000, 0x17b257f379bb8499, 0x6be5acfd5a8c0000, 0xfd094d800000895a, 0xb123])) (.leaf (certificateNat [0x6fa678f5739b95c5, 0x80e89a9b6ed416d9, 0x3f4f7eb617a541b5, 0x69b21e8ebbc291cc, 0x6d53bf0e5032128]))) (.branch (.leaf (certificateNat [0x7bc29372b11b6034, 0x4c4c881c2d3b0118, 0xcf4a8a4f21a2100c, 0x760a7e3516de96cb, 0xaf8ad10691ef4566, 0xe629])) (.leaf (certificateNat [0x5e0be400001c08df, 0xc000007427a7a994, 0x20000093041e41b8, 0x61f7d6e8b4cdfca5, 0x2c290c584a18940f, 0xf040])))) (.branch (.branch (.leaf (certificateNat [0x13a43c000007b235, 0xc00001da94300000, 0x630695988635ab1, 0x5f2598e55c9d9a0, 0x5fa19ef8fd80000])) (.leaf (certificateNat [0x7eda9bf95dfaeb6e, 0xb99e2105fdd52e6, 0x6067707a51a91af8, 0x1000002a053d0016, 0xf1b052325d62af60, 0x3f9b]))) (.leaf (certificateNat [0x17cf4fea01c0ce7e, 0xb94125e4d6bef07f, 0x76e9c7853b8934a6, 0x7a825e3dcf3ba4a8, 0x3f0cfddb5f562a8c, 0x214c]))))
def rootHashSlotsPart49 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xc83482dda63551a4, 0x1e4d87c87186d06c, 0x17f19b4e4e424a8f, 0xaf9ab398a200000, 0x36e54ae6281a0000, 0x7867])) (.leaf (certificateNat [0x62b5e8d29b303256, 0x869401873fcd5a2d, 0x78cf2c4a03b6ecc4, 0xba47c8d3a27c02be, 0x9baa56a1a5d91a84, 0xe853]))) (.leaf (certificateNat [0xc14ed80000000000, 0x3624bf0cd3cb18e6, 0xc000003f7767906f, 0x87c2218000036cc1, 0xa8000030581b3333, 0x5f53]))) (.branch (.branch (.leaf (certificateNat [0xb8af57eca32f231c, 0xd35faa88d6683599, 0x8000006847fbb835, 0x7313eb450f33c00, 0x761cbd13d6a548c9, 0xc811])) (.leaf (certificateNat [0xcf56c20d8bd0a670, 0x45e85a0550dac959, 0xf5ca62c9b0b8e0ed, 0x8dd5954acdb3a9d1, 0xaa9aecd7d327b928, 0xb05b]))) (.leaf (certificateNat [0x8000031a4b01e1b8, 0x86176200000888af, 0x74f490d5775d18ca, 0x6220d050cd26f634, 0x7a65ad1ad7e53806, 0xa028]))))
def rootHashSlotsPart50 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0xbfa24a0edb38d34f, 0x800001badf5e53ba, 0x4760c4368cb77149, 0x1181833ad29a3035, 0xc3aa1c61a6d7cc29, 0x1719])) (.leaf (certificateNat [0x18342fe2b998622a, 0xcc6a39b81e41c15e, 0x6b21458f8685cd00, 0xaa02906b56766658, 0x4420074000019299, 0x8f40]))) (.branch (.leaf (certificateNat [0x3f9f43f6ad4, 0x3ec0940000015099, 0x8cef739b0e980000, 0x855b6fa0d3140c8f, 0x5ba3e629505662bf, 0x93a7])) (.leaf (certificateNat [0xc54325711acb33f4, 0x3cad786f6920c588, 0x40000000000219a1, 0x580e15ae13])))) (.branch (.branch (.leaf (certificateNat [0x87af91096d9c86d1, 0x6e5d7a3ac4ed8a2f, 0x6c49840861a9c11b, 0x1d6d5d6a35e1430, 0xa9187ee21d740000, 0x138])) (.leaf (certificateNat [0x29bc4c6e58a3eade, 0xe69934281a43118c, 0x54212fe082eb0920, 0xd861effd27fdc49c, 0xe6e3a19cd8682331, 0x1291]))) (.leaf (certificateNat [0xb3a32f014c600000, 0x35a12180691cf458, 0xacb24b58a9f1f0b7, 0x1b9b15b64858896a, 0x8eb2aca74a17090b, 0x7e68]))))
def rootHashSlotsPart51 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x80000354e7ce919c, 0x9e369fa51b3a2d3, 0x24022b2e27cb3043, 0x536913b9b988f2a9, 0xb02c7d13471c606c, 0x3180])) (.leaf (certificateNat [0x3e8f96697ee00000, 0x80000025178ca9fc, 0x19617cfb7ce67ac6, 0xdcbaa342da13366a, 0x1cf9e3f7514bee6f, 0xa87d]))) (.leaf (certificateNat [0x3554b800000, 0x69d3b8e322ef312a, 0x46f0f1e8b22ae8e3, 0x5ef08a5258aa6a6a, 0x469058f8ac1d84cd, 0xe816]))) (.branch (.branch (.leaf (certificateNat [0xebc281b2cac54f76, 0xc9e96cecbe2669cd, 0xc43095d07d8ba4ad, 0xc95b00624aba03f, 0x3854150000000000, 0x1c9c])) (.leaf (certificateNat [0x2b33ef69c83d4828, 0xe5e2225f2a0c23a7, 0x1e271ae54978b268, 0x7b213e3c4840000, 0xa0eca51742060000, 0x6a03]))) (.leaf (certificateNat [0xbda634a924e9493a, 0x3c64a5fee301a30c, 0x800000519985340c, 0x2fc64556d1e23ddb, 0x4842af9c052d5f15, 0x7d1b]))))
def rootHashSlotsPart52 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x235421b98a5d63c1, 0x69d016d060e14a, 0x8b8b5a1b65ae80c0, 0xd0000000000319c2, 0xb052e3912bab6e7, 0xec57])) (.leaf (certificateNat [0x2ab28178fe11664e, 0xbdebfbd8f504a31c, 0x958c5d80234e051d, 0x2479768000027608, 0x2ebab1a741639a7b, 0x3799]))) (.branch (.leaf (certificateNat [0x678d1ac8289ff0c1, 0xba4ed7891292620c, 0x8000000000071927, 0x9c78d7d9154f2d59, 0x5fbe557c9b3023b, 0xc160])) (.leaf (certificateNat [0xdd0b6a9991a0ef6f, 0x40000168fbf85404, 0xbb0002b196d09178, 0xdd92de69808228e0, 0x89dbdf6898cfd09b, 0x228])))) (.branch (.branch (.leaf (certificateNat [0x159ff400000, 0x29ea73d670e5b0c7, 0xb2a8440000000000, 0x2215570000027ed5, 0x1add9d57cbbffe94, 0x3915])) (.leaf (certificateNat [0x8d92bc00000c0925, 0x5228f200000f906a, 0xf046ca4537, 0x2000004dc5028619, 0xfe8a0d4000006cd8, 0xbaae]))) (.leaf (certificateNat [0x741232ad0e800000, 0x908f05200eb004f6, 0xdcd457a68060da51, 0xec41fa22b016ad61, 0x8b505c168be11b55, 0x54ae]))))
def rootHashSlotsPart53 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x6e17c59d2befee49, 0x2a96f8c86b1e5663, 0xf36b08594b3cdabb, 0x9e828b9db3ae509e, 0x5708f924e3a3c084, 0x3592])) (.leaf (certificateNat [0xae9b428d9b6631f9, 0x6ba3d1e88023393e, 0xcf8e0fcf264c14af, 0xac2137129517a8d9, 0xde383a3f650b7c38, 0xd97e]))) (.leaf (certificateNat [0x6accbd35f58c6c1f, 0x53dd34b053125370, 0xa706934f908e6260, 0xe3c0e64fb141fed3, 0x79fbf33065ab042e, 0xa002]))) (.branch (.branch (.leaf (certificateNat [0xee4d8b883055ec73, 0x7fa2ed6cd52f2056, 0x5f8147d240ff7219, 0x5b7295c3311d2d45, 0x703973f80ec29547, 0x242e])) (.leaf (certificateNat [0x8000021c8b7160dd, 0x4a43c40a91fcd7da, 0xf657ec603183227, 0xba03a5a9b3240000, 0x482a6e3d176ee67f, 0xab7c]))) (.leaf (certificateNat [0x443fb3ca0d4e0826, 0x7adff381269ce5a1, 0x9809b94e3be8027e, 0x7c86d26a488f6dda, 0x57e0c75322ea9b53, 0xc333]))))
def rootHashSlotsPart54 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x5e40f5ae0ec9e24e, 0x5de590b45e79954a, 0x7628dd4710364d5, 0x9ff821238ce9e262, 0x3d289d7249d48c5])) (.leaf (certificateNat [0x79416b6c1bd9d487, 0x408007e2482604a4, 0x9b514a73a0f4a307, 0x5af4c334d6e65249, 0x418214460d1f8308, 0x53b1]))) (.branch (.leaf (certificateNat [0x80000376d9b48e88, 0x3257e1d0350cf1e2, 0x6aeb0001b7703b97, 0x5a028800002218c, 0x10000002e4680000, 0x498])) (.leaf (certificateNat [0x7abe7bcd7579d652, 0x13605a2eb97a439d, 0x8b2b8252adf80000, 0xb38265c22231854c, 0x20000007c37cac5f, 0x403c])))) (.branch (.branch (.leaf (certificateNat [0x4738400000000000, 0x5ba1eef8d0ae270f, 0x63d2d68f5f7ae4d0, 0xc8a129a82e54fdb4, 0x4000002359de7ea7, 0xbe6d])) (.leaf (certificateNat [0x63285f4108edb155, 0x8000012add101a58, 0xe4c716fb1247a71, 0xb8f49a8000000000, 0x6722594e6fb9548]))) (.leaf (certificateNat [0xc70fd8dcbdd94106, 0xcb1f0cc33cf0d7c2, 0x8f766a9e9314c8fd, 0xede70c92aeba642e, 0x7fccf2a6cde9012c, 0xdb76]))))
def rootHashSlotsPart55 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x813f22bcfdf2316e, 0xcb4f5f2cdd5158a8, 0xbd417f407a733508, 0x32d6e9252f6b3cd0, 0xba84594bc8a58089, 0xe900])) (.leaf (certificateNat [0xea37b61571502c55, 0x5e06c3931c3a4715, 0x6e6f919a6757bf8, 0x40000003be65a660, 0x1a69ed171aa80536, 0x7560]))) (.leaf (certificateNat [0xc693a2617d6daa95, 0x120ceed4f80f19d4, 0x90e045932a000000, 0xb000005306bae4e3, 0xd8884013eb81bb5d, 0xc949]))) (.branch (.branch (.leaf (certificateNat [0x1b8d62144a4306f, 0xc000006e62300000, 0xc68aafb5b0d7b7d, 0x54c485819bc62671, 0x7b7088f2eb135603, 0x1f9c])) (.leaf (certificateNat [0x9a325700329748cd, 0x884cde2ecb60d141, 0xb22558b76fcf9382, 0xa227b52aa0c1711c, 0x252e427c64a1d16, 0x78b0]))) (.leaf (certificateNat [0x7d3ab9a1e3f9e041, 0xa31ada8852180765, 0x1e714c0335c7e55d, 0x3bba0ca8be800000, 0xf77b57a7de0c150b, 0x7912]))))
def rootHashSlotsPart56 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x815bd259bb2196d0, 0x3a101cdd2e10d270, 0x6346c6528a745c88, 0x9e6f52a0d3544f4, 0x5f17143d2640000])) (.leaf (certificateNat [0x700d09cd10e84088, 0x77ece07caee21b65, 0xf325a9523fcfe032, 0x9e241d1db0959069, 0xe00000000000cabc, 0xd2a3]))) (.branch (.leaf (certificateNat [0x152b76c850805c7, 0x3ee0ea304bf00000, 0x4b88c0a901098560, 0x19a0241944c892d6, 0xbba2308000005cb5, 0xbb81])) (.leaf (certificateNat [0x3c9d3c000001b444, 0x5dd62fee71300000, 0x617236e76e5b6d66, 0x1d5b254c1eb91931, 0x872cd09f537c2300, 0xbe73])))) (.branch (.branch (.leaf (certificateNat [0x2aaf2fccd8546612, 0x800000230ba00000, 0x422a5000003a3a8, 0xa272dabb21bc810a, 0xe03cb04948d77a23, 0xd141])) (.leaf (certificateNat [0xf9b18780cbab8672, 0x400000e53bd0a3eb, 0x558d291c59c544f1, 0xb480b535434b9025, 0x63638965c156ed45, 0x8168]))) (.leaf (certificateNat [0x11b347, 0x4c68d064b16f4795, 0x666554000000f581, 0xaac4a6c1170f9195, 0x938b91c97249165, 0x480e]))))
def rootHashSlotsPart57 : Packed := (.branch (.branch (.branch (.leaf (certificateNat [0x349d06e9eaff49cd, 0xc9205df831700000, 0xa4ece2ac2c0e951c, 0xf898d2a0312eac5d, 0xdfa0c7fa44ed26a4, 0x14b1])) (.leaf (certificateNat [0x21a02b9d34200000, 0xd74085a8e36e2af3, 0x44ea0e000ce6e56d, 0xb4f2b35f4e14c83d, 0x2101987ae5f9d21d, 0x8990]))) (.leaf (certificateNat [0x5a340800000ce587, 0x2323aeb6c2c3d55b, 0x18855b3e5e500000, 0x4d54080000, 0x652ecbe2d88a2d]))) (.branch (.branch (.leaf (certificateNat [0xbb3bab2a3fb3ed0e, 0xabc0ae4d2a165385, 0x85393063acf3d11, 0xfd5896790340000, 0x2fb2542692600000, 0xd250])) (.leaf (certificateNat [0xfcb9c5e65c8b1161, 0x951f3bc904c27825, 0x9e44745d94f62842, 0x690a0d820c8cd84, 0x4ee92b0604380000, 0x8e87]))) (.leaf (certificateNat [0xf80aa186ed4ae99, 0x3b46e1fc7261f9d1, 0x62043af73c31859d, 0x501a86111a33a58a, 0xc8692955489d4ee8, 0x1e4a]))))
def rootHashSlotsPart58 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3bc59b9f096, 0x391368a768de75fa, 0xb8e630e13c723b38, 0x69d8d6faa379c5eb, 0x66295dbd5f9f9a5b, 0x9e01])) (.leaf (certificateNat [0x279d047ed9c, 0x0, 0x90d5da8a18493ff, 0x98671d3331de41ee, 0xe8b3ac31d2a5a936, 0x989f]))) (.leaf (certificateNat [0x26622c0c799, 0x5accd47388, 0x2ee7630000000000, 0x3e01ca48c620f4b9, 0x1f749cfad421befd, 0x143e]))) (.branch (.branch (.leaf (certificateNat [0xc43f1ff24ebc83a6, 0x800000000007125b, 0x3d024747ef6e107, 0xda70cef15a780000, 0x310d9e1e33bfd1d, 0xd49a])) (.leaf (certificateNat [0x21234b510aa00000, 0xa4180fee4a32d880, 0x600000cb99239b01, 0x9ba05de4548acd68, 0xfeeb3c339871bc5f, 0x2a4e]))) (.leaf (certificateNat [0xcd422b94a8d9f54a, 0xd684dfc21a22a248, 0xc1437d0000037c51, 0xe6e3c95296e02902, 0x7802e7781e8ca39])))) (.branch (.branch (.branch (.leaf (certificateNat [0x62405e9ca655f682, 0x55e4332802546787, 0xf011be2a4a62010e, 0xaf49eb7f4718f13d, 0x52c53411472b2045, 0x6725])) (.leaf (certificateNat [0xf687380000000000, 0x2d8ee90e159ea774, 0x4000000000000000, 0x17e61b4cab8f8671, 0x3b09ee28ab3a419]))) (.leaf (certificateNat [0x52325b922f3586fa, 0x3fc39356a6c00000, 0xe4e8e61678e9da4b, 0x10000076927c9dd3, 0x377951e88490ab63, 0x7734]))) (.branch (.branch (.leaf (certificateNat [0x303b317c8e62cdfb, 0xaa63b4a6578962ce, 0x7c8b1d033114b0f6, 0xc7799e2f2326a885, 0xcc4aa223c0a05e69, 0xdd67])) (.leaf (certificateNat [0x44aad4193633cafe, 0xd85b000000784b1, 0x7b23105f3cad342f, 0x501aa62c313e2242, 0x25a3410850b7333f, 0x2b74]))) (.leaf (certificateNat [0x7c2580312a883557, 0x35969d204628c425, 0xc9d1b103177e422b, 0x74713561d5d03c4c, 0xd9f89458191f3118, 0x3946])))))
def rootHashSlots : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.branch rootHashSlotsPart0 rootHashSlotsPart1) (.branch rootHashSlotsPart2 rootHashSlotsPart3)) (.branch (.branch rootHashSlotsPart4 rootHashSlotsPart5) (.branch rootHashSlotsPart6 rootHashSlotsPart7))) (.branch (.branch (.branch rootHashSlotsPart8 rootHashSlotsPart9) (.branch rootHashSlotsPart10 rootHashSlotsPart11)) (.branch rootHashSlotsPart12 rootHashSlotsPart13))) (.branch (.branch (.branch (.branch rootHashSlotsPart14 rootHashSlotsPart15) (.branch rootHashSlotsPart16 rootHashSlotsPart17)) (.branch (.branch rootHashSlotsPart18 rootHashSlotsPart19) (.branch rootHashSlotsPart20 rootHashSlotsPart21))) (.branch (.branch (.branch rootHashSlotsPart22 rootHashSlotsPart23) (.branch rootHashSlotsPart24 rootHashSlotsPart25)) (.branch (.branch rootHashSlotsPart26 rootHashSlotsPart27) rootHashSlotsPart28)))) (.branch (.branch (.branch (.branch (.branch rootHashSlotsPart29 rootHashSlotsPart30) (.branch rootHashSlotsPart31 rootHashSlotsPart32)) (.branch (.branch rootHashSlotsPart33 rootHashSlotsPart34) (.branch rootHashSlotsPart35 rootHashSlotsPart36))) (.branch (.branch (.branch rootHashSlotsPart37 rootHashSlotsPart38) (.branch rootHashSlotsPart39 rootHashSlotsPart40)) (.branch (.branch rootHashSlotsPart41 rootHashSlotsPart42) rootHashSlotsPart43))) (.branch (.branch (.branch (.branch rootHashSlotsPart44 rootHashSlotsPart45) (.branch rootHashSlotsPart46 rootHashSlotsPart47)) (.branch (.branch rootHashSlotsPart48 rootHashSlotsPart49) (.branch rootHashSlotsPart50 rootHashSlotsPart51))) (.branch (.branch (.branch rootHashSlotsPart52 rootHashSlotsPart53) (.branch rootHashSlotsPart54 rootHashSlotsPart55)) (.branch (.branch rootHashSlotsPart56 rootHashSlotsPart57) rootHashSlotsPart58))))) 21)
def rootLinks := stateLookup rootHasEdges rootHashSeeds rootHashSlots 1470 6587 13
def rootSample : Nat × Nat := ((certificateNat [0x6426231888c062b, 0x402070201c08150d, 0x6170b05c4223188d, 0xd1508c5225050382, 0xb01c020b1482c580, 0x8c022518894783d0, 0x522b0d02c0215008, 0x390982c020d06034, 0x1503804231209470, 0x7842250101c040b, 0x838150986452190e, 0x825048342615160b, 0xe1108c781e0d0386, 0x488c2c3615098380, 0x541219188540c0e1, 0x26331a05462190b0, 0x191e0e8542e1e0e4, 0x182c68360301c30, 0x8e40c260482c0607, 0x464360281c140b14, 0x6231c0e82c1e188e, 0xe190cc2815088540, 0x60380a0d02894341, 0xe80a15188cc543a0, 0x582d148b4643a0d0]), 89)
def rootTags := dagTraceTags rootMask 89 (dagTagBases rootStock (certificateNat [0xb3fa27777ffff7ff, 0x1793475ecf99bcbb, 0x7bc0dcceefda0ff1, 0x659592b77f3a9979, 0xa2d5ccfc2e404e4f, 0x440698f3a1cd4f2, 0xe7c7bc85bf911781, 0x89e074908e278630, 0x3d94d9]) (certificateNat [0x815a03340d7995c7, 0x4791045c1a998cab, 0x8c0c8caab4a4b52, 0x4491aa9553208819, 0x96d6c49c27c0444e, 0x88e068ed3210d0f0, 0x4687bc05be95d681, 0x9d9569296219e30, 0x398459]) 89) 11 rootData
def rootCutsForPart0 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2aca45fe800d800, 0x2090000030e0000, 0x17f000000000000])) (.leaf (certificateNat [0x8004000080350000, 0x80030017a0078237, 0x13, 0x10130000]))) (.leaf (certificateNat [0x1400252234101fd, 0x3000000210021, 0x24cf0021, 0x2c002c300000002]))) (.branch (.branch (.leaf (certificateNat [0x209, 0x139, 0x2020000021800a8, 0x8b00000205])) (.leaf (certificateNat [0x3132700a10000, 0x100110000, 0x30d, 0x303913d0005]))) (.leaf (certificateNat [0x103014b00000000, 0x2800280, 0x3ca0100, 0x302000000000081])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1000000000000, 0x400000000000000, 0x42100000001, 0x63700000000])) (.leaf (certificateNat [0x20f244700120010, 0x220700010000, 0x20e24c70003, 0x122257700000000]))) (.leaf (certificateNat [0x2000210021, 0x244f002100000001, 0x1000100002417, 0x230008100040220]))) (.branch (.branch (.leaf (certificateNat [0x20b00003007021c, 0x20c000000013047, 0x49004900490649, 0x6001769])) (.leaf (certificateNat [0x480778834, 0x36807700000000, 0x216883688340000, 0x2710250416]))) (.leaf (certificateNat [0x6000600020003, 0x90006000000b5, 0x1050147, 0x1030004])))))
def rootCutsForPart1 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x700000007, 0x700000007, 0x41f540d0007])) (.leaf (certificateNat [0x415000400008835, 0x1388030007, 0x1000000001013, 0x807000000050091]))) (.leaf (certificateNat [0xa836010000200000, 0x10003120313, 0x2000000000382, 0x237001200120214]))) (.branch (.branch (.leaf (certificateNat [0x240000004f0005, 0x88030402120209, 0xc40e000800880088, 0xf])) (.leaf (certificateNat [0x1df98b7, 0x1000000000, 0x1df, 0x16000000100000]))) (.leaf (certificateNat [0x1c, 0x415000000000237, 0x5000004300000, 0x96000404940001])))) (.branch (.branch (.branch (.leaf (certificateNat [0xe000000060000, 0x10001, 0x300000027, 0x2f00000027])) (.leaf (certificateNat [0x7010d00258317, 0x9237900704872087, 0x2b5, 0x1028500000000]))) (.leaf (certificateNat [0x2000824890105, 0x200900000000, 0x0, 0x400080000]))) (.branch (.leaf (certificateNat [0x4c000c00000000, 0x800000000, 0x2089f0f0000000a, 0x80028090dfd841])) (.leaf (certificateNat [0x700028000, 0x601941700008004, 0x1025000000000000, 0x7000100020000])))))
def rootCutsForPart2 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x202000302020012, 0xa08f000000000014, 0x5020200030000, 0x80040000200f])) (.leaf (certificateNat [0x21000000000235, 0x2000000000633, 0x2221002100000000, 0x1000100010001]))) (.leaf (certificateNat [0x10081008102d1, 0x8100110091, 0x80008000804d8, 0xc2000000900090]))) (.branch (.branch (.leaf (certificateNat [0x437, 0x1c2090000, 0x0, 0x100000001])) (.leaf (certificateNat [0x12000000000036, 0x2802012600260003, 0x19013, 0x1033000000000033]))) (.leaf (certificateNat [0x7000001030102, 0x10270102012238a3, 0x6010291ab0106, 0x108f002601000100])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2300000000, 0x23900020003, 0x1000000000001, 0x70000000f])) (.leaf (certificateNat [0x8003011d83270103, 0xa80003108f942f, 0x105110f0206002d, 0x200000382808f]))) (.leaf (certificateNat [0xff40f0000, 0x922700000000, 0x228000000000000, 0x2000020000000a]))) (.branch (.branch (.leaf (certificateNat [0x30000000b101a, 0x2001c0000000a, 0xb0003000030af, 0x390f00050000])) (.leaf (certificateNat [0x42e080700078007, 0x800286088f048e, 0x9817008f00800486, 0x100000002f58277]))) (.leaf (certificateNat [0x210a7011d000c, 0x2000200020003, 0x9000600000017, 0x120012001a010d])))))
def rootCutsForPart3 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x5000000000001, 0xe6070000, 0x100000000, 0xc607000000000000])) (.leaf (certificateNat [0x10270000, 0x40700000000, 0x1105050100020103, 0x20010305210105]))) (.leaf (certificateNat [0x20622072006, 0x2f008100210008, 0xa204000000000000, 0x8000000000204]))) (.branch (.branch (.leaf (certificateNat [0x28f000f00000022, 0xa00f0009000b0288, 0x7, 0x2000300000021])) (.leaf (certificateNat [0x1840f701040157, 0x14001400120000, 0xd7001400030051, 0x10000400140000]))) (.leaf (certificateNat [0x2bf40ff00f0000, 0x2000200020002, 0x2000200001027, 0x4000000070001])))) (.branch (.branch (.branch (.leaf (certificateNat [0x800600000002400f, 0x22600270000, 0xfa00f0027, 0x8025000f00010007])) (.leaf (certificateNat [0x2000f000000a9, 0x16003f00060002, 0xe000000000002, 0x20c0000020c]))) (.leaf (certificateNat [0x808b001c0000808b, 0x10c201d00050000, 0x200880089, 0x2000200020008]))) (.branch (.leaf (certificateNat [0x200f000000000000, 0x0, 0xd00000002, 0x30010004])) (.leaf (certificateNat [0x200020024, 0x2700000000, 0x2003000000000000, 0x1000100000001])))))
def rootCutsForPart4 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0xf0001, 0x40104210000, 0x1d00040205, 0xb040500030013])) (.leaf (certificateNat [0x2f000710079007, 0x800750050000020f, 0xa00700020000, 0x80060002]))) (.leaf (certificateNat [0x14c3202120212021, 0x4c10000000000cb, 0x445100310030541, 0x445]))) (.branch (.branch (.leaf (certificateNat [0x220e0104015f0005, 0x2008200820080028, 0xa0209000a020e, 0xa020f000a000a])) (.leaf (certificateNat [0x809300800000, 0x147000080c30094, 0x13711270184, 0x3500000000]))) (.leaf (certificateNat [0x9203000401020000, 0x402000000000427, 0x402000000000203, 0x3002200041023])))) (.branch (.branch (.branch (.leaf (certificateNat [0x5620500040005, 0x1d0000, 0x1000500070013, 0x500000001000b])) (.leaf (certificateNat [0x5000000000095, 0x105000101030001, 0x287010000a500a5, 0x84000000000085]))) (.leaf (certificateNat [0x205700050000, 0x1132770024, 0x204f001200100032, 0x2000200002407]))) (.branch (.branch (.leaf (certificateNat [0x100020000203f, 0x1040004000001, 0xb000b0209000b, 0x4d4160c000b000b])) (.leaf (certificateNat [0x7000780070007, 0x8057000290170806, 0x805700000000, 0xa017800000000001]))) (.leaf (certificateNat [0x1000300000000, 0x80112f020c048c, 0xb7018501820088, 0x2000000010002])))))
def rootCutsForPart5 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1000200018239, 0x801f00000200, 0x3001200000000, 0x840f80070200001e])) (.leaf (certificateNat [0x22001200020001, 0x1006f00220002, 0x313803701430022, 0x10011000000310]))) (.leaf (certificateNat [0x4000000000000, 0x2000000000637, 0x501000000000000, 0x1050200010005]))) (.branch (.branch (.leaf (certificateNat [0x860e920b, 0x2820a00000000, 0x0, 0x20000])) (.leaf (certificateNat [0xa400000092, 0xa01700070000a087, 0xb0b0b780a40000, 0x20a7003200b600b1]))) (.leaf (certificateNat [0x0, 0x14002400000000, 0x4000000000405, 0x287000400040080])))) (.branch (.branch (.branch (.leaf (certificateNat [0x25002300000000, 0x40000, 0xa03f000200000005, 0x32000000000000])) (.leaf (certificateNat [0x18900210083a2a7, 0xa3000200030000, 0x2000000000023, 0x6922700230000]))) (.leaf (certificateNat [0x88008c002c0006, 0x1000013270088, 0x31700090000, 0x1000000000000]))) (.branch (.leaf (certificateNat [0x11f00000085, 0x31907700008104, 0x2120000000a, 0x212])) (.leaf (certificateNat [0x2000000060016, 0x800580050002, 0x803900010000, 0x8013000004010000])))))
def rootCutsForPart6 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x30000000000000, 0x1000002390000, 0x1000010002, 0x1400010003])) (.leaf (certificateNat [0x7000000040015, 0x5020500000016, 0x6138210000, 0x380670001]))) (.leaf (certificateNat [0x110000800080559, 0x1002700000000, 0x54005200000000, 0x45904700000111]))) (.branch (.branch (.leaf (certificateNat [0x209, 0xb000900090304, 0x20436826f0009, 0x20000200010002])) (.leaf (certificateNat [0x10a700140000, 0x30073807013f0186, 0x1008f20a72087, 0x20105b8041107]))) (.leaf (certificateNat [0x1bf00830000, 0x8700000005, 0x80af000700000007, 0x1bf00830000])))) (.branch (.branch (.branch (.leaf (certificateNat [0xf000000070013, 0x20000842f0800, 0x9029000000000000, 0x2e000000000000])) (.leaf (certificateNat [0x8407000000020000, 0x200000002, 0x3b582378017, 0x1028500000000]))) (.leaf (certificateNat [0x85000800000000, 0x8500000000, 0xe45f0000204102a5, 0x100020002045f]))) (.branch (.branch (.leaf (certificateNat [0x883700000226, 0x1027021a00000000, 0x13a81f000e0000, 0xa000000000000])) (.leaf (certificateNat [0x7000710079807, 0x286008f048f042f, 0x8f000104070080, 0x100994758041007]))) (.leaf (certificateNat [0x116018c010a0002, 0x600000104050e, 0xb00f000c0102010f, 0x50e000e009d000f])))))
def rootCutsForPart7 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x62f00020002003f, 0x2000000010002, 0x40100020002, 0x1000100010000])) (.leaf (certificateNat [0x503002100000021, 0x1000000000402, 0x405840500030021, 0x5000000000000]))) (.leaf (certificateNat [0x221000000000000, 0x33002000000000, 0x2200120012221, 0x421000100040000]))) (.branch (.branch (.leaf (certificateNat [0x45d0000004c0002, 0x9, 0xe00000000, 0x6000100020002])) (.leaf (certificateNat [0x936893600000016, 0x11600b601160036, 0x50002801bc89b, 0x80601170000401f]))) (.leaf (certificateNat [0x50700100012, 0x520000005000000, 0x8050800200020, 0x586002b002a0008])))) (.branch (.branch (.branch (.leaf (certificateNat [0x400e00000003, 0x260f022620070016, 0x20070003a0070000, 0xa01f0000060e0226])) (.leaf (certificateNat [0x4449500b680a4, 0x14001004940004, 0x8015003400b40016, 0x1000400070000]))) (.leaf (certificateNat [0x115000000000108, 0xb42f010a0004, 0x888f98030008011d, 0x200a000002840082]))) (.branch (.leaf (certificateNat [0x401820f0000, 0x1000000070000, 0x15005, 0xc917700008207])) (.leaf (certificateNat [0x32000400010000, 0x202520070000, 0x3000000000005, 0xa017])))))
def rootCutsForPart8 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x20900000000, 0x102900000000, 0x18002800000000, 0x20502020000])) (.leaf (certificateNat [0x2801700000000, 0x500700000003, 0x20f002f00070016, 0x2f042700070000]))) (.leaf (certificateNat [0x200020008, 0x3001a000a0000, 0x61c649000c04ce, 0x251006100010001]))) (.branch (.branch (.leaf (certificateNat [0x2a0000000000000, 0x20e0000, 0x60000000000, 0x2000000000])) (.leaf (certificateNat [0x20017b1673800, 0x203f00ad000000ab, 0x900080b8e7, 0x8100890080]))) (.leaf (certificateNat [0x286230102, 0x501000000000001, 0xaf000100050000, 0x582030200000000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3001200000002, 0x200000001, 0x20000000f0430, 0x1000f00010003])) (.leaf (certificateNat [0x35fd277, 0x303000002000000, 0x1dd02000000, 0x25000e80000]))) (.leaf (certificateNat [0x23000000020013, 0x200030000, 0x10021233f0025, 0x2027000000010002]))) (.branch (.branch (.leaf (certificateNat [0x9000000000000, 0x9000012a50000, 0x5c2168a00000009, 0x70c068000000000])) (.leaf (certificateNat [0xa300000001, 0x14001700000000, 0x8e9013, 0xaa000000018003]))) (.leaf (certificateNat [0x4041401a10000, 0xff, 0x38e00000016, 0x451000000000000])))))
def rootCutsForPart9 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x206c20f0000, 0x1, 0x204020200000220, 0x263000000010000])) (.leaf (certificateNat [0x4558050501, 0x180470001, 0x3000000050001, 0xb06705058a070000]))) (.leaf (certificateNat [0x3000200010016, 0x116000700010017, 0x1060003232f0106, 0x20000000200000]))) (.branch (.branch (.leaf (certificateNat [0x2e0000, 0x2000a02200000, 0xa0000, 0x1e0000])) (.leaf (certificateNat [0x19f10a720270036, 0x7000000000000, 0x7000100070000, 0x3825000700aa00a7]))) (.leaf (certificateNat [0x4275205, 0x20500140404, 0x24000000250000, 0x20d001600070214])))) (.branch (.branch (.branch (.leaf (certificateNat [0x20e02f0001800e, 0x266, 0x861f, 0x43e00200021])) (.leaf (certificateNat [0x406002f000100a7, 0x307000000000000, 0xf0101, 0x83008130070037]))) (.leaf (certificateNat [0x2317000900000001, 0x0, 0xb227048700010001, 0xb000100010201]))) (.branch (.leaf (certificateNat [0x401, 0x519000100000000, 0x1000100010001, 0x808500080484])) (.leaf (certificateNat [0x407000100000000, 0x433001400000407, 0x4000010050002, 0x601c4070000])))))
def rootCutsForPart10 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x220000002b0003, 0x40002, 0x206821f0006000f, 0x10000])) (.leaf (certificateNat [0x86230000, 0x22000000230000, 0x7000000010003, 0x3002f44050006]))) (.leaf (certificateNat [0x1000000028877, 0x452000000108855, 0x1003000388530007, 0xc3000100050090]))) (.branch (.branch (.leaf (certificateNat [0x2000000610001, 0x45800600000, 0x5000100030000, 0x2005b00000001])) (.leaf (certificateNat [0x1011b38860001, 0x1013b00000133, 0x20092, 0x8f20a700161106]))) (.leaf (certificateNat [0x3008f00070000, 0x1000000000207, 0x85000100010407, 0x80008f000f008f])))) (.branch (.branch (.branch (.leaf (certificateNat [0x25000004350000, 0x8024000000000000, 0x7000000040414, 0x5020500000016])) (.leaf (certificateNat [0x4a201020000, 0x1000004870000, 0x487010b010701a3, 0x20a3000300000415]))) (.leaf (certificateNat [0xb00700028000000e, 0x3007000e0000, 0x499248f00008004, 0x1000100010000]))) (.branch (.branch (.leaf (certificateNat [0x8cebf002800a8, 0x202170000, 0x1000000000, 0x20900000004001a])) (.leaf (certificateNat [0x847f001400120002, 0x6910000000004f9, 0x17f00ef04010010, 0x11001301138157]))) (.leaf (certificateNat [0x2000020870002, 0x8f0000a017000e, 0x9200120006259f, 0x1600020000])))))
def rootCutsForPart11 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x3000000010001, 0x400f0000, 0x60600020207, 0x78607])) (.leaf (certificateNat [0x100, 0x81230001, 0x803b00000104, 0x16000000000000]))) (.leaf (certificateNat [0x601, 0x42400000420, 0x21, 0x201700000000]))) (.branch (.branch (.leaf (certificateNat [0x40000, 0x2500000002, 0x160007001c0024, 0x10c021e0288020d])) (.leaf (certificateNat [0x40f70104015f0000, 0x1100170017, 0x400040010, 0x10015000000d6]))) (.leaf (certificateNat [0x820600020016, 0x200020002, 0xa0000000a0002, 0xf040f0002b007])))) (.branch (.branch (.branch (.leaf (certificateNat [0x1, 0x13, 0x5000000028007, 0x300600070003a007])) (.leaf (certificateNat [0x296003700000000, 0xb2000000950006, 0x8024000080043025, 0x34000000008002]))) (.leaf (certificateNat [0x24be000080040000, 0x12000200800000, 0x208702840286208f, 0x202a4bf208f0003]))) (.branch (.leaf (certificateNat [0xc20d000000000000, 0x400000000, 0x4001000100000000])) (.leaf (certificateNat [0x3007000000000000, 0xb005000200270001, 0x800700000000, 0x200020467f027])))))
def rootCutsForPart12 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x202000000000000, 0x284af02040003, 0x28000000000000, 0xb00000000001a])) (.leaf (certificateNat [0x104015f00020080, 0xb0000200d7847f, 0x857f0104015f0015, 0x102010400020143]))) (.leaf (certificateNat [0x12000000020873, 0x200010003, 0x2006301080150, 0x144086500010003]))) (.branch (.branch (.leaf (certificateNat [0x1fd00000000, 0x5000000140000, 0xff0001, 0xfd010000030012])) (.leaf (certificateNat [0x102000000a20000, 0x11270001008e00a7, 0x83000001a1, 0x18c18a500070087]))) (.leaf (certificateNat [0x79e07cf00070003, 0x0, 0x100050301220000, 0x102010201020004])))) (.branch (.branch (.branch (.leaf (certificateNat [0x7000000040003, 0xfa21f0006, 0x2100000000, 0x1000100000239])) (.leaf (certificateNat [0x11009712a70000, 0x100110005, 0x512b700000005, 0x87000000130001]))) (.leaf (certificateNat [0x407204f, 0x135396721050000, 0x88208ff00f2125, 0x10000]))) (.branch (.branch (.leaf (certificateNat [0x199382f0009, 0x826f0008, 0x0, 0x9000000680028])) (.leaf (certificateNat [0xe388160115001f, 0xeb00000000, 0x160001802b0000, 0x12011f58060002]))) (.leaf (certificateNat [0x102010601a90080, 0xa900a800020003, 0xa020205bf018d, 0x11201160002])))))
def rootCutsForPart13 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4000700020000, 0x100000000060b, 0x2000200000000, 0x80100040007])) (.leaf (certificateNat [0x52501200120, 0x10600000000, 0x20000200220010, 0x111219021]))) (.leaf (certificateNat [0x803700070000, 0x200000000, 0x3000200160000, 0x17012000020306]))) (.branch (.branch (.leaf (certificateNat [0x2000000000002, 0x22000410230002, 0x60002, 0x288029b00061007])) (.leaf (certificateNat [0x20a720872007b0a7, 0x10000000f00a8, 0x22125f9270107, 0x35f8277d8178126]))) (.leaf (certificateNat [0x200240000, 0x42af001600270014, 0x14001400000005, 0x294429d00a40010])))) (.branch (.branch (.branch (.leaf (certificateNat [0x61b00000010e01f, 0x10, 0x34000200000010, 0x80360002001e0024])) (.leaf (certificateNat [0x78007003d0000, 0x2f000f0007, 0x10793070001, 0x2af00270007]))) (.leaf (certificateNat [0x28c248e002800ad, 0xa4020800000000, 0xaf000e20870016, 0x2892087]))) (.branch (.leaf (certificateNat [0xb2000000000000, 0x1117000000370015, 0x2201d00101160000, 0x1000000000000])) (.leaf (certificateNat [0x3001847f00008207, 0x2a23f, 0x7000000000027, 0xa22700040002])))))
def rootCutsForPart14 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x40f040f0000, 0x7000000000000, 0x2f000000070000, 0xf820f0022])) (.leaf (certificateNat [0x105000108250000, 0x1104110021cfa7, 0x10500000000, 0xce97002100a10104]))) (.leaf (certificateNat [0x22700803366, 0x3002200000000, 0x20f40024, 0x22000300220012]))) (.branch (.branch (.leaf (certificateNat [0x1000102210000, 0x3000000020001, 0x42900010004])) (.leaf (certificateNat [0x184017f00050000, 0x8084ff202021a1, 0x80ff0094000080ff, 0x1a10184015f0000]))) (.leaf (certificateNat [0x2810f2007a00f, 0x1000000af0027, 0x989f5805200f0017, 0x6170084])))) (.branch (.branch (.branch (.leaf (certificateNat [0x3e00000000, 0x27000000000000, 0x2f0000, 0x250000])) (.leaf (certificateNat [0x5000500000189, 0x103000000870000, 0x189a2b70105, 0x13b002100a10015]))) (.leaf (certificateNat [0x3dd000800080008, 0xc1000100020001, 0x400451, 0x5000100050001]))) (.branch (.branch (.leaf (certificateNat [0x226228f101a0002, 0x2a8f00032087228b, 0xc8f1f02880226, 0x20000031b])) (.leaf (certificateNat [0x20b82700008105, 0x4003d0120, 0x1002e89070024, 0x1049377d806]))) (.leaf (certificateNat [0x30070208000a0012, 0x611c40702040000, 0x8227000000000000, 0x21000000000002])))))
def rootCutsForPart15 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x4040500000411, 0x413000000010043, 0x1004504110401, 0x226842f0405])) (.leaf (certificateNat [0x3000220230000, 0x2020253720250001, 0x1000100020001, 0x4000300002027]))) (.leaf (certificateNat [0x5cf210000800000, 0x587, 0x2000200800000, 0x1000102912237]))) (.branch (.branch (.leaf (certificateNat [0x20002000e0003, 0x200e040e200f000e, 0x209f64f, 0x30670000])) (.leaf (certificateNat [0x11491370006010d, 0x20270016011d0115, 0x11f923790070027, 0x107000200000000]))) (.leaf (certificateNat [0x104000500850080, 0xa250f000d, 0x80008050a0502, 0x2a317000e0102])))) (.branch (.branch (.branch (.leaf (certificateNat [0x200720072007a807, 0x20070000060f0226, 0x800f0001900d6804, 0x100000000])) (.leaf (certificateNat [0xf5d277d007, 0x28500000000, 0x1f502000200, 0xf7021400a00000]))) (.leaf (certificateNat [0x8700000001, 0x19b000000800080, 0x104010f00800000, 0x3828802]))) (.branch (.leaf (certificateNat [0x10002000431, 0x49d00000000, 0x103000100000000, 0x50010400000000])) (.leaf (certificateNat [0x12, 0x17003500000010, 0x3280360002, 0xc413000400040000])))))
def rootCutsForPart16 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x20cf021a02a8, 0xd409205f208f021c, 0x20e, 0x22a0000])) (.leaf (certificateNat [0x90070000, 0x700018007, 0x801700000000, 0x213d0070000]))) (.leaf (certificateNat [0x1440000000003c2, 0x102c700070003, 0x5000c002450001, 0x8254f00050005]))) (.branch (.branch (.leaf (certificateNat [0x2020203001a0000, 0x20300000099001c, 0x480649010c001d, 0x20e82ff00480048])) (.leaf (certificateNat [0x3d00130001803b, 0x15001100118017, 0x13000000121317, 0x1107000001030307]))) (.leaf (certificateNat [0x10b018900020982, 0x90201030112, 0x287892701170000, 0x2028600000000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x4000000, 0x2100200000, 0x2000000210000, 0x1f000000000000])) (.leaf (certificateNat [0x32001005110100, 0x244720470027b067, 0x100010000020f, 0xd0072125003d3147]))) (.leaf (certificateNat [0x323023000040004, 0x42119210021, 0x2300000000, 0x2000200120000]))) (.branch (.branch (.leaf (certificateNat [0x1527021a00000000, 0x70c000000000000, 0x4a004802280000, 0xdf12af0048])) (.leaf (certificateNat [0x6a82700001027, 0x3000300070002, 0x150000001430b7, 0x87881388020001]))) (.leaf (certificateNat [0x4f9c47f0043, 0x0, 0x400040100080489, 0x1bd])))))
def rootCutsForPart17 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1404, 0x102d00050005, 0x4001c00240000, 0xc00000016000f])) (.leaf (certificateNat [0x115a9700050001, 0x4270c8700130000, 0x105118f170481, 0x15050701010000]))) (.leaf (certificateNat [0x413000200010002, 0x513000200000003, 0x3001000010010, 0x1000304140003]))) (.branch (.branch (.leaf (certificateNat [0x480000, 0x1000804590000, 0x1000100020001, 0x1000100010000])) (.leaf (certificateNat [0x8a6000401960002, 0x87001400000016, 0x106110700070001, 0xa4008300aa01a6]))) (.leaf (certificateNat [0xc460c00b20000, 0x40c00000000, 0xc0000, 0x14000c00100214])))) (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x27000700050807, 0x880400050000])) (.leaf (certificateNat [0x2010700030201, 0x21b50005, 0x10000, 0x29320a300010000]))) (.leaf (certificateNat [0x3000000030208, 0x8000300080005, 0x8000020482048e, 0x200a237000a0002]))) (.branch (.leaf (certificateNat [0x0, 0x85004100800000, 0x82170000208c, 0x200])) (.leaf (certificateNat [0x30000400020000, 0x3900000000, 0x1000000000, 0x41b000200170015])))))
def rootCutsForPart18 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x840f840b, 0x842b00000000, 0x402000000000000, 0xb00000000])) (.leaf (certificateNat [0x30013000120d7, 0x1204700310000, 0x3002f84030025, 0x86070003]))) (.leaf (certificateNat [0x99000000000914, 0x80608c60001, 0x5400d3004000d0, 0x884d0000000700cf]))) (.branch (.branch (.leaf (certificateNat [0x1040000000000, 0x86370000, 0x4000000, 0x1000100490000])) (.leaf (certificateNat [0x1, 0x3208700051027, 0xa8060007, 0x9600000000]))) (.leaf (certificateNat [0x1007049f00001487, 0x6000000061807, 0x2000600040002, 0x102000001039207])))) (.branch (.branch (.branch (.leaf (certificateNat [0x7000000000007, 0x2264405000f0000, 0x1061700000000, 0x10000])) (.leaf (certificateNat [0x4048400010082, 0x10000048f, 0x10f00800000018b, 0x20382812f0104]))) (.leaf (certificateNat [0xa61900000001, 0x800000000, 0xa01700080001, 0x202000a00120000]))) (.branch (.branch (.leaf (certificateNat [0x2180028dfaf010c, 0xa000000000018, 0xc000000090000, 0xa8000000000000])) (.leaf (certificateNat [0x2028000100694, 0x81570000017700e7, 0x1200100090001c, 0xa136010000010057]))) (.leaf (certificateNat [0x102000000080012, 0x10d000000080002, 0x1a0006a01f, 0x86001a0000])))))
def rootCutsForPart19 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1000000040002, 0x4000100000006, 0x800486050207, 0xb00300030000])) (.leaf (certificateNat [0x22000000230000, 0x913f002500000002, 0x20002000200335, 0x411050201200000]))) (.leaf (certificateNat [0x10b800480200130, 0x1012100000000, 0xb227010b00010002, 0x407]))) (.branch (.branch (.leaf (certificateNat [0x700002007, 0x61e420d2007, 0x436000000000000, 0x20400000000])) (.leaf (certificateNat [0x55f845f00100000, 0x713000000000000, 0x15040000040010, 0x4f000000cf0000]))) (.leaf (certificateNat [0x80280001, 0x200020006000e, 0x2a01700000008, 0x1000200000001])))) (.branch (.branch (.branch (.leaf (certificateNat [0x803400000226, 0x25843e80040000, 0x16800700000005, 0x13b802])) (.leaf (certificateNat [0x294909f00020002, 0x1008400040000, 0x80808097008d84bf, 0x80000000a0]))) (.leaf (certificateNat [0x208d008d000c0002, 0xa09f00080008, 0x9c00000018, 0x2017000500002087]))) (.branch (.leaf (certificateNat [0x1000000000000, 0x0, 0xc20f000000010000, 0x1000000000000])) (.leaf (certificateNat [0x1007000000030000, 0x1, 0x2002700020027, 0x2000010270002])))))
def rootCutsForPart20 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x220ee20f04050001, 0x0, 0x600, 0x24700000000])) (.leaf (certificateNat [0xd80104358215d007, 0xc5000004a084df, 0x5df008000810000, 0xdf00800000]))) (.leaf (certificateNat [0x50005045104c1, 0x61006138610011, 0x60000000020000, 0x60010400010003]))) (.branch (.branch (.leaf (certificateNat [0xa000a00030208, 0x226837f0005, 0x2260000, 0x22c010200000000])) (.leaf (certificateNat [0x88a3010300030013, 0x1a200020000008e, 0x1b1093601060027, 0x92000001f80000]))) (.leaf (certificateNat [0x6100700000006, 0x383028b, 0x102000000000203, 0x1000200000003])))) (.branch (.branch (.branch (.leaf (certificateNat [0x22684030000, 0x86070000, 0x86230000, 0x22000000230000])) (.leaf (certificateNat [0x14002402850000, 0x20270004000700a7, 0x7000400000025, 0x87500500070001]))) (.leaf (certificateNat [0x407204f00132017, 0x2337000000000000, 0x111016000100310, 0x20072047b0670030]))) (.branch (.branch (.leaf (certificateNat [0x21a068000000000, 0x130f021c000c000c, 0x177, 0x9020900090000])) (.leaf (certificateNat [0xff00f78816, 0x6868213d806002f, 0x114001707020000, 0x70a0000068c841b]))) (.leaf (certificateNat [0x3000200160001, 0x102000200000106, 0x18e0002000010a5, 0x852b013d0106018e])))))
def rootCutsForPart21 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x47e801827f, 0x2000000000007, 0x60f0004, 0x60d0000])) (.leaf (certificateNat [0x5110014, 0x414000000000503, 0x17000000000017, 0x527010601150000]))) (.leaf (certificateNat [0x321000100030001, 0x20002005350020, 0x120000000010000, 0x104000000008126]))) (.branch (.branch (.leaf (certificateNat [0x2000000000000, 0x862a0000, 0x0, 0x4000002020000])) (.leaf (certificateNat [0x10000208500a8, 0xa820a70003a087, 0x813600000000000f, 0xb601a101a0019b]))) (.leaf (certificateNat [0x4a7048f00850025, 0x2008400000000, 0x500140217, 0x5802438250007])))) (.branch (.branch (.branch (.leaf (certificateNat [0x22000300020023, 0xa02f000080360000, 0x2200030000, 0x80240000e02f0007])) (.leaf (certificateNat [0x11000200000004, 0x200020000030f, 0x307113f0003, 0x2700270001002b]))) (.leaf (certificateNat [0x28890af0001, 0x9e000800000189, 0x8f000200800000, 0x104110f00050000]))) (.branch (.leaf (certificateNat [0x12001400000000, 0x2350010, 0x4112431, 0x1095041400000000])) (.leaf (certificateNat [0x1000200000003, 0x5820300020016, 0x2000000020002, 0x407040704030003])))))
def rootCutsForPart22 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2130000001e, 0x23a001000000000, 0x700000000, 0x40000001f0007])) (.leaf (certificateNat [0x2000300000000, 0x101010500000011, 0x108230000, 0x101000200030013]))) (.leaf (certificateNat [0x4c1000000a700cf, 0x508055845, 0x200000020, 0xb867000000208e47]))) (.branch (.branch (.leaf (certificateNat [0x63700200000, 0x200000000, 0x20000000000002, 0x209])) (.leaf (certificateNat [0x1000001000105, 0x115990600000027, 0x8092fff82701fd, 0x80a301a0000080b3]))) (.leaf (certificateNat [0x2100a100020003, 0x400060002802f, 0x107001100020000, 0x3000200020000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x842f0000, 0x2f000000000000, 0x802300000000])) (.leaf (certificateNat [0x200000003030200, 0x20a00000000021b5, 0xa700000015, 0x81201701040117]))) (.leaf (certificateNat [0x401000804000002, 0x8, 0x40000040008050f, 0x48c04850008048a]))) (.branch (.branch (.leaf (certificateNat [0x9800000000001a, 0x208700000002000c, 0x1281700050000, 0x1c7e9f000c0000])) (.leaf (certificateNat [0x104000000000035, 0x2e91470101010d, 0x4003c00010100, 0x105110500000104]))) (.leaf (certificateNat [0xd801851d030cb10f, 0x1027f20f, 0x20802280000, 0x201700000405])))))
def rootCutsForPart23 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x203, 0x102050000, 0x61000000000000, 0x421000000000000])) (.leaf (certificateNat [0x8011800580210131, 0x2203121, 0x220330000, 0x2000100210012]))) (.leaf (certificateNat [0x2021272100410041, 0x2001200120012001, 0x2001202120012000, 0x225222720212001]))) (.branch (.branch (.leaf (certificateNat [0x280004, 0x200020006000e, 0x2201e00020003, 0x2001600020001])) (.leaf (certificateNat [0x14409700160896, 0x1007000000959087, 0x114011458171007, 0x106000600000000]))) (.leaf (certificateNat [0x413a700000502, 0x391000100850000, 0x8000010000, 0x2000700010001])))) (.branch (.branch (.branch (.leaf (certificateNat [0x11061f0014, 0x6823f00140000, 0x800f000080160005, 0x821f0000800f0000])) (.leaf (certificateNat [0x5497008400000003, 0x8700010004, 0x21400170081, 0x17001500350001]))) (.leaf (certificateNat [0x86070000, 0x8004810000, 0x1058300020282, 0x484000000820003]))) (.branch (.leaf (certificateNat [0x20401020000, 0x0, 0x82330004, 0x502000000000002])) (.leaf (certificateNat [0x22000200230032, 0xa007000080360000, 0xe007000000220000, 0x213d01780240000])))))
def rootCutsForPart24 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x1a00000000000b, 0x1009001c02020203, 0xc100d02030000, 0x100000239c20f])) (.leaf (certificateNat [0x217901700000607, 0x12000000020010, 0x8017000500068437, 0x8417900700009007]))) (.leaf (certificateNat [0x1000500000000, 0x130001005b0001, 0x45005100000003, 0x541045125410045]))) (.branch (.branch (.leaf (certificateNat [0xec008c, 0x3ff00000000, 0x14000000fe0080, 0xef00000000])) (.leaf (certificateNat [0x1800000a0b30000, 0x216700050000a0a3, 0x8000ae90e70184, 0x90008000020001]))) (.leaf (certificateNat [0x102000000810002, 0x1060103010f0182, 0x21702870117, 0x30002210f0002])))) (.branch (.branch (.branch (.leaf (certificateNat [0xfe20f0024, 0x5, 0x3000004210000, 0x6000400000000])) (.leaf (certificateNat [0xf7000020050000, 0x200120000, 0x10a7010401570310, 0x510a5000001df]))) (.leaf (certificateNat [0x2227000400010000, 0x2a87700020002, 0x1000000110000, 0x2047000000000004]))) (.branch (.branch (.leaf (certificateNat [0x2037221f100a100a, 0x0, 0x9020900090000, 0x320f000304870009])) (.leaf (certificateNat [0x1017000000000000, 0x8b18b30014, 0x14101700000000, 0x10000008f9807]))) (.leaf (certificateNat [0x89050d033f00b7, 0x2000800010008, 0x800020000, 0x80121])))))
def rootCutsForPart25 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x12f, 0x802000000000, 0x1000500000014])) (.leaf (certificateNat [0x12004220427, 0x124002000200427, 0x20002000000020, 0xff056700200020]))) (.leaf (certificateNat [0x2026002300030012, 0x2227002400030002, 0xb937000400020007, 0x20500040182]))) (.branch (.branch (.leaf (certificateNat [0x30002000a0012, 0xf00020008000e, 0x5000e00030000, 0xc0000000a])) (.leaf (certificateNat [0x4000001000834, 0x1025000400060036, 0x16202700000005, 0xb000b0a8b7]))) (.leaf (certificateNat [0x85000000000295, 0x2050014, 0x200000005, 0x61e064f00050005])))) (.branch (.branch (.branch (.leaf (certificateNat [0x802f800400210000, 0x6000400020000, 0x32000400010000, 0xf000000070000])) (.leaf (certificateNat [0x18900000007, 0x8700000007, 0x700000007, 0x7000000070000]))) (.leaf (certificateNat [0x400000100002317, 0x1000104000000, 0xc0002000a0001, 0x100484248e0001]))) (.branch (.leaf (certificateNat [0x2800682, 0x80008100020000, 0x8000c1000001df, 0x47009000000085])) (.leaf (certificateNat [0x1002300000000, 0x7000200020001, 0x8020000100040000, 0x10001])))))
def rootCutsForPart26 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x202000002200000, 0x27f00000000, 0x214000000000000, 0x3f])) (.leaf (certificateNat [0x1061702020003, 0x10000, 0x25000002350000, 0x8024000000000000]))) (.leaf (certificateNat [0x5ed7004408470002, 0xcf001200080052, 0x8cf06c3000000a7, 0x8f5f04c0000000a7]))) (.branch (.branch (.leaf (certificateNat [0x1000300120000, 0x43045000000002, 0x45000100030002, 0x212028802090044])) (.leaf (certificateNat [0x28a7000320870001, 0x18b19370000008e, 0x2000001f7, 0x1fd0102]))) (.leaf (certificateNat [0x24f002300270207, 0x1000100000207, 0xaf20a700030022, 0xfa00f00870027])))) (.branch (.branch (.branch (.leaf (certificateNat [0xfe20f0000, 0x2100000000, 0x823900000005, 0x1d00010001])) (.leaf (certificateNat [0x85a3010600270022, 0x22000000040003, 0x2960000028f0487, 0x7000000020007]))) (.leaf (certificateNat [0x427000900090009, 0x4270000000a, 0xc0000, 0x8920e500000002]))) (.branch (.branch (.leaf (certificateNat [0x1c0019001008a7, 0x20000022602af, 0x2009f12af, 0x9a2f000d000b0000])) (.leaf (certificateNat [0x1003700010000, 0x11f002f893f0102, 0x901780160111a117, 0x891f018d9917809f]))) (.leaf (certificateNat [0x32087001f0012, 0x1140000020c811e, 0x12000200000000, 0x200020082010a])))))
def rootCutsForPart27 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x2070001a0070000, 0x160050000, 0xc6410000800f0000, 0x60f])) (.leaf (certificateNat [0x500850e00000002, 0x1f012000020000, 0x523013901070000, 0x11a1000400200020]))) (.leaf (certificateNat [0x2000200120000, 0x2007023000000002, 0x2007000000020000, 0x331236100240000]))) (.branch (.branch (.leaf (certificateNat [0x200fe40e000c, 0x1000200020000, 0x1000500040006, 0x3000000030004])) (.leaf (certificateNat [0xa6008200870010, 0x1025303500020082, 0x31000200210002, 0x1208960001]))) (.leaf (certificateNat [0x519240f8615b207, 0x1, 0xb000000090000, 0x52f000d048f000a])))) (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x1801e00000000, 0x61be00e0000, 0x801e00010000])) (.leaf (certificateNat [0x27000000000025, 0x2500000016, 0x8004c4a70000, 0x4001000140014]))) (.leaf (certificateNat [0x20000249f, 0xc00800002000a, 0x20873007b08f0118, 0x700f3007208f]))) (.branch (.leaf (certificateNat [0x8005800d, 0x80030003, 0x5207000000010001, 0xf000000000000])) (.leaf (certificateNat [0x8219, 0x23700202020, 0x9027800400030000, 0x7000400020000])))))
def rootCutsForPart28 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x827f000000000000, 0x200000000000000, 0x200000200010216, 0xa09f0200])) (.leaf (certificateNat [0x1050105, 0x300ff0001, 0x30f000200160002, 0xa467014705060103]))) (.leaf (certificateNat [0x100700090cfef, 0x3000000000008, 0x100050001, 0xcedf006000e200e0]))) (.branch (.branch (.leaf (certificateNat [0x209000c020e0146, 0xc649000c000c000c, 0x200000000861f])) (.leaf (certificateNat [0x27008d00020000, 0x17719260184, 0x17b000000000000]))) (.leaf (certificateNat [0x1028302870006, 0x7000002800287, 0x4a7048f00000000, 0x307000200020000])))) (.branch (.branch (.branch (.leaf (certificateNat [0xb0000000f0015, 0x407000000050000, 0xfa20f00030007])) (.leaf (certificateNat [0x38913a700000005, 0x100000100000000, 0x100010150070015, 0x11d000400001101]))) (.leaf (certificateNat [0x20302000002000c, 0x201208f20040200, 0x2000a208f0203, 0x50000]))) (.branch (.branch (.leaf (certificateNat [0x180000000a0000, 0x90000000b0000, 0x28010c0000, 0x28bf])) (.leaf (certificateNat [0x9116001200000116, 0x7001200170012, 0x286008f048f042f, 0x8f000304070082]))) (.leaf (certificateNat [0x1b000000000000, 0x1051700120012, 0x12000200010000, 0x102000901020102])))))
def rootCutsForPart29 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x0, 0x30000])) (.leaf (certificateNat [0x525000100000000, 0x103000100020000, 0x0, 0x1000100008023]))) (.leaf (certificateNat [0x1b5010601050000, 0x2000200020232a, 0x20323020004, 0x120030300080000]))) (.branch (.branch (.leaf (certificateNat [0x30c00000000029b, 0x60f020f001e001a, 0x7000000000000, 0x27000100030000])) (.leaf (certificateNat [0x2000000000000, 0x202000500120716, 0xc7010021140082, 0x104000000c70000]))) (.leaf (certificateNat [0x4000400140010, 0x8070000801d0016, 0x400000002, 0x5529700840000])))) (.branch (.branch (.branch (.leaf (certificateNat [0x4000000000032, 0x10002c21b0004, 0x14000000162006, 0x700010000800f])) (.leaf (certificateNat [0xf000700170001, 0x100700000000000f, 0x8d442f5005, 0x20003]))) (.leaf (certificateNat [0x35102f00030208, 0x12000001000000, 0x10270006, 0xa499000200000000]))) (.branch (.leaf (certificateNat [0x200f00010001, 0x20300000000, 0x203, 0x20500050001])) (.leaf (certificateNat [0x0, 0x200028022, 0x370000, 0x2000700000000])))))
def rootCutsForPart30 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x0, 0x3000000230000, 0x1000002390002, 0x1000000000000])) (.leaf (certificateNat [0x491, 0x104001300000010, 0x11088704010100, 0x4078c250015]))) (.leaf (certificateNat [0x220003000020e5, 0x1002302272162, 0x26000400000000, 0x225000100010025]))) (.branch (.branch (.leaf (certificateNat [0xdf0002, 0x13000200020012, 0xcf003800000002, 0x200030000])) (.leaf (certificateNat [0xa801a3002100a8, 0x38109360020, 0x9b000005b1, 0x818400a800a70112]))) (.leaf (certificateNat [0x8004810000, 0x5000104950284, 0x100000084, 0x836809e008d8085])))) (.branch (.branch (.branch (.leaf (certificateNat [0x2e00000000, 0x1802000000000000, 0x0, 0x200000000])) (.leaf (certificateNat [0x1002b00000303, 0x80070007a037003d, 0x500000003, 0x10d012101010017]))) (.leaf (certificateNat [0x130001000220df, 0x3020000030003, 0x201705110002, 0x215f000300030002]))) (.branch (.branch (.leaf (certificateNat [0x18001c022f0012, 0x20873007b00f020c, 0x1107028b0226228f, 0x2804f011d780f])) (.leaf (certificateNat [0x50100000100857f, 0x183d]))) (.leaf (certificateNat [0x8000800100000003, 0x40000000000847f, 0x400000204170000, 0x402001200008017])))))
def rootCutsForPart31 : Packed := (.branch (.branch (.branch (.branch (.leaf (certificateNat [0x42f000000000000, 0x437000200010002, 0x20000000000000, 0x184210000])) (.leaf (certificateNat [0x300002010a077, 0x2047000100050000, 0x24000120570002, 0x320000201034f7]))) (.leaf (certificateNat [0x23000000310001, 0x2227000304870031, 0x1000100010281, 0x2100010001]))) (.branch (.branch (.leaf (certificateNat [0x228000000000000, 0x20d020a00000218, 0x20570000, 0x20a020b121a0000])) (.leaf (certificateNat [0x8700040002, 0x7008700170300, 0x28f020710a7, 0xb825100700170001]))) (.leaf (certificateNat [0x300000003, 0x2b3, 0x9000300010000, 0x200030003b107])))) (.branch (.branch (.branch (.leaf (certificateNat [0x20000800f8000, 0x863fe00e00008007, 0x28cc419f80f0235, 0x30a0000])) (.leaf (certificateNat [0x40025400120000, 0x3008111070037, 0x13000000950189, 0x5018903230107]))) (.leaf (certificateNat [0x820300000002010a, 0x300020000, 0x2000000010000, 0x1038b0000]))) (.branch (.leaf (certificateNat [0x8037, 0x200160000, 0x2000005000706, 0x107000080370140])) (.leaf (certificateNat [0x17000700010002, 0x1900700140000, 0x8006000000025005, 0x407b02520270000])))))
def rootCutsFor (i : Nat) := selectCuts ((packedAt (.branch (.branch (.branch (.branch (.branch rootCutsForPart0 rootCutsForPart1) (.branch rootCutsForPart2 rootCutsForPart3)) (.branch (.branch rootCutsForPart4 rootCutsForPart5) (.branch rootCutsForPart6 rootCutsForPart7))) (.branch (.branch (.branch rootCutsForPart8 rootCutsForPart9) (.branch rootCutsForPart10 rootCutsForPart11)) (.branch (.branch rootCutsForPart12 rootCutsForPart13) (.branch rootCutsForPart14 rootCutsForPart15)))) (.branch (.branch (.branch (.branch rootCutsForPart16 rootCutsForPart17) (.branch rootCutsForPart18 rootCutsForPart19)) (.branch (.branch rootCutsForPart20 rootCutsForPart21) (.branch rootCutsForPart22 rootCutsForPart23))) (.branch (.branch (.branch rootCutsForPart24 rootCutsForPart25) (.branch rootCutsForPart26 rootCutsForPart27)) (.branch (.branch rootCutsForPart28 rootCutsForPart29) (.branch rootCutsForPart30 rootCutsForPart31))))) 16) i) rootCuts
theorem rootCutsSub (i : Nat) (x : Nat × List Nat × Nat × Nat) (hx : x ∈ rootCutsFor i) : x ∈ rootCuts := by
  exact selectCuts_subset rootCuts _ x hx
def rootCheck (i : Nat) := dagCheckNode rootMask rootGoal rootChart (dagKnownCloses rootGoal (rootCutsFor i)) 5877 rootStates noMoves rootLinks rootSample rootTags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootAutos : DagMovesOK rootMask rootGoal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootRoots : dagCheckRoots rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) rootWitnesses (dagRef 5877 rootStates noMoves rootLinks 0) rootStock 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock0 : treeBlock 0 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock76 : treeBlock 76 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock152 : treeBlock 152 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock228 : treeBlock 228 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock304 : treeBlock 304 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock380 : treeBlock 380 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock456 : treeBlock 456 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock532 : treeBlock 532 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock608 : treeBlock 608 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock684 : treeBlock 684 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock760 : treeBlock 760 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock836 : treeBlock 836 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock912 : treeBlock 912 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock988 : treeBlock 988 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1064 : treeBlock 1064 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1140 : treeBlock 1140 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1216 : treeBlock 1216 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1292 : treeBlock 1292 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1368 : treeBlock 1368 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1444 : treeBlock 1444 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1520 : treeBlock 1520 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1596 : treeBlock 1596 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1672 : treeBlock 1672 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1748 : treeBlock 1748 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1824 : treeBlock 1824 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1900 : treeBlock 1900 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock1976 : treeBlock 1976 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2052 : treeBlock 2052 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2128 : treeBlock 2128 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2204 : treeBlock 2204 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2280 : treeBlock 2280 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2356 : treeBlock 2356 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2432 : treeBlock 2432 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2508 : treeBlock 2508 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2584 : treeBlock 2584 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2660 : treeBlock 2660 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2736 : treeBlock 2736 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2812 : treeBlock 2812 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2888 : treeBlock 2888 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock2964 : treeBlock 2964 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3040 : treeBlock 3040 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3116 : treeBlock 3116 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3192 : treeBlock 3192 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3268 : treeBlock 3268 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3344 : treeBlock 3344 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3420 : treeBlock 3420 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3496 : treeBlock 3496 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3572 : treeBlock 3572 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3648 : treeBlock 3648 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3724 : treeBlock 3724 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3800 : treeBlock 3800 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3876 : treeBlock 3876 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock3952 : treeBlock 3952 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4028 : treeBlock 4028 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4104 : treeBlock 4104 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4180 : treeBlock 4180 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4256 : treeBlock 4256 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4332 : treeBlock 4332 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4408 : treeBlock 4408 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4484 : treeBlock 4484 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4560 : treeBlock 4560 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4636 : treeBlock 4636 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4712 : treeBlock 4712 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4788 : treeBlock 4788 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4864 : treeBlock 4864 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock4940 : treeBlock 4940 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5016 : treeBlock 5016 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5092 : treeBlock 5092 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5168 : treeBlock 5168 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5244 : treeBlock 5244 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5320 : treeBlock 5320 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5396 : treeBlock 5396 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5472 : treeBlock 5472 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5548 : treeBlock 5548 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5624 : treeBlock 5624 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5700 : treeBlock 5700 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5776 : treeBlock 5776 76 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rootBlock5852 : treeBlock 5852 25 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def rootBlocks : treeBlock 0 5877 rootCheck = true := (@treeBlock_merge 0 2888 2989 rootCheck (@treeBlock_merge 0 1444 1444 rootCheck (@treeBlock_merge 0 684 760 rootCheck (@treeBlock_merge 0 304 380 rootCheck (@treeBlock_merge 0 152 152 rootCheck (@treeBlock_merge 0 76 76 rootCheck rootBlock0 rootBlock76) (@treeBlock_merge 152 76 76 rootCheck rootBlock152 rootBlock228)) (@treeBlock_merge 304 152 228 rootCheck (@treeBlock_merge 304 76 76 rootCheck rootBlock304 rootBlock380) (@treeBlock_merge 456 76 152 rootCheck rootBlock456 (@treeBlock_merge 532 76 76 rootCheck rootBlock532 rootBlock608)))) (@treeBlock_merge 684 380 380 rootCheck (@treeBlock_merge 684 152 228 rootCheck (@treeBlock_merge 684 76 76 rootCheck rootBlock684 rootBlock760) (@treeBlock_merge 836 76 152 rootCheck rootBlock836 (@treeBlock_merge 912 76 76 rootCheck rootBlock912 rootBlock988))) (@treeBlock_merge 1064 152 228 rootCheck (@treeBlock_merge 1064 76 76 rootCheck rootBlock1064 rootBlock1140) (@treeBlock_merge 1216 76 152 rootCheck rootBlock1216 (@treeBlock_merge 1292 76 76 rootCheck rootBlock1292 rootBlock1368))))) (@treeBlock_merge 1444 684 760 rootCheck (@treeBlock_merge 1444 304 380 rootCheck (@treeBlock_merge 1444 152 152 rootCheck (@treeBlock_merge 1444 76 76 rootCheck rootBlock1444 rootBlock1520) (@treeBlock_merge 1596 76 76 rootCheck rootBlock1596 rootBlock1672)) (@treeBlock_merge 1748 152 228 rootCheck (@treeBlock_merge 1748 76 76 rootCheck rootBlock1748 rootBlock1824) (@treeBlock_merge 1900 76 152 rootCheck rootBlock1900 (@treeBlock_merge 1976 76 76 rootCheck rootBlock1976 rootBlock2052)))) (@treeBlock_merge 2128 380 380 rootCheck (@treeBlock_merge 2128 152 228 rootCheck (@treeBlock_merge 2128 76 76 rootCheck rootBlock2128 rootBlock2204) (@treeBlock_merge 2280 76 152 rootCheck rootBlock2280 (@treeBlock_merge 2356 76 76 rootCheck rootBlock2356 rootBlock2432))) (@treeBlock_merge 2508 152 228 rootCheck (@treeBlock_merge 2508 76 76 rootCheck rootBlock2508 rootBlock2584) (@treeBlock_merge 2660 76 152 rootCheck rootBlock2660 (@treeBlock_merge 2736 76 76 rootCheck rootBlock2736 rootBlock2812)))))) (@treeBlock_merge 2888 1444 1545 rootCheck (@treeBlock_merge 2888 684 760 rootCheck (@treeBlock_merge 2888 304 380 rootCheck (@treeBlock_merge 2888 152 152 rootCheck (@treeBlock_merge 2888 76 76 rootCheck rootBlock2888 rootBlock2964) (@treeBlock_merge 3040 76 76 rootCheck rootBlock3040 rootBlock3116)) (@treeBlock_merge 3192 152 228 rootCheck (@treeBlock_merge 3192 76 76 rootCheck rootBlock3192 rootBlock3268) (@treeBlock_merge 3344 76 152 rootCheck rootBlock3344 (@treeBlock_merge 3420 76 76 rootCheck rootBlock3420 rootBlock3496)))) (@treeBlock_merge 3572 380 380 rootCheck (@treeBlock_merge 3572 152 228 rootCheck (@treeBlock_merge 3572 76 76 rootCheck rootBlock3572 rootBlock3648) (@treeBlock_merge 3724 76 152 rootCheck rootBlock3724 (@treeBlock_merge 3800 76 76 rootCheck rootBlock3800 rootBlock3876))) (@treeBlock_merge 3952 152 228 rootCheck (@treeBlock_merge 3952 76 76 rootCheck rootBlock3952 rootBlock4028) (@treeBlock_merge 4104 76 152 rootCheck rootBlock4104 (@treeBlock_merge 4180 76 76 rootCheck rootBlock4180 rootBlock4256))))) (@treeBlock_merge 4332 760 785 rootCheck (@treeBlock_merge 4332 380 380 rootCheck (@treeBlock_merge 4332 152 228 rootCheck (@treeBlock_merge 4332 76 76 rootCheck rootBlock4332 rootBlock4408) (@treeBlock_merge 4484 76 152 rootCheck rootBlock4484 (@treeBlock_merge 4560 76 76 rootCheck rootBlock4560 rootBlock4636))) (@treeBlock_merge 4712 152 228 rootCheck (@treeBlock_merge 4712 76 76 rootCheck rootBlock4712 rootBlock4788) (@treeBlock_merge 4864 76 152 rootCheck rootBlock4864 (@treeBlock_merge 4940 76 76 rootCheck rootBlock4940 rootBlock5016)))) (@treeBlock_merge 5092 380 405 rootCheck (@treeBlock_merge 5092 152 228 rootCheck (@treeBlock_merge 5092 76 76 rootCheck rootBlock5092 rootBlock5168) (@treeBlock_merge 5244 76 152 rootCheck rootBlock5244 (@treeBlock_merge 5320 76 76 rootCheck rootBlock5320 rootBlock5396))) (@treeBlock_merge 5472 152 253 rootCheck (@treeBlock_merge 5472 76 76 rootCheck rootBlock5472 rootBlock5548) (@treeBlock_merge 5624 76 177 rootCheck rootBlock5624 (@treeBlock_merge 5700 76 101 rootCheck rootBlock5700 (@treeBlock_merge 5776 76 25 rootCheck rootBlock5776 rootBlock5852))))))))
def rootKnown : Known rootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) b31Bound) b27Bound) b23Bound) b21Bound) b15Bound) b10Bound) b9Bound) b8Bound) b7Bound) b6Bound) b5Bound) b4Bound) b3Bound) b2Bound) b1Bound) b0Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBound : Lower rootMask rootStock rootGoal 12 := by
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
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def valueFunction (x : Fin 6 → Bool) := (17215265662690191488 : Nat).testBit (tableIndex x)
def valueCircuit : Circuit := ⟨[⟨.or,[0,5]⟩,⟨.and,[0,1]⟩,⟨.or,[4,7]⟩,⟨.and,[6,8]⟩,⟨.or,[2,3]⟩,⟨.and,[9,10]⟩,⟨.or,[2,7]⟩,⟨.or,[3,5]⟩,⟨.and,[12,13]⟩,⟨.or,[11,14]⟩,⟨.or,[0,1]⟩,⟨.and,[15,16]⟩],17⟩
def valueRow (bit0 bit1 bit2 bit3 bit4 bit5 : Bool) : Fin 6 → Bool := ![bit0,bit1,bit2,bit3,bit4,bit5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem valueTable : ∀ bit0 bit1 bit2 bit3 bit4 bit5, valueCircuit.eval (List.ofFn (valueRow bit0 bit1 bit2 bit3 bit4 bit5)) = valueFunction (valueRow bit0 bit1 bit2 bit3 bit4 bit5) := by
  decide +kernel

theorem valueUpper : HasCircuitSize 6 valueFunction 12 := by
  refine ⟨valueCircuit,?_,by decide,?_⟩
  · simp [FanInTwo,valueCircuit]
  · intro x
    have hx : x = valueRow (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ valueTable (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem valueLower (t : Nat) (h : HasCircuitSize 6 valueFunction t) : 12 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec 64 := 17215265662690191488
  have hb : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rootBound
  exact hcsLower (n:=6) raw goal 12 valueFunction (by decide +kernel) (by decide +kernel) hb t h

end PEqualNP.Outside.V_meta_79290__k12

theorem PEqualNP.Outside.V_meta_79290__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265662690191488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265662690191488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_79290__k12.valueUpper,PEqualNP.Outside.V_meta_79290__k12.valueLower⟩
