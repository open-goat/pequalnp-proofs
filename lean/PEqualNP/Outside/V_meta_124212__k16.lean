import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_124212__k16.V_meta_124290__k13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Word := Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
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
    rcases h with ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact binary ha hb hab hf tail (ih tail)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveZero {k t S} (h : LiveWord mask target k t S) : t = 0 := by
  induction h using LiveWord.ind with
  | stop hp => rfl
  | binary ha hb hab hf _ ih => exact ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Masked (mask word : Nat) : Prop := word &&& mask = word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, b, ha, hb, ea | ea⟩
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact classifyBinary all false ha hb
  · subst out; exact classifyBinary all true ha hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

variable {rows : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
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
      refine ⟨n+1,by omega,Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
    rcases h with h | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · apply add (w := binWord d a b) ?_ h
      exact ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev PointWire (rows : Nat) := Fin rows → Bool

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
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
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sBase : List Word := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem promLower (raw : List (BitVec 36)) (goal : BitVec 36) (min : Nat) (A : Fin 6 → Fin 6 → Bool)
    (hRaw : ∀ u v : Fin 6, raw.map (fun w => w.getLsbD (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 6, goal.getLsbD (6 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 36) (raw.map BitVec.toNat) goal.toNat min)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hm
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 6 := ⟨j / 6, by omega⟩
    let v : Fin 6 := ⟨j % 6, by omega⟩
    have e : 6 * u.val + v.val = j := by
      show 6 * (j / 6) + j % 6 = j
      omega
    have hbank := hRaw u v
    rw [e] at hbank
    have hfg := hGoal u v
    rw [e] at hfg
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 36) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length = C.size := rfl
  omega

end PEqualNP.Outside.V_meta_124212__k16.V_meta_124290__k13

namespace PEqualNP.Outside.V_meta_124212__k16.Table124212Packed
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Al (R : ℕ → ℕ) (_ : Bool) (a b : ℕ) : Prop := R a = 0 ∨ R b = 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := Or.symm h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Z0 : ℕ → ℕ := fun _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gkey (ra rb : ℕ) (d : Bool) : ℕ :=
  bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
  else rb * 32 + ra * 2 + (bif d then 1 else 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gkey_comm (ra rb : ℕ) (d : Bool) : gkey ra rb d = gkey rb ra d := by
  unfold gkey
  cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble rb ra
  · have : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
    have : ra < rb := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
    omega
  · simp
  · simp
  · have : ra = rb := le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    subst this; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gkey_inj {ra rb ra' rb' : ℕ} {d d' : Bool} (ha : ra ≤ 11) (hb : rb ≤ 11) (ha' : ra' ≤ 11) (hb' : rb' ≤ 11)
    (he : gkey ra rb d = gkey ra' rb' d') : d = d' ∧ ((ra = ra' ∧ rb = rb') ∨ (ra = rb' ∧ rb = ra')) := by
  unfold gkey at he
  cases d <;> cases d' <;> cases h1 : Nat.ble ra rb <;> cases h2 : Nat.ble ra' rb' <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at he
  all_goals first
    | (have q1 := Nat.le_of_ble_eq_true h1; have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 := Nat.le_of_ble_eq_true h2; refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 := Nat.le_of_ble_eq_true h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
    | (have q1 : rb < ra := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
       have q2 : rb' < ra' := by by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h2; simp at h2
       refine ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive LiveL (R : ℕ → ℕ) (lb : ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveL R lb m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a = 0 ∨ R b = 0 ∨ lb ≤ gkey (R a) (R b) d) →
      LiveL R lb m T k t (insert (op d a b) U) → LiveL R lb m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.zero {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : t = 0 := by
  induction h with
  | stop => rfl
  | bi _ _ _ ih => exact ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.rel {R : ℕ → ℕ} {lb lb' m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) (hle : lb' ≤ lb) :
    LiveL R lb' m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id (Or.imp id fun hh => le_trans hle hh)) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.toZ0 {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : LiveL R lb m T k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofZ0 {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveL R 0 m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab _ _ ih => exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LiveL.ofR {R : ℕ → ℕ} {lb m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveL R lb m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hal.imp id Or.inl) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := False
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by exact False.elim h
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) := by exact False.elim h
omit hn in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Dom (T a b : ℕ) : Prop := ∀ i, (T.testBit i = true → a.testBit i = true → b.testBit i = true) ∧
    (T.testBit i = false → b.testBit i = true → a.testBit i = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.refl (T a : ℕ) : Dom T a a := fun _ => ⟨fun _ h => h,fun _ h => h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.eq_target {T b : ℕ} (h : Dom T T b) : b = T := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨hp,hn⟩ := h i
  cases ht : T.testBit i
  · cases hb : b.testBit i
    · rfl
    · exact Bool.noConfusion (ht.symm.trans (hn ht hb))
  · exact hp ht ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Dom.op {T a b c e : ℕ} (ha : Dom T a c) (hb : Dom T b e) (d : Bool) :
    Dom T (op d a b) (op d c e) := by
  intro i
  obtain ⟨hp,hn⟩ := ha i
  obtain ⟨hq,hr⟩ := hb i
  rw [op_bit,op_bit]
  cases d <;> cases ht : T.testBit i <;> cases ea : a.testBit i <;>
    cases eb : b.testBit i <;> cases ec : c.testBit i <;> cases ee : e.testBit i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sol.dom {m T k : ℕ} {S : Set ℕ} (h : Sol Z0 m T k S) :
    ∀ S' : Set ℕ, (∀ a ∈ S, ∃ b ∈ S', Dom T a b) → Sol Z0 m T k S' := by
  induction h with
  | done h =>
    intro S' hD
    obtain ⟨b,hb,hd⟩ := hD _ h
    exact .done (hd.eq_target ▸ hb)
  | @bi q S d a b ha hb _ _ ih =>
    intro S' hD
    obtain ⟨c,hc,ac⟩ := hD a ha
    obtain ⟨e,he,be⟩ := hD b hb
    apply Sol.bi (d:=d) hc he (al0 d c e)
    apply ih
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨op d c e,Or.inl rfl,ac.op be d⟩
    · obtain ⟨y,hy,hxy⟩ := hD x hx
      exact ⟨y,Or.inr hy,hxy⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Bi.undominated {R : ℕ → ℕ} {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ}
    (step : Bi R d a b S S') (live : Live R m T k t S')
    (least : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) :
    ∀ y ∈ C m S, ¬ Dom T (op d a b) y := by
  intro y hy hD
  apply least k (by omega)
  apply live.sol.dom
  intro x hx
  rcases Finset.mem_insert.mp (step.sub.2.2 hx) with rfl|hx
  · exact ⟨y,hy,hD⟩
  · exact ⟨x,Or.inl hx,Dom.refl T x⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Cm where
  a : List Nat
  b : List Nat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NN : Nat := 479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AA : Nat := 0x3fff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HX : Nat := 0x400020001000080004000200010000800040002000100008000400020000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def HY : Nat := 0x400080010002000400080010002000400080010002000400080010002000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dominatesB (T a b : ℕ) : Bool :=
  Nat.beq ((a ^^^ b) &&& (a ^^^ T)) (a ^^^ b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def blocked (m a : ℕ) (v : List W) : Bool :=
  let T := AA &&& m
  dominatesB T a 0 || dominatesB T a m || v.any (fun w => dominatesB T a w.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dominatesB_sound {T a b : ℕ} (h : dominatesB T a b = true) : Dom T a b := by
  intro i
  have hh := congrArg (fun n : ℕ => n.testBit i) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and,Nat.testBit_xor] at hh
  cases ht : T.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def putUnchecked (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  bif blocked m s v then false else putUnchecked m s x y v h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawTst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def feasible (d : Bool) (l e : Nat) (v : List W) : Bool :=
  Nat.ble v.length e && Nat.beq (cov d l v) l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec false (rawTst d l e v F) (feasible d l e v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun k t _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairO (lb : Nat) (h : Nat → W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r true)) a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b))
        (Nat.ble lb (gkey a.r c.r true)))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (h (Nat.succ (gkey a.r c.r false)) a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))
        (Nat.ble lb (gkey a.r c.r false)))) c) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nodeO (lb : Nat) (f : Nat → Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f0 (h nl))) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO lb (fun nl => f1 (h nl))) xs) (go (pairO lb (fun nl => f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (fun nl => mid (f nl) m g e (Nat.pred n) z v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun k t _ _ v => feasible (pos t) l (k + 1 - t) v)
    (fun _ ih k t lb z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)) fuel
end core
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsX : List (ℕ × ℕ) := [(0, 17), (17, 34), (34, 51), (51, 68), (68, 85), (85, 102), (102, 119), (119, 136), (136, 153), (153, 170), (170, 187), (187, 204), (204, 221), (221, 238)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segsY : List (ℕ × ℕ) := [(238, 253), (253, 268), (268, 283), (283, 298), (298, 313), (313, 328), (328, 343), (343, 358), (358, 373), (373, 388), (388, 403), (403, 418), (418, 433), (433, 448), (448, 463), (463, 478)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      have possibilities : x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26 ∨ x = 27 ∨ x = 28 ∨ x = 29 ∨ x = 30 ∨ x = 31 := by omega
      rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  target : T = AA &&& m
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    have firstCases : fa = 0 ∨ fa = 1 := by omega
    have secondCases : fc = 0 ∨ fc = 1 := by omega
    rcases firstCases with rfl | rfl <;> rcases secondCases with rfl | rfl <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_eq (lb : ℕ) (f : ℕ → ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO lb f d l m g e n z v go = go (pairO lb (fun nl => modeF n e (mid (f nl) m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairO_false {lb : ℕ} {h : ℕ → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pairO lb h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) (hlb : lb ≤ gkey a.r c.r d') :
    h (gkey a.r c.r d' + 1) a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pairO, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  rw [Bool.not_eq_true] at h1
  have hb := Nat.ble_eq_true_of_le hlb
  cases d'
  · rw [hb, Bool.cond_true] at h1; exact h1
  · rw [hb, Bool.cond_true] at hp; exact hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (hpass : blocked m o.s v = false) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, hpass, Bool.cond_false, putUnchecked, st_eq, hb0, hb1, ho]
  rw [← hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    exact False.elim hu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma feasible_of_live {k k' t z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    feasible (pos' t) l (k + 1 - t) v = true := by
  have hl := hm.1
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have hsz := hm.size
  have hcard := hs.rep.card
  have hle : v.length ≤ k + 1 - t := by omega
  simp only [feasible, Nat.ble_eq_true_of_le hle, hcov, Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, feasible_of_live X hs hm hk]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gate_sound_core {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have pass : blocked m (opW d' a c).s v = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [blocked,Bool.or_eq_true,List.any_eq_true] at bad
    have avoid := hb.undominated hl hm.2
    rw [X.target] at avoid
    rw [opW_s] at bad
    rcases bad with (h0|h1)|⟨w,hw,hw'⟩
    · exact avoid 0 (by simp [C]) (dominatesB_sound h0)
    · exact avoid m (by simp [C]) (dominatesB_sound h1)
    · exact avoid w.s (Or.inl (hs.rep.mem.2 ⟨w,hw,rfl⟩)) (dominatesB_sound hw')
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1 pass, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by exact False.elim hb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by exact False.elim hb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : Table124212Packed.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by exact False.elim hb
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Table124212Packed.X → Table124212Packed.X → Bool) → List Table124212Packed.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pair_false h d')
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nodeO_bi {lb : ℕ} {f : ℕ → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (Table124212Packed.X → Table124212Packed.X → Bool) → List Table124212Packed.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hlb : ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → lb ≤ gkey a.r c.r d')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO lb f d l m g e n z v go = false) :
    ∃ a c, a ∈ v ∧ c ∈ v ∧ a.s = x ∧ c.s = y ∧ ∃ z' r, f (gkey a.r c.r d' + 1) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [nodeO_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have hlb' := hlb a c ha hc rfl rfl
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb hl ha hc (pairO_false h d' hlb')
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hlb2 : lb ≤ gkey c.r a.r d' := by rw [gkey_comm]; exact hlb'
    obtain ⟨z', r, h1, h2, h3⟩ := gate_sound_core X hs hm hk hd hn hSe hb.symm hl hc ha (pairO_false h d' hlb2)
    rw [gkey_comm] at h1
    exact ⟨a, c, ha, hc, rfl, rfl, z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg Table124212Packed.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t z v S h hs _ k' hk hm
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs hm hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma front_ord {R : ℕ → ℕ} (hRle : ∀ x, R x ≤ 11) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {m T lb k t : ℕ} {S : Finset ℕ} (hl : LiveL R lb m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨
    ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ lb ≤ gkey (R a) (R b) d ∧ Bi Z0 d a b S S1 ∧
      LiveL R (gkey (R a) (R b) d + 1) m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.toZ0.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hlb_xy, ⟨hxy, V, e1, rfl, _⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        refine Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, LiveL.ofR h⟩
      · have har : Al R d0 a b := by
          by_contra hc; simp only [Al, not_or] at hc; exact hW hc
        exact Or.inl (.bi hab har h)
    · have swap_xy : ∀ (hal_next : R a = 0 ∨ R b = 0 ∨ gkey (R x) (R y) d + 1 ≤ gkey (R a) (R b) d0),
          ∃ k1 d1 a1 b1 S1', k0 + 1 + 1 = k1 + 1 ∧ R a1 ≠ 0 ∧ R b1 ≠ 0 ∧ lb ≤ gkey (R a1) (R b1) d1 ∧ Bi Z0 d1 a1 b1 (insert a (insert b U)) S1' ∧
            LiveL R (gkey (R a1) (R b1) d1 + 1) m T k1 t S1' := by
        intro hal_next
        set o := op d0 a b with ho
        have nx : x ≠ o := fun e => hx (e ▸ hfR)
        have ny : y ≠ o := fun e => hy (e ▸ hfR)
        have hmV : o ∈ V := by
          have : o ∈ insert x (insert y V) := by rw [← e1]; simp
          simp at this
          rcases this with h | h | h
          · exact absurd h.symm nx
          · exact absurd h.symm ny
          · exact h
        have eU : U = insert x (insert y (V.erase o)) := by
          ext z
          by_cases hz : z = o
          · subst hz
            simp [hfU, Ne.symm nx, Ne.symm ny]
          · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
            simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
            exact this
        refine ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hlb_xy,
          ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, al0 _ _ _⟩, ?_⟩
        · rw [eU]; ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
        · ext z; simp only [Finset.mem_insert]
          constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
        · refine .bi hab hal_next ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
            rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
          rw [this]; exact hl1
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · have hlb0 : lb ≤ gkey (R a) (R b) d0 := by
          rcases hal0 with h' | h' | h'
          · exact absurd h' hW.1
          · exact absurd h' hW.2
          · exact h'
        rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
        · refine Or.inr ⟨k0 + 1, d0, a, b, _, rfl, hW.1, hW.2, hlb0, ⟨hab, U, rfl, rfl, al0 _ _ _⟩, ?_⟩
          rw [e1]
          exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
        · exfalso
          obtain ⟨rfl, ⟨e1', e2'⟩ | ⟨e1', e2'⟩⟩ := gkey_inj (hRle a) (hRle b) (hRle x) (hRle y) heq
          · have e1a : a = x := hRinj a x hW.1 e1'
            have e2b : b = y := hRinj b y hW.2 e2'
            subst e1a e2b
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert a (insert b V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
          · have e1a : a = y := hRinj a y hW.1 e1'
            have e2b : b = x := hRinj b x hW.2 e2'
            subst e1a e2b
            rw [op_comm d0 b a] at hl1
            refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz => ?_)
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact Or.inl (Or.inr (by simp))
            · have : z ∈ insert b (insert a V) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
              rw [← e1] at this; exact Or.inl (Or.inr this)
        · exact Or.inr (swap_xy (Or.inr (Or.inr hgt)))
      · have har : R a = 0 ∨ R b = 0 := by
          by_contra hc; push Not at hc; exact hW hc
        exact Or.inr (swap_xy (har.imp id Or.inl))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma one_sound (hR : RR R) (hRle : ∀ x, R x ≤ 11) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y)
    {K lb : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t lb' z : ℕ) (v : List W) (S : Finset ℕ), f k t lb' z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb' m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveL R lb m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (Table124212Packed.X → Table124212Packed.X → Bool) → List Table124212Packed.X → Bool,
      nodeO lb (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front_ord hRle hRinj hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hlb, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, ewa⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, ewb⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb (by rw [ewa, ewb]; exact hb.1) (by rw [hcod wa hwa, ewa]; exact ha) (by rw [hcod wb hwb, ewb]; exact hb')
    obtain ⟨a', c', ha', hc', ea', ec', z', r, hf, hst, hmem⟩ := nodeO_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.toZ0 hy) hb hl1.toZ0
      (fun w1 w2 hw1 hw2 ew1 ew2 => by
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        rw [hcod w1 hw1, hcod w2 hw2, ewa, ewb]; exact hlb)
      (fun h xs hp w1 w2 hw1 hw2 ew1 ew2 hxs => by
        subst hxs
        obtain rfl := hs.rep.inj hw1 hwa (ew1.trans ewa.symm)
        obtain rfl := hs.rep.inj hw2 hwb (ew2.trans ewb.symm)
        exact hg2 h hp) hg1
    have hwa' : wa = a' := hs.rep.inj hwa ha' (ewa.trans ea'.symm)
    have hwb' : wb = c' := hs.rep.inj hwb hc' (ewb.trans ec'.symm)
    rw [← hwa', ← hwb', hcod wa hwa, hcod wb hwb, ewa, ewb] at hf
    have hfr : R (op d a b) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ S1 hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem look1_sound (hR : RR R) (hRle : ∀ x, R x ≤ 11) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K : ℕ} :
    ∀ (fuel k t lb z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t lb z v S h hs _ k' hk hl hmW
    have hm : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩
    change feasible (pos t) l (k+1-t) v = false at h
    rw [pos_eq, feasible_of_live X hs hm hk] at h
    contradiction
  | succ fuel ih =>
    intro k t lb z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO lb (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl.toZ0, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.toZ0, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hRle hRinj ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Table124212Packed.X.s e))
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawP : List ℕ := [0xfffdfffbfff7ffefffc003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f00010002000400080010002000400080010002000400080010002000400080000000000000000000000000000000000000000000000000000001fffe, 0x1fffbfff7ffe000000000000000000001c000e000700038001c000e000700038001c000e000700038001c000e0000e001c0038007000e001c0038007000e001c0038007000e001c00380070000000000000000000000000000000000000000000ffff7fffbfffc0000, 0x7ffefffc00000000000000000000000000000006000300018000c0006000300018000c0006000300018000c000600030000f001e003c007800f001e003c007800f001e003c007800f001e003c007800000000000000000000000000ffff7fffbfffdfffe00000000000000000, 0x3fff00000000000000000000000000000000000000080004000200010000800040002000100008000400020001000080004001f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00f8000001fffeffff7fffbfffdfffe0000000000000000000000000000000000, 0x1fffbfff7ffefffdfff800000000000000000000000000000000000000001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8002000400080010002000400080010002000400080010002000400080010003fffc0000000000000000000000000000000000000000000000000000000, 0x1fff80000000000000000007ffe000000000000000fffc104208210410820841042082104108208410420821041082084104208210110022004400880110022004400880110022004400880110022004400880000000000000000000001fffe0000000000001fffe00000000000000000, 0xfffc0003fff000000000003fff00000000000000000000000288014400a2005100288014400a2005100288014400a20051002880144000210042008401080210042008401080210042008401080210042008401080000000000000000000000000000000003fffc00000000000000001fffe, 0x7ffe0000000400020001000080004000200010000800040002000100008000400022242448489091212242448489091212242448489091212242448489091213fffc0000000000003fffc000000007fff800000000000000003fffc0000, 0x7ffe00000000000000000000000000000000000003fff000000004008200410020801040082004100208010400820041002080104008200404840908121024204840908121024204840908121024204840908121024200000000000007fff800000000ffff000000000000000007fff800000000, 0x3fff0000000000000000000fffc000000000000001fff80000000000082104108208410420821041082084104208210410820841042082104108080810102020404080810102020404080810102020404080810102020404000000000ffff000000000000000000000000000000ffff0000000000000, 0x1fff80000000000000000007ffe0001fff80000000fffc00000000000000105208290414820a4105208290414820a4105208290414820a410520829010002000400080010002000400080010002000400080010002000400080000001fffe000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def six : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rawG : List ℕ := rawL six
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FPM : ℕ := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FULL : ℕ := 2 ^ NN - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def TG : ℕ := AA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def kz (Z : ℕ) : ℕ := (List.range 11).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · have casesDigit : d = 0 ∨ d = 1 := by omega
        rcases casesDigit with rfl | rfl <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdxAux (P : List ℕ) (m s k : ℕ) : ℕ := match P with
  | [] => 0
  | w :: ws => bif Nat.beq (Nat.land w m) s then k else rIdxAux ws m s (k + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rIdx (m s : ℕ) : ℕ := rIdxAux rawP m s 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_bound (P : List ℕ) (m s k : ℕ) : rIdxAux P m s k = 0 ∨ (k ≤ rIdxAux P m s k ∧ rIdxAux P m s k < k + P.length) := by
  induction P generalizing k with
  | nil => simp [rIdxAux]
  | cons w ws ih =>
    unfold rIdxAux
    cases Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false, List.length_cons]
      rcases ih (k + 1) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Bool.cond_true, List.length_cons]; exact Or.inr ⟨le_rfl, by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_inj (P : List ℕ) (m : ℕ) : ∀ {s s' k : ℕ}, 1 ≤ k → rIdxAux P m s k ≠ 0 → rIdxAux P m s k = rIdxAux P m s' k → s = s' := by
  induction P with
  | nil => intro s s' k _ h1; simp [rIdxAux] at h1
  | cons w ws ih =>
    intro s s' k hk h1 he
    unfold rIdxAux at h1 he
    cases c1 : Nat.beq (Nat.land w m) s <;> cases c2 : Nat.beq (Nat.land w m) s' <;> simp only [c1, c2, Bool.cond_true, Bool.cond_false] at h1 he
    · exact ih (by omega) h1 he
    · rcases rIdxAux_bound ws m s (k + 1) with h0 | ⟨hb, _⟩
      · exact absurd h0 h1
      · omega
    · rcases rIdxAux_bound ws m s' (k + 1) with h0 | ⟨hb, _⟩
      · rw [he] at h1; exact absurd h0 h1
      · omega
    · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_pos (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, 1 ≤ k → (∃ w ∈ P, w &&& m = s) → rIdxAux P m s k ≠ 0 := by
  induction P with
  | nil => rintro k _ ⟨w, hw, _⟩; simp at hw
  | cons w ws ih =>
    intro k hk ⟨w', hw', he⟩
    unfold rIdxAux
    cases c1 : Nat.beq (Nat.land w m) s
    · simp only [Bool.cond_false]
      refine ih (by omega) ⟨w', ?_, he⟩
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · rw [nl, he, Nat.beq_refl] at c1; simp at c1
      · exact hw'
    · simp only [Bool.cond_true]; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdxAux_mem (P : List ℕ) (m s : ℕ) : ∀ {k : ℕ}, rIdxAux P m s k ≠ 0 → ∃ w ∈ P, w &&& m = s := by
  induction P with
  | nil => intro k h; simp [rIdxAux] at h
  | cons w ws ih =>
    intro k h
    unfold rIdxAux at h
    cases c1 : Nat.beq (Nat.land w m) s <;> simp only [c1, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨w', hw', he⟩ := ih h; exact ⟨w', by simp [hw'], he⟩
    · exact ⟨w, by simp, Nat.eq_of_beq_eq_true c1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_le (m s : ℕ) : rIdx m s ≤ 11 := by
  rcases rIdxAux_bound rawP m s 1 with h | ⟨_, h⟩
  · change rIdx m s = 0 at h; omega
  · have hlen : rawP.length = 11 := rfl
    change rIdx m s < 1 + rawP.length at h; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_inj (m x y : ℕ) (hx : rIdx m x ≠ 0) (he : rIdx m x = rIdx m y) : x = y :=
  rIdxAux_inj rawP m (by omega) hx he
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_iff (m s : ℕ) : rIdx m s ≠ 0 ↔ ∃ w ∈ rawP, w &&& m = s :=
  ⟨rIdxAux_mem rawP m s, rIdxAux_pos rawP m s (by omega)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_R (m : ℕ) : RR (rIdx m) := by
  intro d a b ha hb h; rcases h with h | h; exact ha h; exact hb h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mkW (P : List ℕ) (m s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), rIdx m s⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mkW_ok (P : List ℕ) (m s : ℕ) : WOk P (mkW P m s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun c h => Bool.rec false (h []) (Nat.beq c l))
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def MM : ℕ := 214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil =>
    intro c h hc hh r hr hcov
    obtain rfl := List.sublist_nil.1 hr
    have eq : c = l := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hl : l.testBit i with
      | false =>
        cases hb : c.testBit i with
        | false => rfl
        | true => have bad := hc i hb; simp [hl] at bad
      | true =>
        rcases hcov i hl with good | bad
        · exact good
        · simp [cov] at bad
    simpa [anySub, eq] using hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P m (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P m (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P m (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P m (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P m (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topC_sound (hR : RR R) (hRle : ∀ x, R x ≤ 11) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := look1 l m g K K) (look1_sound X hR hRle hRinj (K := K) K) hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : Table124212Packed.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Table124212Packed.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rIdx_WZ (Z : ℕ) : {x | rIdx (mz Z) x ≠ 0} = WZ [] Z := by
  ext x; simp only [Set.mem_setOf_eq, rIdx_iff, WZ, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_zero {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) 0 p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk0⟩ := hb
  have hchk : ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false := by rw [hl.zero]; exact hchk0
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FF : ℕ := 2 ^ MM - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerRule (Q : List (Nat × Nat)) (Z B : Nat) (hp : pOk Z Q = true) (hle : B≤16)
    (known : ∀ q ∈ Q, Imp [] q.1 q.2)
    (checked : chk [] Q Z (B-1) 0 FF 1 = false) : Imp [] Z B := by
  apply imp_zero (Or.inl rfl) hp hle known
  right
  refine ⟨[(FF,1)],ffull,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listedNil {α : Type} {pred : α → Prop} : ∀x∈([] : List α), pred x := by simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listedCons {α : Type} {pred : α → Prop} {x : α} {xs : List α}
    (first : pred x) (rest : ∀ y∈xs, pred y) : ∀ y∈x::xs, pred y := by
  intro y h
  rcases List.mem_cons.mp h with rfl | h
  · exact first
  · exact rest _ h

section b1
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Suffix := Nat → Nat → Nat → Nat → List W → Bool
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SuffixSound (P : List ℕ) (l m T : ℕ) (R : ℕ → ℕ) (F : Suffix) : Prop :=
    ∀ (k t lb z : ℕ) (v : List W) (S : Finset ℕ), F k t lb z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveL R lb m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def topWith (F : Suffix) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO 0 (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def startWith (F : Suffix) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topWith F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chkWith (F : Suffix) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startWith F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma topWith_sound {F : Suffix} (hF : SuffixSound P l m T R F) (hR : RR R) (hRle : ∀ x, R x ≤ 11) (hRinj : ∀ x y, R x ≠ 0 → R x = R y → x = y) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topWith F l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO 0 (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0, Bool.cond_true, feasible_of_live X hs (show Min Z0 m T k' t S from ⟨hl, fun q hq sq => hmW q hq (sq.mono le_rfl (C_mono Set.subset_union_right))⟩) hk] at h; contradiction
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hRle hRinj (K := K) (lb := 0) (f := F) hF hs hcod (un p0 hp0).1 hk (LiveL.ofZ0 hl) hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : Table124212Packed.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg Table124212Packed.X.s e)) hpb
end sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imp_with {F : Suffix} {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hF : SuffixSound (PZ Q) (lz Z) (mz Z) (tz Z) (rIdx (mz Z)) F) (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkWith F E Q Z (L - 1) 0 p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk0⟩ := hb
  have hchk : ∀ p ∈ M, chkWith F E Q Z (L - 1) t p.1 p.2 = false := by rw [hl.zero]; exact hchk0
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hE0 : E = [] := by
    rcases hE with rfl | ⟨e, he, _⟩
    · rfl
    · simp [six] at he
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _ _
  have hcod : ∀ w ∈ v, w.r = rIdx (mz Z) w.s := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); rfl
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨rfl,fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topWith F (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chkWith, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startWith, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topWith F (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topWith_sound X hF (rIdx_R (mz Z)) (rIdx_le (mz Z)) (rIdx_inj (mz Z)) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [rIdx_WZ, ← hE0] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
end b1

section b2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fastQ : List (Nat × Nat) := [(16, 13), (1024, 13), (512, 13), (256, 13), (272, 12), (144, 12), (1280, 12), (128, 12), (32, 12), (2, 12), (1040, 11), (528, 11), (1056, 11), (1032, 11), (1026, 11), (768, 11), (544, 11), (514, 11), (288, 11), (258, 11), (34, 11), (1296, 10), (1168, 10), (784, 10), (656, 10), (1282, 10), (1064, 10), (1058, 10), (770, 10), (546, 10), (8, 11), (4, 11), (1, 11), (48, 10), (18, 10)]
deriving instance DecidableEq for W
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure FirstState where
  k : ℕ
  t : ℕ
  lb : ℕ
  z : ℕ
  v : List W
  deriving DecidableEq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fstCode (a b : ℕ) (d ka kb : Bool) : ℕ :=
  8*(11*a + b) + 4*d.toNat + 2*ka.toNat + kb.toNat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def decodeCode (c : ℕ) : ℕ × ℕ × Bool × Bool × Bool :=
  (c / 88, c/8 % 11, c.testBit 2, c.testBit 1, c.testBit 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def firstState (c : ℕ) : FirstState :=
  let (i,j,d,keepI,keepJ) := decodeCode c
  let P := PZ fastQ
  let m := mz 0
  let stock := avl P m rawP
  let a := mkW P m ((rawP.getD i 0) &&& m)
  let b := mkW P m ((rawP.getD j 0) &&& m)
  let o := opW d a b
  let z := (pL (fastQ.map fun e => 16 + (14 - e.2)) - sumc stock
                + (a.c &&& b.c) - o.c)
                - (if keepI then a.c else 0) - (if keepJ then b.c else 0)
  let v := (addS o stock).filter fun w =>
    (keepI || !(w.s == a.s)) && (keepJ || !(w.s == b.s))
  ⟨13,0,gkey a.r b.r d + 1,z,v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def stateTest (c : ℕ) : Bool :=
  let w := firstState c
  look1 (lz 0) (mz 0) (pL (fastQ.map fun _ => 16)) 14 14 w.k w.t w.lb w.z w.v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def rootContains (c : ℕ) : Bool :=
  chkWith (fun k t lb z v => decide (firstState c = ⟨k,t,lb,z,v⟩))
    [] fastQ 0 14 0 FF 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def outsideAll (codes : List ℕ) : Suffix :=
  fun k t lb z v =>
    let i := (lb-1)/32
    let j := (lb-1)%32/2
    let c := fstCode (i-1) (j-1) ((lb-1).testBit 0)
      (v.any fun w => w.r == i) (v.any fun w => w.r == j)
    !(decide (c ∈ codes) && decide (firstState c = ⟨k,t,lb,z,v⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromCells (fastKnown : ∀e∈fastQ, Imp [] e.1 e.2) (codes : List ℕ)
    (known : ∀ c ∈ codes, stateTest c = false)
    (cover : chkWith (outsideAll codes) [] fastQ 0 14 0 FF 1 = false) :
    Imp [] 0 15 := by
  have hs : SuffixSound (PZ fastQ) (lz 0) (mz 0) (tz 0) (rIdx (mz 0)) (outsideAll codes) := by
    intro k t lb z v S h hst hcod k' hk hl hm
    simp only [outsideAll, Bool.not_eq_false', Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hc,he⟩ := h
    have hneg := known _ hc
    simp only [stateTest] at hneg
    rw [he] at hneg
    have ctx : Ctx (PZ fastQ) (lz 0) (mz 0) (pL (fastQ.map fun _ => 16)) (tz 0) := by
      refine ⟨rfl,fun i hi => lz_lg 0 i hi,?_,?_⟩
      · intro j hj
        have : j < 35 := hj
        have boundedIndex : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 := by omega
        rcases boundedIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · rw [pL_pk, List.length_map, PZ, List.length_map]
        apply pk_congr
        intro j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,List.getElem?_eq_getElem hj]
        rfl
    exact look1_sound ctx (rIdx_R _) (rIdx_le _) (rIdx_inj _) 14 _ _ _ _ _ _ hneg hst hcod k' hk hl hm
  apply imp_with hs (Or.inl rfl) (by decide +kernel) (by decide) fastKnown
  right
  refine ⟨[(FF,1)],ffull,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact cover
end b2

section b3
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs436 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number436 : chk [] qs436 436 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p436 : Imp [] 436 6 := by
  apply lowerRule qs436 436 6 (by decide +kernel) (by decide) _ number436
  intro x h
  simp [qs436] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs692 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number692 : chk [] qs692 692 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p692 : Imp [] 692 6 := by
  apply lowerRule qs692 692 6 (by decide +kernel) (by decide) _ number692
  intro x h
  simp [qs692] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs806 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number806 : chk [] qs806 806 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p806 : Imp [] 806 6 := by
  apply lowerRule qs806 806 6 (by decide +kernel) (by decide) _ number806
  intro x h
  simp [qs806] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs820 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number820 : chk [] qs820 820 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p820 : Imp [] 820 6 := by
  apply lowerRule qs820 820 6 (by decide +kernel) (by decide) _ number820
  intro x h
  simp [qs820] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1318 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1318 : chk [] qs1318 1318 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1318 : Imp [] 1318 6 := by
  apply lowerRule qs1318 1318 6 (by decide +kernel) (by decide) _ number1318
  intro x h
  simp [qs1318] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1324 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1324 : chk [] qs1324 1324 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1324 : Imp [] 1324 6 := by
  apply lowerRule qs1324 1324 6 (by decide +kernel) (by decide) _ number1324
  intro x h
  simp [qs1324] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1574 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1574 : chk [] qs1574 1574 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1574 : Imp [] 1574 6 := by
  apply lowerRule qs1574 1574 6 (by decide +kernel) (by decide) _ number1574
  intro x h
  simp [qs1574] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1580 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1580 : chk [] qs1580 1580 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1580 : Imp [] 1580 6 := by
  apply lowerRule qs1580 1580 6 (by decide +kernel) (by decide) _ number1580
  intro x h
  simp [qs1580] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1684 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1684 : chk [] qs1684 1684 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1684 : Imp [] 1684 6 := by
  apply lowerRule qs1684 1684 6 (by decide +kernel) (by decide) _ number1684
  intro x h
  simp [qs1684] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1798 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1798 : chk [] qs1798 1798 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1798 : Imp [] 1798 6 := by
  apply lowerRule qs1798 1798 6 (by decide +kernel) (by decide) _ number1798
  intro x h
  simp [qs1798] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1812 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1812 : chk [] qs1812 1812 (6-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1812 : Imp [] 1812 6 := by
  apply lowerRule qs1812 1812 6 (by decide +kernel) (by decide) _ number1812
  intro x h
  simp [qs1812] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs554 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number554 : chk [] qs554 554 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p554 : Imp [] 554 7 := by
  apply lowerRule qs554 554 7 (by decide +kernel) (by decide) _ number554
  intro x h
  simp [qs554] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs664 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number664 : chk [] qs664 664 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p664 : Imp [] 664 7 := by
  apply lowerRule qs664 664 7 (by decide +kernel) (by decide) _ number664
  intro x h
  simp [qs664] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs690 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number690 : chk [] qs690 690 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p690 : Imp [] 690 7 := by
  apply lowerRule qs690 690 7 (by decide +kernel) (by decide) _ number690
  intro x h
  simp [qs690] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs778 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number778 : chk [] qs778 778 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p778 : Imp [] 778 7 := by
  apply lowerRule qs778 778 7 (by decide +kernel) (by decide) _ number778
  intro x h
  simp [qs778] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs792 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number792 : chk [] qs792 792 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p792 : Imp [] 792 7 := by
  apply lowerRule qs792 792 7 (by decide +kernel) (by decide) _ number792
  intro x h
  simp [qs792] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs818 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number818 : chk [] qs818 818 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p818 : Imp [] 818 7 := by
  apply lowerRule qs818 818 7 (by decide +kernel) (by decide) _ number818
  intro x h
  simp [qs818] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs914 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number914 : chk [] qs914 914 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p914 : Imp [] 914 7 := by
  apply lowerRule qs914 914 7 (by decide +kernel) (by decide) _ number914
  intro x h
  simp [qs914] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1066 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1066 : chk [] qs1066 1066 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1066 : Imp [] 1066 7 := by
  apply lowerRule qs1066 1066 7 (by decide +kernel) (by decide) _ number1066
  intro x h
  simp [qs1066] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1202 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1202 : chk [] qs1202 1202 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1202 : Imp [] 1202 7 := by
  apply lowerRule qs1202 1202 7 (by decide +kernel) (by decide) _ number1202
  intro x h
  simp [qs1202] at h
end PriceAtlas
end b3

section b4
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs294 : List (Nat × Nat) := [(806,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number294 : chk [] qs294 294 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p294 : Imp [] 294 7 := by
  apply lowerRule qs294 294 7 (by decide +kernel) (by decide) _ number294
  exact (listedCons p806 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs308 : List (Nat × Nat) := [(436,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number308 : chk [] qs308 308 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p308 : Imp [] 308 7 := by
  apply lowerRule qs308 308 7 (by decide +kernel) (by decide) _ number308
  exact (listedCons p436 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs550 : List (Nat × Nat) := [(806,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number550 : chk [] qs550 550 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p550 : Imp [] 550 7 := by
  apply lowerRule qs550 550 7 (by decide +kernel) (by decide) _ number550
  exact (listedCons p806 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs660 : List (Nat × Nat) := [(692,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number660 : chk [] qs660 660 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p660 : Imp [] 660 7 := by
  apply lowerRule qs660 660 7 (by decide +kernel) (by decide) _ number660
  exact (listedCons p692 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs674 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number674 : chk [] qs674 674 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p674 : Imp [] 674 7 := by
  apply lowerRule qs674 674 7 (by decide +kernel) (by decide) _ number674
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs774 : List (Nat × Nat) := [(806,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number774 : chk [] qs774 774 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p774 : Imp [] 774 7 := by
  apply lowerRule qs774 774 7 (by decide +kernel) (by decide) _ number774
  exact (listedCons p806 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs788 : List (Nat × Nat) := [(820,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number788 : chk [] qs788 788 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p788 : Imp [] 788 7 := by
  apply lowerRule qs788 788 7 (by decide +kernel) (by decide) _ number788
  exact (listedCons p820 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs804 : List (Nat × Nat) := [(806,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number804 : chk [] qs804 804 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p804 : Imp [] 804 7 := by
  apply lowerRule qs804 804 7 (by decide +kernel) (by decide) _ number804
  exact (listedCons p806 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs898 : List (Nat × Nat) := [(914,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number898 : chk [] qs898 898 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p898 : Imp [] 898 7 := by
  apply lowerRule qs898 898 7 (by decide +kernel) (by decide) _ number898
  exact (listedCons p914 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs912 : List (Nat × Nat) := [(914,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number912 : chk [] qs912 912 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p912 : Imp [] 912 7 := by
  apply lowerRule qs912 912 7 (by decide +kernel) (by decide) _ number912
  exact (listedCons p914 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1062 : List (Nat × Nat) := [(1318,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1062 : chk [] qs1062 1062 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1062 : Imp [] 1062 7 := by
  apply lowerRule qs1062 1062 7 (by decide +kernel) (by decide) _ number1062
  exact (listedCons p1318 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1068 : List (Nat × Nat) := [(1324,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1068 : chk [] qs1068 1068 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1068 : Imp [] 1068 7 := by
  apply lowerRule qs1068 1068 7 (by decide +kernel) (by decide) _ number1068
  exact (listedCons p1324 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1186 : List (Nat × Nat) := [(1202,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1186 : chk [] qs1186 1186 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1186 : Imp [] 1186 7 := by
  apply lowerRule qs1186 1186 7 (by decide +kernel) (by decide) _ number1186
  exact (listedCons p1202 listedNil)
end PriceAtlas
end b4

section b5
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1208 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1208 : chk [] qs1208 1208 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1208 : Imp [] 1208 7 := by
  apply lowerRule qs1208 1208 7 (by decide +kernel) (by decide) _ number1208
  intro x h
  simp [qs1208] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1290 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1290 : chk [] qs1290 1290 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1290 : Imp [] 1290 7 := by
  apply lowerRule qs1290 1290 7 (by decide +kernel) (by decide) _ number1290
  intro x h
  simp [qs1290] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1330 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1330 : chk [] qs1330 1330 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1330 : Imp [] 1330 7 := by
  apply lowerRule qs1330 1330 7 (by decide +kernel) (by decide) _ number1330
  intro x h
  simp [qs1330] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1336 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1336 : chk [] qs1336 1336 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1336 : Imp [] 1336 7 := by
  apply lowerRule qs1336 1336 7 (by decide +kernel) (by decide) _ number1336
  intro x h
  simp [qs1336] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1425 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1425 : chk [] qs1425 1425 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1425 : Imp [] 1425 7 := by
  apply lowerRule qs1425 1425 7 (by decide +kernel) (by decide) _ number1425
  intro x h
  simp [qs1425] at h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1426 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1426 : chk [] qs1426 1426 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1426 : Imp [] 1426 7 := by
  apply lowerRule qs1426 1426 7 (by decide +kernel) (by decide) _ number1426
  intro x h
  simp [qs1426] at h
end PriceAtlas
end b5

section b6
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1192 : List (Nat × Nat) := [(1208,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1192 : chk [] qs1192 1192 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1192 : Imp [] 1192 7 := by
  apply lowerRule qs1192 1192 7 (by decide +kernel) (by decide) _ number1192
  exact (listedCons p1208 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1286 : List (Nat × Nat) := [(1318,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1286 : chk [] qs1286 1286 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1286 : Imp [] 1286 7 := by
  apply lowerRule qs1286 1286 7 (by decide +kernel) (by decide) _ number1286
  exact (listedCons p1318 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1316 : List (Nat × Nat) := [(1318,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1316 : chk [] qs1316 1316 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1316 : Imp [] 1316 7 := by
  apply lowerRule qs1316 1316 7 (by decide +kernel) (by decide) _ number1316
  exact (listedCons p1318 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1409 : List (Nat × Nat) := [(1425,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1409 : chk [] qs1409 1409 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1409 : Imp [] 1409 7 := by
  apply lowerRule qs1409 1409 7 (by decide +kernel) (by decide) _ number1409
  exact (listedCons p1425 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1410 : List (Nat × Nat) := [(1426,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1410 : chk [] qs1410 1410 (7-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1410 : Imp [] 1410 7 := by
  apply lowerRule qs1410 1410 7 (by decide +kernel) (by decide) _ number1410
  exact (listedCons p1426 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs178 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number178 : chk [] qs178 178 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p178 : Imp [] 178 8 := by
  apply lowerRule qs178 178 8 (by decide +kernel) (by decide) _ number178
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs306 : List (Nat × Nat) := [(818,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number306 : chk [] qs306 306 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p306 : Imp [] 306 8 := by
  apply lowerRule qs306 306 8 (by decide +kernel) (by decide) _ number306
  exact (listedCons p818 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs562 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number562 : chk [] qs562 562 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p562 : Imp [] 562 8 := by
  apply lowerRule qs562 562 8 (by decide +kernel) (by decide) _ number562
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs658 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number658 : chk [] qs658 658 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p658 : Imp [] 658 8 := by
  apply lowerRule qs658 658 8 (by decide +kernel) (by decide) _ number658
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs688 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number688 : chk [] qs688 688 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p688 : Imp [] 688 8 := by
  apply lowerRule qs688 688 8 (by decide +kernel) (by decide) _ number688
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs786 : List (Nat × Nat) := [(818,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number786 : chk [] qs786 786 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p786 : Imp [] 786 8 := by
  apply lowerRule qs786 786 8 (by decide +kernel) (by decide) _ number786
  exact (listedCons p818 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs802 : List (Nat × Nat) := [(818,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number802 : chk [] qs802 802 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p802 : Imp [] 802 8 := by
  apply lowerRule qs802 802 8 (by decide +kernel) (by decide) _ number802
  exact (listedCons p818 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs816 : List (Nat × Nat) := [(818,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number816 : chk [] qs816 816 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p816 : Imp [] 816 8 := by
  apply lowerRule qs816 816 8 (by decide +kernel) (by decide) _ number816
  exact (listedCons p818 listedNil)
end PriceAtlas
end b6

section b7
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1074 : List (Nat × Nat) := [(1202,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1074 : chk [] qs1074 1074 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1074 : Imp [] 1074 8 := by
  apply lowerRule qs1074 1074 8 (by decide +kernel) (by decide) _ number1074
  exact (listedCons p1202 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1080 : List (Nat × Nat) := [(1208,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1080 : chk [] qs1080 1080 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1080 : Imp [] 1080 8 := by
  apply lowerRule qs1080 1080 8 (by decide +kernel) (by decide) _ number1080
  exact (listedCons p1208 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1169 : List (Nat × Nat) := [(1425,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1169 : chk [] qs1169 1169 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1169 : Imp [] 1169 8 := by
  apply lowerRule qs1169 1169 8 (by decide +kernel) (by decide) _ number1169
  exact (listedCons p1425 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1170 : List (Nat × Nat) := [(1202,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1170 : chk [] qs1170 1170 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1170 : Imp [] 1170 8 := by
  apply lowerRule qs1170 1170 8 (by decide +kernel) (by decide) _ number1170
  exact (listedCons p1202 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1176 : List (Nat × Nat) := [(1208,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1176 : chk [] qs1176 1176 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1176 : Imp [] 1176 8 := by
  apply lowerRule qs1176 1176 8 (by decide +kernel) (by decide) _ number1176
  exact (listedCons p1208 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1200 : List (Nat × Nat) := [(1202,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1200 : chk [] qs1200 1200 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1200 : Imp [] 1200 8 := by
  apply lowerRule qs1200 1200 8 (by decide +kernel) (by decide) _ number1200
  exact (listedCons p1202 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1297 : List (Nat × Nat) := [(1425,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1297 : chk [] qs1297 1297 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1297 : Imp [] 1297 8 := by
  apply lowerRule qs1297 1297 8 (by decide +kernel) (by decide) _ number1297
  exact (listedCons p1425 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1298 : List (Nat × Nat) := [(1330,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1298 : chk [] qs1298 1298 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1298 : Imp [] 1298 8 := by
  apply lowerRule qs1298 1298 8 (by decide +kernel) (by decide) _ number1298
  exact (listedCons p1330 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1304 : List (Nat × Nat) := [(1336,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1304 : chk [] qs1304 1304 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1304 : Imp [] 1304 8 := by
  apply lowerRule qs1304 1304 8 (by decide +kernel) (by decide) _ number1304
  exact (listedCons p1336 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1314 : List (Nat × Nat) := [(1330,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1314 : chk [] qs1314 1314 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1314 : Imp [] 1314 8 := by
  apply lowerRule qs1314 1314 8 (by decide +kernel) (by decide) _ number1314
  exact (listedCons p1330 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1320 : List (Nat × Nat) := [(1336,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1320 : chk [] qs1320 1320 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1320 : Imp [] 1320 8 := by
  apply lowerRule qs1320 1320 8 (by decide +kernel) (by decide) _ number1320
  exact (listedCons p1336 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1328 : List (Nat × Nat) := [(1330,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1328 : chk [] qs1328 1328 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1328 : Imp [] 1328 8 := by
  apply lowerRule qs1328 1328 8 (by decide +kernel) (by decide) _ number1328
  exact (listedCons p1330 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1424 : List (Nat × Nat) := [(1425,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1424 : chk [] qs1424 1424 (8-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1424 : Imp [] 1424 8 := by
  apply lowerRule qs1424 1424 8 (by decide +kernel) (by decide) _ number1424
  exact (listedCons p1425 listedNil)
end PriceAtlas
end b7

section b8
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs292 : List (Nat × Nat) := [(436,6),(806,6),(820,6),(1318,6),(1324,6),(294,7),(308,7),(804,7),(1316,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number292 : chk [] qs292 292 (9-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p292 : Imp [] 292 9 := by
  apply lowerRule qs292 292 9 (by decide +kernel) (by decide) _ number292
  exact (listedCons p436 (listedCons p806 (listedCons p820 (listedCons p1318 (listedCons p1324 (listedCons p294 (listedCons p308 (listedCons p804 (listedCons p1316 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1153 : List (Nat × Nat) := [(1425,7),(1169,8),(1409,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1153 : chk [] qs1153 1153 (9-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1153 : Imp [] 1153 9 := by
  apply lowerRule qs1153 1153 9 (by decide +kernel) (by decide) _ number1153
  exact (listedCons p1425 (listedCons p1169 (listedCons p1409 listedNil)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs546 : List (Nat × Nat) := [(690,7),(818,7),(562,8),(802,8),(806,6),(1574,6),(550,7),(554,7),(674,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number546 : chk [] qs546 546 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p546 : Imp [] 546 10 := by
  apply lowerRule qs546 546 10 (by decide +kernel) (by decide) _ number546
  exact (listedCons p690 (listedCons p818 (listedCons p562 (listedCons p802 (listedCons p806 (listedCons p1574 (listedCons p550 (listedCons p554 (listedCons p674 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs656 : List (Nat × Nat) := [(690,7),(914,7),(658,8),(688,8),(692,6),(1684,6),(660,7),(664,7),(912,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number656 : chk [] qs656 656 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p656 : Imp [] 656 10 := by
  apply lowerRule qs656 656 10 (by decide +kernel) (by decide) _ number656
  exact (listedCons p690 (listedCons p914 (listedCons p658 (listedCons p688 (listedCons p692 (listedCons p1684 (listedCons p660 (listedCons p664 (listedCons p912 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs770 : List (Nat × Nat) := [(818,7),(914,7),(786,8),(802,8),(806,6),(1798,6),(774,7),(778,7),(898,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number770 : chk [] qs770 770 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p770 : Imp [] 770 10 := by
  apply lowerRule qs770 770 10 (by decide +kernel) (by decide) _ number770
  exact (listedCons p818 (listedCons p914 (listedCons p786 (listedCons p802 (listedCons p806 (listedCons p1798 (listedCons p774 (listedCons p778 (listedCons p898 listedNil)))))))))
end PriceAtlas
end b8

section b9
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs784 : List (Nat × Nat) := [(818,7),(914,7),(786,8),(816,8),(820,6),(1812,6),(788,7),(792,7),(912,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number784 : chk [] qs784 784 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p784 : Imp [] 784 10 := by
  apply lowerRule qs784 784 10 (by decide +kernel) (by decide) _ number784
  exact (listedCons p818 (listedCons p914 (listedCons p786 (listedCons p816 (listedCons p820 (listedCons p1812 (listedCons p788 (listedCons p792 (listedCons p912 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1058 : List (Nat × Nat) := [(1202,7),(1330,7),(1074,8),(1314,8),(1318,6),(1574,6),(1062,7),(1066,7),(1186,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1058 : chk [] qs1058 1058 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1058 : Imp [] 1058 10 := by
  apply lowerRule qs1058 1058 10 (by decide +kernel) (by decide) _ number1058
  exact (listedCons p1202 (listedCons p1330 (listedCons p1074 (listedCons p1314 (listedCons p1318 (listedCons p1574 (listedCons p1062 (listedCons p1066 (listedCons p1186 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1064 : List (Nat × Nat) := [(1208,7),(1336,7),(1080,8),(1320,8),(1324,6),(1580,6),(1066,7),(1068,7),(1192,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1064 : chk [] qs1064 1064 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1064 : Imp [] 1064 10 := by
  apply lowerRule qs1064 1064 10 (by decide +kernel) (by decide) _ number1064
  exact (listedCons p1208 (listedCons p1336 (listedCons p1080 (listedCons p1320 (listedCons p1324 (listedCons p1580 (listedCons p1066 (listedCons p1068 (listedCons p1192 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1168 : List (Nat × Nat) := [(1202,7),(1208,7),(1425,7),(1426,7),(1169,8),(1170,8),(1176,8),(1200,8),(1424,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1168 : chk [] qs1168 1168 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1168 : Imp [] 1168 10 := by
  apply lowerRule qs1168 1168 10 (by decide +kernel) (by decide) _ number1168
  exact (listedCons p1202 (listedCons p1208 (listedCons p1425 (listedCons p1426 (listedCons p1169 (listedCons p1170 (listedCons p1176 (listedCons p1200 (listedCons p1424 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1282 : List (Nat × Nat) := [(1330,7),(1426,7),(1298,8),(1314,8),(1318,6),(1798,6),(1286,7),(1290,7),(1410,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1282 : chk [] qs1282 1282 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1282 : Imp [] 1282 10 := by
  apply lowerRule qs1282 1282 10 (by decide +kernel) (by decide) _ number1282
  exact (listedCons p1330 (listedCons p1426 (listedCons p1298 (listedCons p1314 (listedCons p1318 (listedCons p1798 (listedCons p1286 (listedCons p1290 (listedCons p1410 listedNil)))))))))
end PriceAtlas
end b9

section b10
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs144 : List (Nat × Nat) := [(656,10),(1168,10),(690,7),(914,7),(1202,7),(1208,7),(1425,7),(1426,7),(178,8),(1176,8),(1424,8),(1200,8),(1170,8),(1169,8),(688,8),(658,8),(664,7),(912,7),(660,7)]
end PriceAtlas
end b10

section b11
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X0 : chk [] qs144 144 (12-1) 0 0x3ebfabeafebfeffffffffffbfeeffbfafebfebfeffffeffffaffab 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X1 : chk [] qs144 144 (12-1) 0 0x4 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X2 : chk [] qs144 144 (12-1) 0 0x10 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X3 : chk [] qs144 144 (12-1) 0 0x40 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X4 : chk [] qs144 144 (12-1) 0 0x10000 0=false := by decide +kernel
end PriceAtlas
end b11

section b12
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X5 : chk [] qs144 144 (12-1) 0 0x40000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X6 : chk [] qs144 144 (12-1) 0 0x1000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X7 : chk [] qs144 144 (12-1) 0 0x100000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X8 : chk [] qs144 144 (12-1) 0 0x40000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X9 : chk [] qs144 144 (12-1) 0 0x100000000000000000 0=false := by decide +kernel
end PriceAtlas
end b12

section b13
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X10 : chk [] qs144 144 (12-1) 0 0x40000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X11 : chk [] qs144 144 (12-1) 0 0x100000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X12 : chk [] qs144 144 (12-1) 0 0x10000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X13 : chk [] qs144 144 (12-1) 0 0x40000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X14 : chk [] qs144 144 (12-1) 0 0x4000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b13

section b14
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X15 : chk [] qs144 144 (12-1) 0 0x1000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X16 : chk [] qs144 144 (12-1) 0 0x10000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X17 : chk [] qs144 144 (12-1) 0 0x4000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X18 : chk [] qs144 144 (12-1) 0 0x100000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X19 : chk [] qs144 144 (12-1) 0 0x40000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b14

section b15
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X20 : chk [] qs144 144 (12-1) 0 0x100000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X21 : chk [] qs144 144 (12-1) 0 0x10000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X22 : chk [] qs144 144 (12-1) 0 0x40000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X23 : chk [] qs144 144 (12-1) 0 0x100000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X24 : chk [] qs144 144 (12-1) 0 0x4000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b15

section b16
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X25 : chk [] qs144 144 (12-1) 0 0x10000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X26 : chk [] qs144 144 (12-1) 0 0x40000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X27 : chk [] qs144 144 (12-1) 0 0x4000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr144X28 : chk [] qs144 144 (12-1) 0 0x10000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b16

section b17
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r144 : List (Nat × Nat) := [(25813324951392395976026915569823919242966945854458500550162579371,1),(4,0),(16,0),(64,0),(65536,0),(262144,0),(68719476736,0),(72057594037927936,0),(73786976294838206464,0),(295147905179352825856,0),(302231454903657293676544,0),(1208925819614629174706176,0),(309485009821345068724781056,0),(1237940039285380274899124224,0),(316912650057057350374175801344,0),(324518553658426726783156020576256,0),(5192296858534827628530496329220096,0),(5316911983139663491615228241121378304,0),(23384026197294446691258957323460528314494920687616,0),(23945242826029513411849172299223580994042798784118784,0),(95780971304118053647396689196894323976171195136475136,0),(24519928653854221733733552434404946937899825954937634816,0),(98079714615416886934934209737619787751599303819750539264,0),(392318858461667547739736838950479151006397215279002157056,0),(25108406941546723055343157692830665664409421777856138051584,0),(100433627766186892221372630771322662657637687111424552206336,0),(401734511064747568885490523085290650630550748445698208825344,0),(102844034832575377634685573909834406561420991602098741459288064,0),(411376139330301510538742295639337626245683966408394965837152256,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p144 : Imp [] 144 12 := by
  apply imp_zero (Q:=qs144) (Or.inl rfl) (by decide +kernel) (by decide)
  · exact (listedCons p656 (listedCons p1168 (listedCons p690 (listedCons p914 (listedCons p1202 (listedCons p1208 (listedCons p1425 (listedCons p1426 (listedCons p178 (listedCons p1176 (listedCons p1424 (listedCons p1200 (listedCons p1170 (listedCons p1169 (listedCons p688 (listedCons p658 (listedCons p664 (listedCons p912 (listedCons p660 listedNil)))))))))))))))))))
  · refine Or.inr ⟨r144,by decide +kernel,?_⟩
    exact (listedCons nr144X0 (listedCons nr144X1 (listedCons nr144X2 (listedCons nr144X3 (listedCons nr144X4 (listedCons nr144X5 (listedCons nr144X6 (listedCons nr144X7 (listedCons nr144X8 (listedCons nr144X9 (listedCons nr144X10 (listedCons nr144X11 (listedCons nr144X12 (listedCons nr144X13 (listedCons nr144X14 (listedCons nr144X15 (listedCons nr144X16 (listedCons nr144X17 (listedCons nr144X18 (listedCons nr144X19 (listedCons nr144X20 (listedCons nr144X21 (listedCons nr144X22 (listedCons nr144X23 (listedCons nr144X24 (listedCons nr144X25 (listedCons nr144X26 (listedCons nr144X27 (listedCons nr144X28 listedNil)))))))))))))))))))))))))))))
end PriceAtlas
end b17

section b18
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs16 : List (Nat × Nat) := [(144,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number16 : chk [] qs16 16 (13-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p16 : Imp [] 16 13 := by
  apply lowerRule qs16 16 13 (by decide +kernel) (by decide) _ number16
  exact (listedCons p144 listedNil)
end PriceAtlas
end b18

section b19
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1296 : List (Nat × Nat) := [(1330,7),(1336,7),(1425,7),(1426,7),(1297,8),(1298,8),(1304,8),(1328,8),(1424,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1296 : chk [] qs1296 1296 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1296 : Imp [] 1296 10 := by
  apply lowerRule qs1296 1296 10 (by decide +kernel) (by decide) _ number1296
  exact (listedCons p1330 (listedCons p1336 (listedCons p1425 (listedCons p1426 (listedCons p1297 (listedCons p1298 (listedCons p1304 (listedCons p1328 (listedCons p1424 listedNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs288 : List (Nat × Nat) := [(818,7),(1330,7),(1336,7),(306,8),(802,8),(816,8),(1314,8),(1320,8),(1328,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number288 : chk [] qs288 288 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p288 : Imp [] 288 11 := by
  apply lowerRule qs288 288 11 (by decide +kernel) (by decide) _ number288
  exact (listedCons p818 (listedCons p1330 (listedCons p1336 (listedCons p306 (listedCons p802 (listedCons p816 (listedCons p1314 (listedCons p1320 (listedCons p1328 listedNil)))))))))
end PriceAtlas
end b19

section b20
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1280 : List (Nat × Nat) := [(1282,10),(1296,10),(1330,7),(1336,7),(1425,7),(1426,7),(1297,8),(1298,8),(1304,8),(1424,8),(1328,8),(1320,8),(1314,8),(1410,7),(1409,7),(1316,7),(1290,7),(1286,7),(1812,6),(1798,6),(1324,6)]
end PriceAtlas
end b20

section b21
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X0 : chk [] qs1280 1280 (12-1) 0 0x3eeffeafebfabeeffafeffeefefbbefeebbeebfbafbffbffffbffe 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X1 : chk [] qs1280 1280 (12-1) 0 0x1 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X2 : chk [] qs1280 1280 (12-1) 0 0x4000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X3 : chk [] qs1280 1280 (12-1) 0 0x400000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X4 : chk [] qs1280 1280 (12-1) 0 0x400000000000 0=false := by decide +kernel
end PriceAtlas
end b21

section b22
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X5 : chk [] qs1280 1280 (12-1) 0 0x10000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X6 : chk [] qs1280 1280 (12-1) 0 0x40000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X7 : chk [] qs1280 1280 (12-1) 0 0x400000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X8 : chk [] qs1280 1280 (12-1) 0 0x40000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X9 : chk [] qs1280 1280 (12-1) 0 0x100000000000000000 0=false := by decide +kernel
end PriceAtlas
end b22

section b23
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X10 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X11 : chk [] qs1280 1280 (12-1) 0 0x40000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X12 : chk [] qs1280 1280 (12-1) 0 0x400000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X13 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X14 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b23

section b24
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X15 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X16 : chk [] qs1280 1280 (12-1) 0 0x40000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X17 : chk [] qs1280 1280 (12-1) 0 0x400000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X18 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X19 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b24

section b25
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X20 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X21 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X22 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X23 : chk [] qs1280 1280 (12-1) 0 0x4000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X24 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b25

section b26
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X25 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X26 : chk [] qs1280 1280 (12-1) 0 0x400000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X27 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X28 : chk [] qs1280 1280 (12-1) 0 0x4000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X29 : chk [] qs1280 1280 (12-1) 0 0x400000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b26

section b27
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X30 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X31 : chk [] qs1280 1280 (12-1) 0 0x100000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X32 : chk [] qs1280 1280 (12-1) 0 0x400000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X33 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X34 : chk [] qs1280 1280 (12-1) 0 0x1000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b27

section b28
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr1280X35 : chk [] qs1280 1280 (12-1) 0 0x10000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b28

section b29
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r1280 : List (Nat × Nat) := [(25890977528487238387273576365892104383047992811133928798624399358,1),(1,0),(16384,0),(17179869184,0),(70368744177664,0),(4503599627370496,0),(18014398509481984,0),(288230376151711744,0),(73786976294838206464,0),(295147905179352825856,0),(4722366482869645213696,0),(302231454903657293676544,0),(4835703278458516698824704,0),(19342813113834066795298816,0),(309485009821345068724781056,0),(79228162514264337593543950336,0),(5070602400912917605986812821504,0),(81129638414606681695789005144064,0),(5192296858534827628530496329220096,0),(1329227995784915872903807060280344576,0),(21267647932558653966460912964485513216,0),(87112285931760246646623899502532662132736,0),(22300745198530623141535718272648361505980416,0),(89202980794122492566142873090593446023921664,0),(91343852333181432387730302044767688728495783936,0),(1461501637330902918203684832716283019655932542976,0),(93536104789177786765035829293842113257979682750464,0),(374144419156711147060143317175368453031918731001856,0),(1496577676626844588240573268701473812127674924007424,0),(383123885216472214589586756787577295904684780545900544,0),(1532495540865888858358347027150309183618739122183602176,0),(392318858461667547739736838950479151006397215279002157056,0),(1569275433846670190958947355801916604025588861116008628224,0),(6277101735386680763835789423207666416102355444464034512896,0),(25711008708143844408671393477458601640355247900524685364822016,0),(411376139330301510538742295639337626245683966408394965837152256,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1280 : Imp [] 1280 12 := by
  apply imp_zero (Q:=qs1280) (Or.inl rfl) (by decide +kernel) (by decide)
  · exact (listedCons p1282 (listedCons p1296 (listedCons p1330 (listedCons p1336 (listedCons p1425 (listedCons p1426 (listedCons p1297 (listedCons p1298 (listedCons p1304 (listedCons p1424 (listedCons p1328 (listedCons p1320 (listedCons p1314 (listedCons p1410 (listedCons p1409 (listedCons p1316 (listedCons p1290 (listedCons p1286 (listedCons p1812 (listedCons p1798 (listedCons p1324 listedNil)))))))))))))))))))))
  · refine Or.inr ⟨r1280,by decide +kernel,?_⟩
    exact (listedCons nr1280X0 (listedCons nr1280X1 (listedCons nr1280X2 (listedCons nr1280X3 (listedCons nr1280X4 (listedCons nr1280X5 (listedCons nr1280X6 (listedCons nr1280X7 (listedCons nr1280X8 (listedCons nr1280X9 (listedCons nr1280X10 (listedCons nr1280X11 (listedCons nr1280X12 (listedCons nr1280X13 (listedCons nr1280X14 (listedCons nr1280X15 (listedCons nr1280X16 (listedCons nr1280X17 (listedCons nr1280X18 (listedCons nr1280X19 (listedCons nr1280X20 (listedCons nr1280X21 (listedCons nr1280X22 (listedCons nr1280X23 (listedCons nr1280X24 (listedCons nr1280X25 (listedCons nr1280X26 (listedCons nr1280X27 (listedCons nr1280X28 (listedCons nr1280X29 (listedCons nr1280X30 (listedCons nr1280X31 (listedCons nr1280X32 (listedCons nr1280X33 (listedCons nr1280X34 (listedCons nr1280X35 listedNil))))))))))))))))))))))))))))))))))))
end PriceAtlas
end b29

section b30
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1024 : List (Nat × Nat) := [(1280,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1024 : chk [] qs1024 1024 (13-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1024 : Imp [] 1024 13 := by
  apply lowerRule qs1024 1024 13 (by decide +kernel) (by decide) _ number1024
  exact (listedCons p1280 listedNil)
end PriceAtlas
end b30

section b31
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs258 : List (Nat × Nat) := [(770,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number258 : chk [] qs258 258 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p258 : Imp [] 258 11 := by
  apply lowerRule qs258 258 11 (by decide +kernel) (by decide) _ number258
  exact (listedCons p770 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs514 : List (Nat × Nat) := [(546,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number514 : chk [] qs514 514 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p514 : Imp [] 514 11 := by
  apply lowerRule qs514 514 11 (by decide +kernel) (by decide) _ number514
  exact (listedCons p546 listedNil)
end PriceAtlas
end b31

section b32
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs528 : List (Nat × Nat) := [(656,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number528 : chk [] qs528 528 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p528 : Imp [] 528 11 := by
  apply lowerRule qs528 528 11 (by decide +kernel) (by decide) _ number528
  exact (listedCons p656 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs544 : List (Nat × Nat) := [(546,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number544 : chk [] qs544 544 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p544 : Imp [] 544 11 := by
  apply lowerRule qs544 544 11 (by decide +kernel) (by decide) _ number544
  exact (listedCons p546 listedNil)
end PriceAtlas
end b32

section b33
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs768 : List (Nat × Nat) := [(770,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number768 : chk [] qs768 768 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p768 : Imp [] 768 11 := by
  apply lowerRule qs768 768 11 (by decide +kernel) (by decide) _ number768
  exact (listedCons p770 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1026 : List (Nat × Nat) := [(1058,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1026 : chk [] qs1026 1026 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1026 : Imp [] 1026 11 := by
  apply lowerRule qs1026 1026 11 (by decide +kernel) (by decide) _ number1026
  exact (listedCons p1058 listedNil)
end PriceAtlas
end b33

section b34
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs512 : List (Nat × Nat) := [(546,10),(656,10),(770,10),(784,10),(514,11),(528,11),(544,11),(768,11),(690,7),(816,8),(786,8),(688,8),(658,8),(562,8),(802,8),(914,7),(818,7)]
end PriceAtlas
end b34

section b35
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X0 : chk [] qs512 512 (13-1) 0 0x2fffefbebfbbbfebfffffeeeffbefebfbbbffebfbeeeeebeefaffb 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X1 : chk [] qs512 512 (13-1) 0 0x4 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X2 : chk [] qs512 512 (13-1) 0 0x1000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X3 : chk [] qs512 512 (13-1) 0 0x4000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X4 : chk [] qs512 512 (13-1) 0 0x100000 0=false := by decide +kernel
end PriceAtlas
end b35

section b36
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X5 : chk [] qs512 512 (13-1) 0 0x1000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X6 : chk [] qs512 512 (13-1) 0 0x40000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X7 : chk [] qs512 512 (13-1) 0 0x100000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X8 : chk [] qs512 512 (13-1) 0 0x1000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X9 : chk [] qs512 512 (13-1) 0 0x10000000000 0=false := by decide +kernel
end PriceAtlas
end b36

section b37
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X10 : chk [] qs512 512 (13-1) 0 0x100000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X11 : chk [] qs512 512 (13-1) 0 0x1000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X12 : chk [] qs512 512 (13-1) 0 0x40000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X13 : chk [] qs512 512 (13-1) 0 0x4000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X14 : chk [] qs512 512 (13-1) 0 0x10000000000000000 0=false := by decide +kernel
end PriceAtlas
end b37

section b38
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X15 : chk [] qs512 512 (13-1) 0 0x40000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X16 : chk [] qs512 512 (13-1) 0 0x400000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X17 : chk [] qs512 512 (13-1) 0 0x4000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X18 : chk [] qs512 512 (13-1) 0 0x400000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X19 : chk [] qs512 512 (13-1) 0 0x1000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b38

section b39
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X20 : chk [] qs512 512 (13-1) 0 0x100000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X21 : chk [] qs512 512 (13-1) 0 0x4000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X22 : chk [] qs512 512 (13-1) 0 0x1000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X23 : chk [] qs512 512 (13-1) 0 0x10000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X24 : chk [] qs512 512 (13-1) 0 0x100000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b39

section b40
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X25 : chk [] qs512 512 (13-1) 0 0x400000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X26 : chk [] qs512 512 (13-1) 0 0x1000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X27 : chk [] qs512 512 (13-1) 0 0x400000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X28 : chk [] qs512 512 (13-1) 0 0x4000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X29 : chk [] qs512 512 (13-1) 0 0x40000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b40

section b41
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X30 : chk [] qs512 512 (13-1) 0 0x4000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X31 : chk [] qs512 512 (13-1) 0 0x10000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X32 : chk [] qs512 512 (13-1) 0 0x400000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X33 : chk [] qs512 512 (13-1) 0 0x10000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr512X34 : chk [] qs512 512 (13-1) 0 0x100000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b41

section b42
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r512 : List (Nat × Nat) := [(19745952654275826184192179376798931821123305584660414819541692411,1),(4,0),(4096,0),(16384,0),(1048576,0),(16777216,0),(1073741824,0),(4294967296,0),(68719476736,0),(1099511627776,0),(17592186044416,0),(281474976710656,0),(18014398509481984,0),(4611686018427387904,0),(18446744073709551616,0),(302231454903657293676544,0),(4835703278458516698824704,0),(77371252455336267181195264,0),(19807040628566084398385987584,0),(79228162514264337593543950336,0),(20282409603651670423947251286016,0),(1298074214633706907132624082305024,0),(1329227995784915872903807060280344576,0),(21267647932558653966460912964485513216,0),(340282366920938463463374607431768211456,0),(22835963083295358096932575511191922182123945984,0),(91343852333181432387730302044767688728495783936,0),(93536104789177786765035829293842113257979682750464,0),(1496577676626844588240573268701473812127674924007424,0),(23945242826029513411849172299223580994042798784118784,0),(6129982163463555433433388108601236734474956488734408704,0),(24519928653854221733733552434404946937899825954937634816,0),(1569275433846670190958947355801916604025588861116008628224,0),(100433627766186892221372630771322662657637687111424552206336,0),(6582018229284824168619876730229402019930943462534319453394436096,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p512 : Imp [] 512 13 := by
  apply imp_zero (Q:=qs512) (Or.inl rfl) (by decide +kernel) (by decide)
  · exact (listedCons p546 (listedCons p656 (listedCons p770 (listedCons p784 (listedCons p514 (listedCons p528 (listedCons p544 (listedCons p768 (listedCons p690 (listedCons p816 (listedCons p786 (listedCons p688 (listedCons p658 (listedCons p562 (listedCons p802 (listedCons p914 (listedCons p818 listedNil)))))))))))))))))
  · refine Or.inr ⟨r512,by decide +kernel,?_⟩
    exact (listedCons nr512X0 (listedCons nr512X1 (listedCons nr512X2 (listedCons nr512X3 (listedCons nr512X4 (listedCons nr512X5 (listedCons nr512X6 (listedCons nr512X7 (listedCons nr512X8 (listedCons nr512X9 (listedCons nr512X10 (listedCons nr512X11 (listedCons nr512X12 (listedCons nr512X13 (listedCons nr512X14 (listedCons nr512X15 (listedCons nr512X16 (listedCons nr512X17 (listedCons nr512X18 (listedCons nr512X19 (listedCons nr512X20 (listedCons nr512X21 (listedCons nr512X22 (listedCons nr512X23 (listedCons nr512X24 (listedCons nr512X25 (listedCons nr512X26 (listedCons nr512X27 (listedCons nr512X28 (listedCons nr512X29 (listedCons nr512X30 (listedCons nr512X31 (listedCons nr512X32 (listedCons nr512X33 (listedCons nr512X34 listedNil)))))))))))))))))))))))))))))))))))
end PriceAtlas
end b42

section b43
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs272 : List (Nat × Nat) := [(784,10),(1296,10),(818,7),(914,7),(1330,7),(1336,7),(1425,7),(1426,7),(306,8),(1304,8),(1424,8),(1328,8),(1298,8),(1297,8),(816,8),(786,8),(792,7),(912,7),(788,7),(308,7)]
end PriceAtlas
end b43

section b44
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X0 : chk [] qs272 272 (12-1) 0 0x2ffffeffefaffbfeefbfaefffffefbbaefffffbbfeeffffefbbfef 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X1 : chk [] qs272 272 (12-1) 0 0x10 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X2 : chk [] qs272 272 (12-1) 0 0x4000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X3 : chk [] qs272 272 (12-1) 0 0x40000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X4 : chk [] qs272 272 (12-1) 0 0x1000000 0=false := by decide +kernel
end PriceAtlas
end b44

section b45
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X5 : chk [] qs272 272 (12-1) 0 0x100000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X6 : chk [] qs272 272 (12-1) 0 0x1000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X7 : chk [] qs272 272 (12-1) 0 0x400000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X8 : chk [] qs272 272 (12-1) 0 0x4000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X9 : chk [] qs272 272 (12-1) 0 0x1000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b45

section b46
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X10 : chk [] qs272 272 (12-1) 0 0x10000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X11 : chk [] qs272 272 (12-1) 0 0x40000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X12 : chk [] qs272 272 (12-1) 0 0x400000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X13 : chk [] qs272 272 (12-1) 0 0x4000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X14 : chk [] qs272 272 (12-1) 0 0x100000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b46

section b47
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X15 : chk [] qs272 272 (12-1) 0 0x100000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X16 : chk [] qs272 272 (12-1) 0 0x1000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X17 : chk [] qs272 272 (12-1) 0 0x4000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X18 : chk [] qs272 272 (12-1) 0 0x400000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X19 : chk [] qs272 272 (12-1) 0 0x10000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b47

section b48
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X20 : chk [] qs272 272 (12-1) 0 0x100000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X21 : chk [] qs272 272 (12-1) 0 0x40000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X22 : chk [] qs272 272 (12-1) 0 0x10000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X23 : chk [] qs272 272 (12-1) 0 0x40000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X24 : chk [] qs272 272 (12-1) 0 0x1000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b48

section b49
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X25 : chk [] qs272 272 (12-1) 0 0x1000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr272X26 : chk [] qs272 272 (12-1) 0 0x100000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b49

section b50
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r272 : List (Nat × Nat) := [(19746048409190304172702485837992248177868042722767790666535387119,1),(16,0),(16384,0),(262144,0),(16777216,0),(17592186044416,0),(281474976710656,0),(288230376151711744,0),(4611686018427387904,0),(19342813113834066795298816,0),(309485009821345068724781056,0),(1237940039285380274899124224,0),(19807040628566084398385987584,0),(316912650057057350374175801344,0),(20282409603651670423947251286016,0),(340282366920938463463374607431768211456,0),(5444517870735015415413993718908291383296,0),(21778071482940061661655974875633165533184,0),(5575186299632655785383929568162090376495104,0),(356811923176489970264571492362373784095686656,0),(5708990770823839524233143877797980545530986496,0),(5846006549323611672814739330865132078623730171904,0),(5986310706507378352962293074805895248510699696029696,0),(23945242826029513411849172299223580994042798784118784,0),(1532495540865888858358347027150309183618739122183602176,0),(6277101735386680763835789423207666416102355444464034512896,0),(6582018229284824168619876730229402019930943462534319453394436096,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p272 : Imp [] 272 12 := by
  apply imp_zero (Q:=qs272) (Or.inl rfl) (by decide +kernel) (by decide)
  · exact (listedCons p784 (listedCons p1296 (listedCons p818 (listedCons p914 (listedCons p1330 (listedCons p1336 (listedCons p1425 (listedCons p1426 (listedCons p306 (listedCons p1304 (listedCons p1424 (listedCons p1328 (listedCons p1298 (listedCons p1297 (listedCons p816 (listedCons p786 (listedCons p792 (listedCons p912 (listedCons p788 (listedCons p308 listedNil))))))))))))))))))))
  · refine Or.inr ⟨r272,by decide +kernel,?_⟩
    exact (listedCons nr272X0 (listedCons nr272X1 (listedCons nr272X2 (listedCons nr272X3 (listedCons nr272X4 (listedCons nr272X5 (listedCons nr272X6 (listedCons nr272X7 (listedCons nr272X8 (listedCons nr272X9 (listedCons nr272X10 (listedCons nr272X11 (listedCons nr272X12 (listedCons nr272X13 (listedCons nr272X14 (listedCons nr272X15 (listedCons nr272X16 (listedCons nr272X17 (listedCons nr272X18 (listedCons nr272X19 (listedCons nr272X20 (listedCons nr272X21 (listedCons nr272X22 (listedCons nr272X23 (listedCons nr272X24 (listedCons nr272X25 (listedCons nr272X26 listedNil)))))))))))))))))))))))))))
end PriceAtlas
end b50

section b51
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs256 : List (Nat × Nat) := [(272,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number256 : chk [] qs256 256 (13-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p256 : Imp [] 256 13 := by
  apply lowerRule qs256 256 13 (by decide +kernel) (by decide) _ number256
  exact (listedCons p272 listedNil)
end PriceAtlas
end b51

section b52
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs128 : List (Nat × Nat) := [(144,12),(1168,10),(656,10),(1153,9),(1176,8),(1424,8),(1200,8),(1170,8),(1169,8),(688,8),(658,8),(178,8)]
end PriceAtlas
end b52

section b53
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X0 : chk [] qs128 128 (12-1) 0 0x2eeaebbefffbfbffaebffaffbffbffaffbaffafbaffaffefbfaffa 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X1 : chk [] qs128 128 (12-1) 0 0x1 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X2 : chk [] qs128 128 (12-1) 0 0x4 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X3 : chk [] qs128 128 (12-1) 0 0x1000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X4 : chk [] qs128 128 (12-1) 0 0x4000 0=false := by decide +kernel
end PriceAtlas
end b53

section b54
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X5 : chk [] qs128 128 (12-1) 0 0x400000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X6 : chk [] qs128 128 (12-1) 0 0x10000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X7 : chk [] qs128 128 (12-1) 0 0x10000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X8 : chk [] qs128 128 (12-1) 0 0x40000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X9 : chk [] qs128 128 (12-1) 0 0x10000000000000 0=false := by decide +kernel
end PriceAtlas
end b54

section b55
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X10 : chk [] qs128 128 (12-1) 0 0x40000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X11 : chk [] qs128 128 (12-1) 0 0x400000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X12 : chk [] qs128 128 (12-1) 0 0x10000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X13 : chk [] qs128 128 (12-1) 0 0x40000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X14 : chk [] qs128 128 (12-1) 0 0x10000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b55

section b56
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X15 : chk [] qs128 128 (12-1) 0 0x40000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X16 : chk [] qs128 128 (12-1) 0 0x400000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X17 : chk [] qs128 128 (12-1) 0 0x100000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X18 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X19 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b56

section b57
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X20 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X21 : chk [] qs128 128 (12-1) 0 0x100000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X22 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X23 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X24 : chk [] qs128 128 (12-1) 0 0x1000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b57

section b58
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X25 : chk [] qs128 128 (12-1) 0 0x10000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X26 : chk [] qs128 128 (12-1) 0 0x40000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X27 : chk [] qs128 128 (12-1) 0 0x40000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X28 : chk [] qs128 128 (12-1) 0 0x4000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X29 : chk [] qs128 128 (12-1) 0 0x10000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b58

section b59
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X30 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X31 : chk [] qs128 128 (12-1) 0 0x4000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X32 : chk [] qs128 128 (12-1) 0 0x10000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X33 : chk [] qs128 128 (12-1) 0 0x100000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X34 : chk [] qs128 128 (12-1) 0 0x400000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b59

section b60
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X35 : chk [] qs128 128 (12-1) 0 0x1000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X36 : chk [] qs128 128 (12-1) 0 0x10000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def nr128X37 : chk [] qs128 128 (12-1) 0 0x100000000000000000000000000000000000000000000000000000 0=false := by decide +kernel
end PriceAtlas
end b60

section b61
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r128 : List (Nat × Nat) := [(19300805713763159539899703865315582352945522436500810182271414266,1),(1,0),(4,0),(4096,0),(16384,0),(4194304,0),(268435456,0),(1099511627776,0),(4398046511104,0),(4503599627370496,0),(18014398509481984,0),(288230376151711744,0),(18446744073709551616,0),(73786976294838206464,0),(75557863725914323419136,0),(302231454903657293676544,0),(4835703278458516698824704,0),(4951760157141521099596496896,0),(19807040628566084398385987584,0),(81129638414606681695789005144064,0),(332306998946228968225951765070086144,0),(340282366920938463463374607431768211456,0),(1361129467683753853853498429727072845824,0),(5575186299632655785383929568162090376495104,0),(22300745198530623141535718272648361505980416,0),(356811923176489970264571492362373784095686656,0),(1427247692705959881058285969449495136382746624,0),(5846006549323611672814739330865132078623730171904,0),(1496577676626844588240573268701473812127674924007424,0),(24519928653854221733733552434404946937899825954937634816,0),(1569275433846670190958947355801916604025588861116008628224,0),(25108406941546723055343157692830665664409421777856138051584,0),(100433627766186892221372630771322662657637687111424552206336,0),(1606938044258990275541962092341162602522202993782792835301376,0),(6427752177035961102167848369364650410088811975131171341205504,0),(25711008708143844408671393477458601640355247900524685364822016,0),(411376139330301510538742295639337626245683966408394965837152256,0),(6582018229284824168619876730229402019930943462534319453394436096,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p128 : Imp [] 128 12 := by
  apply imp_zero (Q:=qs128) (Or.inl rfl) (by decide +kernel) (by decide)
  · exact (listedCons p144 (listedCons p1168 (listedCons p656 (listedCons p1153 (listedCons p1176 (listedCons p1424 (listedCons p1200 (listedCons p1170 (listedCons p1169 (listedCons p688 (listedCons p658 (listedCons p178 listedNil))))))))))))
  · refine Or.inr ⟨r128,by decide +kernel,?_⟩
    exact (listedCons nr128X0 (listedCons nr128X1 (listedCons nr128X2 (listedCons nr128X3 (listedCons nr128X4 (listedCons nr128X5 (listedCons nr128X6 (listedCons nr128X7 (listedCons nr128X8 (listedCons nr128X9 (listedCons nr128X10 (listedCons nr128X11 (listedCons nr128X12 (listedCons nr128X13 (listedCons nr128X14 (listedCons nr128X15 (listedCons nr128X16 (listedCons nr128X17 (listedCons nr128X18 (listedCons nr128X19 (listedCons nr128X20 (listedCons nr128X21 (listedCons nr128X22 (listedCons nr128X23 (listedCons nr128X24 (listedCons nr128X25 (listedCons nr128X26 (listedCons nr128X27 (listedCons nr128X28 (listedCons nr128X29 (listedCons nr128X30 (listedCons nr128X31 (listedCons nr128X32 (listedCons nr128X33 (listedCons nr128X34 (listedCons nr128X35 (listedCons nr128X36 (listedCons nr128X37 listedNil))))))))))))))))))))))))))))))))))))))
end PriceAtlas
end b61

section b62
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs32 : List (Nat × Nat) := [(546,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number32 : chk [] qs32 32 (12-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p32 : Imp [] 32 12 := by
  apply lowerRule qs32 32 12 (by decide +kernel) (by decide) _ number32
  exact (listedCons p546 listedNil)
end PriceAtlas
end b62

section b63
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1056 : List (Nat × Nat) := [(1058,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1056 : chk [] qs1056 1056 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1056 : Imp [] 1056 11 := by
  apply lowerRule qs1056 1056 11 (by decide +kernel) (by decide) _ number1056
  exact (listedCons p1058 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs2 : List (Nat × Nat) := [(546,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number2 : chk [] qs2 2 (12-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2 : Imp [] 2 12 := by
  apply lowerRule qs2 2 12 (by decide +kernel) (by decide) _ number2
  exact (listedCons p546 listedNil)
end PriceAtlas
end b63

section b64
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1032 : List (Nat × Nat) := [(1064,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1032 : chk [] qs1032 1032 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1032 : Imp [] 1032 11 := by
  apply lowerRule qs1032 1032 11 (by decide +kernel) (by decide) _ number1032
  exact (listedCons p1064 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1040 : List (Nat × Nat) := [(1168,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1040 : chk [] qs1040 1040 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1040 : Imp [] 1040 11 := by
  apply lowerRule qs1040 1040 11 (by decide +kernel) (by decide) _ number1040
  exact (listedCons p1168 listedNil)
end PriceAtlas
end b64

section b65
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs8 : List (Nat × Nat) := [(1064,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number8 : chk [] qs8 8 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p8 : Imp [] 8 11 := by
  apply lowerRule qs8 8 11 (by decide +kernel) (by decide) _ number8
  exact (listedCons p1064 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs34 : List (Nat × Nat) := [(546,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number34 : chk [] qs34 34 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p34 : Imp [] 34 11 := by
  apply lowerRule qs34 34 11 (by decide +kernel) (by decide) _ number34
  exact (listedCons p546 listedNil)
end PriceAtlas
end b65

section b66
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs1 : List (Nat × Nat) := [(1153,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number1 : chk [] qs1 1 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : Imp [] 1 11 := by
  apply lowerRule qs1 1 11 (by decide +kernel) (by decide) _ number1
  exact (listedCons p1153 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs4 : List (Nat × Nat) := [(292,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number4 : chk [] qs4 4 (11-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : Imp [] 4 11 := by
  apply lowerRule qs4 4 11 (by decide +kernel) (by decide) _ number4
  exact (listedCons p292 listedNil)
end PriceAtlas
end b66

section b67
namespace PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs18 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number18 : chk [] qs18 18 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18 : Imp [] 18 10 := by
  apply lowerRule qs18 18 10 (by decide +kernel) (by decide) _ number18
  exact (listedCons p690 listedNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def qs48 : List (Nat × Nat) := [(690,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def number48 : chk [] qs48 48 (10-1) 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p48 : Imp [] 48 10 := by
  apply lowerRule qs48 48 10 (by decide +kernel) (by decide) _ number48
  exact (listedCons p690 listedNil)
end PriceAtlas
end b67

section b68
open PriceAtlas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrices : ∀q∈fastQ, Imp [] q.1 q.2 := by
  exact (listedCons p16 (listedCons p1024 (listedCons p512 (listedCons p256 (listedCons p272 (listedCons p144 (listedCons p1280 (listedCons p128 (listedCons p32 (listedCons p2 (listedCons p1040 (listedCons p528 (listedCons p1056 (listedCons p1032 (listedCons p1026 (listedCons p768 (listedCons p544 (listedCons p514 (listedCons p288 (listedCons p258 (listedCons p34 (listedCons p1296 (listedCons p1168 (listedCons p784 (listedCons p656 (listedCons p1282 (listedCons p1064 (listedCons p1058 (listedCons p770 (listedCons p546 (listedCons p8 (listedCons p4 (listedCons p1 (listedCons p48 (listedCons p18 listedNil)))))))))))))))))))))))))))))))))))
end b68

section b69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Query where
  ord : Bool
  fuel : Nat
  k : Nat
  t : Nat
  lb : Nat
  z : Nat
  v : List W
  deriving DecidableEq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def runAt (l m g K : ℕ) (c : Query) : Bool :=
  bif c.ord then look1 l m g K c.fuel c.k c.t c.lb c.z c.v
  else look l m g c.fuel c.k c.t c.z c.v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def oneLevel (F : Query → Bool) (l m g K : ℕ) (c : Query) : Bool :=
  match c with
  | ⟨mode,0,k,t,_,_,v⟩ => feasible (pos t) l (k+1-t) v
  | ⟨mode,i+1,k,t,lb,z,v⟩ =>
    let unsort := fun n k t z v => F ⟨false,n,k,t,0,z,v⟩
    let sort := fun k t lb z v => F ⟨true,i,k,t,lb,z,v⟩
    let visit := fun y => bif mode then
      Bool.rec (motive := fun _ => Bool) (mv (unsort K) l m g k t z v y) true
        (nodeO lb (sort (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS)
      else mv (unsort i) l m g k t z v y
    Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k+1-t) v visit)
      (feasible (pos t) l (k + 1 - t) v) (Nat.ble v.length 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem oneLevel_eval (l m g K : Nat) (c : Query) :
    oneLevel (runAt l m g K) l m g K c = runAt l m g K c := by
  rcases c with ⟨s,n,k,t,lb,z,v⟩
  cases n <;> cases s <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def skipQueries (l m g K : ℕ) (done : List Query) (c : Query) : Bool :=
  if c ∈ done then false else runAt l m g K c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replayOne (l m g K : Nat) (done : List Query) (c : Query)
    (h : ∀ b ∈ done, runAt l m g K b = false)
    (checked : oneLevel (skipQueries l m g K done) l m g K c = false) :
    runAt l m g K c = false := by
  have ef : skipQueries l m g K done = runAt l m g K := by
    funext b
    by_cases hb : b ∈ done
    · simp [skipQueries,hb,h _ hb]
    · simp [skipQueries,hb]
  rwa [ef,oneLevel_eval] at checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def firstQuery (c : ℕ) : Query :=
  let w := firstState c
  ⟨true,14,w.k,w.t,w.lb,w.z,w.v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def derived (w : Query) (u : ℕ) : Query :=
  let i := u/128
  let j := u/8%16
  let d := u.testBit 2
  let ka := u.testBit 1
  let kb := u.testBit 0
  let a := w.v.getD i ⟨0,0,0,0,0⟩
  let b := w.v.getD j ⟨0,0,0,0,0⟩
  let o := opW d a b
  let z := (w.z + (a.c &&& b.c) - o.c) - (if ka then a.c else 0) - (if kb then b.c else 0)
  let v := (addS o w.v).filter fun x => (ka || !(x.s == a.s)) && (kb || !(x.s == b.s))
  let ord := w.ord && !(a.r == 0 || b.r == 0)
  ⟨ord,if w.ord && !ord then 14 else w.fuel-1,w.k-1,w.t,if ord then gkey a.r b.r d + 1 else 0,z,v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pathQuery (c : ℕ) (p : List ℕ) : Query := p.foldl derived (firstQuery c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l0 := lz 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m0 := mz 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g0 := (pL (fastQ.map fun _ => 16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pathTest (c : ℕ) (p : List ℕ) : Bool := runAt l0 m0 g0 14 (pathQuery c p)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pathRoot (c : ℕ) : pathTest c [] = stateTest c := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma path_append (c : ℕ) (p : List ℕ) (i : ℕ) : pathQuery c (p++[i]) = derived (pathQuery c p) i := by simp [pathQuery]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def replayPath (c : ℕ) (p ids : List ℕ) : Bool :=
  let v := pathQuery c p
  oneLevel (skipQueries l0 m0 g0 14 (ids.map (derived v))) l0 m0 g0 14 v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_sound (c : ℕ) (p ids : List ℕ)
    (children : ∀ i∈ids, pathTest c (p++[i]) = false)
    (parent : replayPath c p ids = false) : pathTest c p = false := by
  unfold pathTest
  apply replayOne (done:=ids.map (derived (pathQuery c p))) (checked:=parent)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have eq := children i hi
  simpa only [pathTest,path_append] using eq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def forceWs : List W → (List W → Bool) → Bool
  | [],f => f []
  | w::ws,f =>
    st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r =>
      forceWs ws (fun rest => f (⟨s,a,b,c,r⟩::rest))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma forceWs_unfold (v : List W) (f : List W → Bool) : forceWs v f = f v := by
  induction v generalizing f with
  | nil => rfl
  | cons w ws ih => simp only [forceWs,st_eq,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def forceQ (q : Query) (f : Query → Bool) : Bool :=
  st q.fuel fun nf => st q.k fun k => st q.t fun t => st q.lb fun lb => st q.z fun z =>
    forceWs q.v (fun vs => f ⟨q.ord,nf,k,t,lb,z,vs⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma forceQ_unfold (q : Query) (f : Query → Bool) : forceQ q f = f q := by
  simp [forceQ,st_eq,forceWs_unfold]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def part (c : ℕ) (p ids : List ℕ) : Bool :=
  st l0 fun l => st m0 fun m => st g0 fun g =>
    forceQ (pathQuery c p) fun w =>
      ids.any (fun i => forceQ (derived w i) (runAt l m g 14))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_sound {c : ℕ} {p ids : List ℕ} (h : part c p ids = false) : ∀i∈ids, pathTest c (p++[i]) = false := by
  simp only [part,st_eq,forceQ_unfold,List.any_eq_false] at h
  intro i hi
  simp only [pathTest,path_append]
  exact Bool.eq_false_iff.mpr (h i hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem groups_sound (c : ℕ) (p : List ℕ) (groups : List (List ℕ))
    (hs : ∀is ∈ groups, part c p is = false)
    (hp : replayPath c p groups.flatten = false) : pathTest c p = false := by
  apply path_sound _ _ _ (parent:=hp)
  intro i hi
  obtain ⟨is,his,h⟩ := List.mem_flatten.mp hi
  exact part_sound (hs _ his) _ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_append (c : ℕ) (p a b : List ℕ) :
    part c p (a++b) = (part c p a || part c p b) := by
  simp [part,st_eq,forceQ_unfold,List.any_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joinFalseParts {c : ℕ} {p a b : List ℕ}
    (ha : part c p a = false) (hb : part c p b = false) : part c p (a++b) = false := by
  simp only [part_append,ha,hb,Bool.or_false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleton_complete {c i : ℕ} {p : List ℕ} (h : pathTest c (p++[i]) = false) :
    part c p [i] = false := by
  simpa only [part,st_eq,forceQ_unfold,List.any_cons,List.any_nil,Bool.or_false,pathTest,path_append] using h
end b69

section b70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootCodes : List Nat := [15, 21, 23, 31, 44, 45, 46, 47, 49, 51, 60, 62, 68, 70, 76, 78, 84, 86, 111, 117, 119, 126, 132, 133, 134, 140, 141, 142, 143, 172, 174, 207, 214, 223, 227, 231, 252, 254, 260, 262, 302, 316, 317, 318, 319, 396, 397, 404, 405, 420, 428, 436, 495, 526]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootCover : chkWith (outsideAll rootCodes) [] fastQ 0 14 0 FF 1=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reduce15 (costs : ∀ e∈fastQ, Imp [] e.1 e.2)
    (cases : ∀ i∈rootCodes, stateTest i=false) : Imp [] 0 15 :=
  fromCells costs rootCodes cases rootCover
end b70

section b71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def checkedRoot (c : Nat) : Bool :=
  st l0 fun l => st m0 fun m => st g0 fun g => forceQ (firstQuery c) (runAt l m g 14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedRoot_eq (c : Nat) : checkedRoot c = stateTest c := by
  simp only [checkedRoot, st_eq, forceQ_unfold]
  rfl
end b71

section b72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure CheckedSlice (code : Nat) (path : List Nat) where
  choices : List Nat
  verified : part code path choices = false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CheckedSlice.add {c p} (a b : CheckedSlice c p) : CheckedSlice c p :=
  ⟨a.choices++b.choices, joinFalseParts a.verified b.verified⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CheckedSlice.child {c p i} (checked : pathTest c (p++[i])=false) : CheckedSlice c p :=
  ⟨[i], singleton_complete checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem CheckedSlice.close {c p} (slices : List (CheckedSlice c p))
    (outside : replayPath c p (slices.map CheckedSlice.choices).flatten = false) :
    pathTest c p=false := by
  apply groups_sound (groups:=slices.map CheckedSlice.choices) (hp:=outside)
  intro ids hit
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hit
  exact s.verified
end b72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice0 : CheckedSlice 15 [] := ⟨[982,1374,716,36,37,709,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice1 : CheckedSlice 15 [] := ⟨[468,341,204,855,566,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice2 : CheckedSlice 15 [] := ⟨[340,974,316,20,565,708,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice3 : CheckedSlice 15 [] := ⟨[594,846,588,44,831,966,838], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice4 : CheckedSlice 15 [] := ⟨[724,469,213,12,53,196,967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice5 : CheckedSlice 15 [] := ⟨[1372,725,61,188,575,579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice6 : CheckedSlice 15 [] := ⟨[212,854,189,571,567,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice7 : CheckedSlice 15 [] := ⟨[76,590,317,983,578,197,582], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state15 : stateTest 15=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice0,cxSlice1,cxSlice2,cxSlice3,cxSlice4,cxSlice5,cxSlice6,cxSlice7] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice9 : CheckedSlice 21 [] := ⟨[590], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice10 : CheckedSlice 21 [] := ⟨[838,44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice11 : CheckedSlice 21 [] := ⟨[77], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice12 : CheckedSlice 21 [588] := ⟨[571,189,44,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice13 : CheckedSlice 21 [588] := ⟨[37,317,53,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice14 : CheckedSlice 21 [588] := ⟨[325,582,711,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice15 : CheckedSlice 21 [588] := ⟨[69,68,45,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice16 : CheckedSlice 21 [588] := ⟨[197,570,839,316], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice17 : CheckedSlice 21 [588] := ⟨[324,12,559,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice18 : CheckedSlice 21 [588] := ⟨[196,567,838,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone19 : pathTest 21 [588]=false := CheckedSlice.close [cxSlice12,cxSlice13,cxSlice14,cxSlice15,cxSlice16,cxSlice17,cxSlice18] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice20 : CheckedSlice 21 [] := ⟨[189,975], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice21 : CheckedSlice 21 [] := ⟨[847,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice22 : CheckedSlice 21 [] := ⟨[559,568], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice23 : CheckedSlice 21 [] := ⟨[591,569,45,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice24 : CheckedSlice 21 [] := ⟨[582,205], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice25 : CheckedSlice 21 [] := ⟨[570,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice26 : CheckedSlice 21 [] := ⟨[69,68], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice27 : CheckedSlice 21 [] := ⟨[566,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice28 : CheckedSlice 21 [] := ⟨[325], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice29 : CheckedSlice 21 [] := ⟨[204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice30 : CheckedSlice 21 [] := ⟨[567,188], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice31 : CheckedSlice 21 [846] := ⟨[332,76,204,972,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice32 : CheckedSlice 21 [846] := ⟨[572,324,973,12,565,77,60,574,333,846,579,591,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice33 : CheckedSlice 21 [846] := ⟨[325,53,197,965,205,20,576,590,577,37,44,36,567,196,566,578,28,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone34 : pathTest 21 [846]=false := CheckedSlice.close [cxSlice31,cxSlice32,cxSlice33] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice35 : CheckedSlice 21 [] := ⟨[571], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice36 : CheckedSlice 21 [] := ⟨[839,316], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice37 : CheckedSlice 21 [] := ⟨[1101], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice38 : CheckedSlice 21 [716] := ⟨[324], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice39 : CheckedSlice 21 [716] := ⟨[568,325,12,839,69,567,571,583,703,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice40 : CheckedSlice 21 [716] := ⟨[838,68,173,196,45,582,570,197,565,37,53,36,711,695,569,188,559,189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone41 : pathTest 21 [716]=false := CheckedSlice.close [cxSlice38,cxSlice39,cxSlice40] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice42 : CheckedSlice 21 [] := ⟨[53,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice43 : CheckedSlice 21 [] := ⟨[1103,37,718,702], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice44 : CheckedSlice 21 [] := ⟨[197], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice45 : CheckedSlice 21 [] := ⟨[589], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice46 : CheckedSlice 21 [] := ⟨[565,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice47 : CheckedSlice 21 [324] := ⟨[564,568,149,702,567,571,703,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice48 : CheckedSlice 21 [324] := ⟨[12,565,21,569,44,566,188,20,570,28,303,291,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice49 : CheckedSlice 21 [324] := ⟨[36,53,318,311,45,189,327,37,173,295,319,315,967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone50 : pathTest 21 [324]=false := CheckedSlice.close [cxSlice47,cxSlice48,cxSlice49] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice51 : CheckedSlice 21 [] := ⟨[583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice52 : CheckedSlice 21 [] := ⟨[12,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice53 : CheckedSlice 21 [] := ⟨[196], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice54 : CheckedSlice 21 [] := ⟨[717], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice55 : CheckedSlice 21 [] := ⟨[20,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state21 : stateTest 21=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice9,cxSlice10,cxSlice11,CheckedSlice.child (i:=588) cxDone19,cxSlice20,cxSlice21,cxSlice22,cxSlice23,cxSlice24,cxSlice25,cxSlice26,cxSlice27,cxSlice28,cxSlice29,cxSlice30,CheckedSlice.child (i:=846) cxDone34,cxSlice35,cxSlice36,cxSlice37,CheckedSlice.child (i:=716) cxDone41,cxSlice42,cxSlice43,cxSlice44,cxSlice45,cxSlice46,CheckedSlice.child (i:=324) cxDone50,cxSlice51,cxSlice52,cxSlice53,cxSlice54,cxSlice55] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice57 : CheckedSlice 23 [] := ⟨[212,718,568], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice58 : CheckedSlice 23 [] := ⟨[468,838,45,702], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice59 : CheckedSlice 23 [] := ⟨[340,20,28,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice60 : CheckedSlice 23 [] := ⟨[594,205,1103], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice61 : CheckedSlice 23 [] := ⟨[1372,12,591,975], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice62 : CheckedSlice 23 [] := ⟨[724,197,566,973], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice63 : CheckedSlice 23 [] := ⟨[854,69,569,189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice64 : CheckedSlice 23 [] := ⟨[469,582,855,316,830], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice65 : CheckedSlice 23 [] := ⟨[726,589,36,571], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice66 : CheckedSlice 23 [] := ⟨[725,325,847,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice67 : CheckedSlice 23 [] := ⟨[213,588,53,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice68 : CheckedSlice 23 [] := ⟨[324,716,564,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice69 : CheckedSlice 23 [] := ⟨[341,1101,565,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice70 : CheckedSlice 23 [] := ⟨[1374,717,44,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice71 : CheckedSlice 23 [] := ⟨[196,204,570,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice72 : CheckedSlice 23 [] := ⟨[590,846,37,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice73 : CheckedSlice 23 [] := ⟨[77,68,727,188,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state23 : stateTest 23=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice57,cxSlice58,cxSlice59,cxSlice60,cxSlice61,cxSlice62,cxSlice63,cxSlice64,cxSlice65,cxSlice66,cxSlice67,cxSlice68,cxSlice69,cxSlice70,cxSlice71,cxSlice72,cxSlice73] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice75 : CheckedSlice 31 [] := ⟨[468,716,324,589,562,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice76 : CheckedSlice 31 [] := ⟨[724,973,965,44,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice77 : CheckedSlice 31 [] := ⟨[212,590,1103,588,36,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice78 : CheckedSlice 31 [] := ⟨[340,972,69,574,37,845], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice79 : CheckedSlice 31 [] := ⟨[594,77,717,60,12,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice80 : CheckedSlice 31 [] := ⟨[1372,1374,204,579,583,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice81 : CheckedSlice 31 [] := ⟨[725,341,325,205,591,563], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice82 : CheckedSlice 31 [] := ⟨[469,213,197,196,572,837,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state31 : stateTest 31=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice75,cxSlice76,cxSlice77,cxSlice78,cxSlice79,cxSlice80,cxSlice81,cxSlice82] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice84 : CheckedSlice 44 [] := ⟨[967,197,699], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice85 : CheckedSlice 44 [] := ⟨[583,711,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice86 : CheckedSlice 44 [] := ⟨[831,838], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice87 : CheckedSlice 44 [] := ⟨[37,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice88 : CheckedSlice 44 [] := ⟨[575,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice89 : CheckedSlice 44 [] := ⟨[559,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice90 : CheckedSlice 44 [] := ⟨[839,189,695,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice91 : CheckedSlice 44 [] := ⟨[555,69], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice92 : CheckedSlice 44 [] := ⟨[196,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice93 : CheckedSlice 44 [] := ⟨[582,571,703,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice94 : CheckedSlice 44 [] := ⟨[61,567,173,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state44 : stateTest 44=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice84,cxSlice85,cxSlice86,cxSlice87,cxSlice88,cxSlice89,cxSlice90,cxSlice91,cxSlice92,cxSlice93,cxSlice94] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice96 : CheckedSlice 45 [] := ⟨[590,52,28,180], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice97 : CheckedSlice 45 [] := ⟨[583,20,196], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice98 : CheckedSlice 45 [] := ⟨[325,566,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice99 : CheckedSlice 45 [] := ⟨[837,554,572], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice100 : CheckedSlice 45 [] := ⟨[69,37,707,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice101 : CheckedSlice 45 [] := ⟨[579,324,204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice102 : CheckedSlice 45 [] := ⟨[197,574,711,709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice103 : CheckedSlice 45 [] := ⟨[555,844,12,172], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state45 : stateTest 45=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice96,cxSlice97,cxSlice98,cxSlice99,cxSlice100,cxSlice101,cxSlice102,cxSlice103] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice105 : CheckedSlice 46 [] := ⟨[586,189,197,196,699], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice106 : CheckedSlice 46 [] := ⟨[461,61,838,580,703,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice107 : CheckedSlice 46 [] := ⟨[1238,831,571,565,559,695], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice108 : CheckedSlice 46 [] := ⟨[460,582,575,567,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice109 : CheckedSlice 46 [] := ⟨[1236,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice110 : CheckedSlice 46 [] := ⟨[839,173,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice111 : CheckedSlice 46 [] := ⟨[332,967,581,37,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice112 : CheckedSlice 46 [] := ⟨[333,69,583,566,564,709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice113 : CheckedSlice 46 [] := ⟨[204,205,555,53,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state46 : stateTest 46=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice105,cxSlice106,cxSlice107,cxSlice108,cxSlice109,cxSlice110,cxSlice111,cxSlice112,cxSlice113] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice115 : CheckedSlice 47 [] := ⟨[594,324,37,583,558,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice116 : CheckedSlice 47 [] := ⟨[468,844,196,204,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice117 : CheckedSlice 47 [] := ⟨[212,213,554,36,707], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice118 : CheckedSlice 47 [] := ⟨[340,69,52,566,172], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice119 : CheckedSlice 47 [] := ⟨[1372,1374,20,28,555], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice120 : CheckedSlice 47 [] := ⟨[590,341,579,180,705], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice121 : CheckedSlice 47 [] := ⟨[325,469,574,12,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice122 : CheckedSlice 47 [] := ⟨[837,197,588,572,709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state47 : stateTest 47=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice115,cxSlice116,cxSlice117,cxSlice118,cxSlice119,cxSlice120,cxSlice121,cxSlice122] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice124 : CheckedSlice 49 [] := ⟨[582,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice125 : CheckedSlice 49 [] := ⟨[725,982], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice126 : CheckedSlice 49 [] := ⟨[61,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice127 : CheckedSlice 49 [] := ⟨[983,212], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice128 : CheckedSlice 49 [] := ⟨[967,20,1237,340], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice129 : CheckedSlice 49 [] := ⟨[317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice130 : CheckedSlice 49 [] := ⟨[566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice131 : CheckedSlice 49 [] := ⟨[28,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice132 : CheckedSlice 49 [] := ⟨[69], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice133 : CheckedSlice 49 [] := ⟨[565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice134 : CheckedSlice 49 [] := ⟨[557,468], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice135 : CheckedSlice 49 [] := ⟨[189,85], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice136 : CheckedSlice 49 [] := ⟨[341,727], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice137 : CheckedSlice 49 [] := ⟨[571,569,559,853], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice138 : CheckedSlice 49 [] := ⟨[839,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice139 : CheckedSlice 49 [] := ⟨[564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice140 : CheckedSlice 49 [] := ⟨[980], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice141 : CheckedSlice 49 [] := ⟨[703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice142 : CheckedSlice 49 [580] := ⟨[317,53,332], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice143 : CheckedSlice 49 [580] := ⟨[61,975,845], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice144 : CheckedSlice 49 [580] := ⟨[189,44,719,972], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice145 : CheckedSlice 49 [580] := ⟨[831,205,567,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice146 : CheckedSlice 49 [580] := ⟨[37,1101,575,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice147 : CheckedSlice 49 [580] := ⟨[316,45,717,974], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice148 : CheckedSlice 49 [580] := ⟨[703,571,973,1100], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice149 : CheckedSlice 49 [580] := ⟨[12,333,173,460], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice150 : CheckedSlice 49 [580] := ⟨[77,461,559,557], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone151 : pathTest 49 [580]=false := CheckedSlice.close [cxSlice142,cxSlice143,cxSlice144,cxSlice145,cxSlice146,cxSlice147,cxSlice148,cxSlice149,cxSlice150] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice152 : CheckedSlice 49 [] := ⟨[44,1236], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice153 : CheckedSlice 49 [838] := ⟨[965,565,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice154 : CheckedSlice 49 [838] := ⟨[325,36,1236], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice155 : CheckedSlice 49 [838] := ⟨[69,469,583,853], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice156 : CheckedSlice 49 [838] := ⟨[197,341,340,212], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice157 : CheckedSlice 49 [838] := ⟨[324,213,725,855], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice158 : CheckedSlice 49 [838] := ⟨[60,37,1109,1108], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice159 : CheckedSlice 49 [838] := ⟨[196,577,468,1110], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice160 : CheckedSlice 49 [838] := ⟨[572,579,564,1111], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice161 : CheckedSlice 49 [838] := ⟨[574,53,1237,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice162 : CheckedSlice 49 [838] := ⟨[44,20,981,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice163 : CheckedSlice 49 [838] := ⟨[85,12,28,724], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone164 : pathTest 49 [838]=false := CheckedSlice.close [cxSlice153,cxSlice154,cxSlice155,cxSlice156,cxSlice157,cxSlice158,cxSlice159,cxSlice160,cxSlice161,cxSlice162,cxSlice163] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice165 : CheckedSlice 49 [] := ⟨[581], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice166 : CheckedSlice 49 [] := ⟨[213,726], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice167 : CheckedSlice 49 [] := ⟨[831,197,53,724], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice168 : CheckedSlice 49 [] := ⟨[196], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice169 : CheckedSlice 49 [708] := ⟨[317,569,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice170 : CheckedSlice 49 [708] := ⟨[831,695,845], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice171 : CheckedSlice 49 [708] := ⟨[61,567,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice172 : CheckedSlice 49 [708] := ⟨[189,557,973,204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice173 : CheckedSlice 49 [708] := ⟨[45,333,975,1100], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice174 : CheckedSlice 49 [708] := ⟨[571,461,205,717], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice175 : CheckedSlice 49 [708] := ⟨[316,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice176 : CheckedSlice 49 [708] := ⟨[36,974], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice177 : CheckedSlice 49 [708] := ⟨[53,565,559,332], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice178 : CheckedSlice 49 [708] := ⟨[575,77,1101,972], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice179 : CheckedSlice 49 [708] := ⟨[37,703,719,460], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone180 : pathTest 49 [708]=false := CheckedSlice.close [cxSlice169,cxSlice170,cxSlice171,cxSlice172,cxSlice173,cxSlice174,cxSlice175,cxSlice176,cxSlice177,cxSlice178,cxSlice179] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice181 : CheckedSlice 49 [] := ⟨[1109,855], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice182 : CheckedSlice 49 [] := ⟨[575,709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice183 : CheckedSlice 49 [] := ⟨[36,981], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice184 : CheckedSlice 49 [] := ⟨[583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice185 : CheckedSlice 49 [] := ⟨[188,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice186 : CheckedSlice 49 [316] := ⟨[21,1101,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice187 : CheckedSlice 49 [316] := ⟨[149,205,719], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice188 : CheckedSlice 49 [316] := ⟨[290,567,334,204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice189 : CheckedSlice 49 [316] := ⟨[291,565,557,716], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice190 : CheckedSlice 49 [316] := ⟨[37,461,295,718], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice191 : CheckedSlice 49 [316] := ⟨[566,564,975,332], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice192 : CheckedSlice 49 [316] := ⟨[12,319,559,1100], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice193 : CheckedSlice 49 [316] := ⟨[53,335,845,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice194 : CheckedSlice 49 [316] := ⟨[973,45,311,333], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice195 : CheckedSlice 49 [316] := ⟨[77,303,717,460], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone196 : pathTest 49 [316]=false := CheckedSlice.close [cxSlice186,cxSlice187,cxSlice188,cxSlice189,cxSlice190,cxSlice191,cxSlice192,cxSlice193,cxSlice194,cxSlice195] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice197 : CheckedSlice 49 [] := ⟨[710], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice198 : CheckedSlice 49 [] := ⟨[469,1111], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state49 : stateTest 49=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice124,cxSlice125,cxSlice126,cxSlice127,cxSlice128,cxSlice129,cxSlice130,cxSlice131,cxSlice132,cxSlice133,cxSlice134,cxSlice135,cxSlice136,cxSlice137,cxSlice138,cxSlice139,cxSlice140,cxSlice141,CheckedSlice.child (i:=580) cxDone151,cxSlice152,CheckedSlice.child (i:=838) cxDone164,cxSlice165,cxSlice166,cxSlice167,cxSlice168,CheckedSlice.child (i:=708) cxDone180,cxSlice181,cxSlice182,cxSlice183,cxSlice184,cxSlice185,CheckedSlice.child (i:=316) cxDone196,cxSlice197,cxSlice198] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice200 : CheckedSlice 51 [] := ⟨[204,188,1118], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice201 : CheckedSlice 51 [] := ⟨[332,196,44,1372,559,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice202 : CheckedSlice 51 [] := ⟨[460,708,860,571,575,583,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice203 : CheckedSlice 51 [] := ⟨[1236,316,317,569,189,990,831,839,967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice204 : CheckedSlice 51 [] := ⟨[580,564,20,12,709,36,92,173,581,710,565,197,557,582,1116,838,28,220,988,566,69,476,45,732,348,61,53,37,734,862], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state51 : stateTest 51=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice200,cxSlice201,cxSlice202,cxSlice203,cxSlice204] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice206 : CheckedSlice 60 [564,453] := ⟨[285,430,567,575,419,435,447,579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice207 : CheckedSlice 60 [564,453] := ⟨[574,37,196,324,711,835,967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice208 : CheckedSlice 60 [564,453] := ⟨[838,708,439,157,582,423,431,197,325,966], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice209 : CheckedSlice 60 [564,453] := ⟨[710,709,559,583,563,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone210 : pathTest 60 [564,453]=false := CheckedSlice.close [cxSlice206,cxSlice207,cxSlice208,cxSlice209] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice211 : CheckedSlice 60 [564] := ⟨[574], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice212 : CheckedSlice 60 [564] := ⟨[37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice213 : CheckedSlice 60 [564] := ⟨[197,579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice214 : CheckedSlice 60 [564] := ⟨[709,711,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice215 : CheckedSlice 60 [564] := ⟨[325,575,563], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice216 : CheckedSlice 60 [564] := ⟨[839,173,835], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice217 : CheckedSlice 60 [564] := ⟨[567,967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice218 : CheckedSlice 60 [564] := ⟨[583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone219 : pathTest 60 [564]=false := CheckedSlice.close [CheckedSlice.child (i:=453) cxDone210,cxSlice211,cxSlice212,cxSlice213,cxSlice214,cxSlice215,cxSlice216,cxSlice217,cxSlice218] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice220 : CheckedSlice 60 [580] := ⟨[453], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice221 : CheckedSlice 60 [580] := ⟨[317,575,963], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice222 : CheckedSlice 60 [580] := ⟨[831,567,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice223 : CheckedSlice 60 [580] := ⟨[61,583,571], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice224 : CheckedSlice 60 [580] := ⟨[53,709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice225 : CheckedSlice 60 [580] := ⟨[37,325], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice226 : CheckedSlice 60 [580] := ⟨[197,189,565,579,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice227 : CheckedSlice 60 [580] := ⟨[967,839,173,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone228 : pathTest 60 [580]=false := CheckedSlice.close [cxSlice220,cxSlice221,cxSlice222,cxSlice223,cxSlice224,cxSlice225,cxSlice226,cxSlice227] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice229 : CheckedSlice 60 [36] := ⟨[453], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice230 : CheckedSlice 60 [36] := ⟨[67,581], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice231 : CheckedSlice 60 [36] := ⟨[325,197,711], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice232 : CheckedSlice 60 [36] := ⟨[839,61,967,583,39], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice233 : CheckedSlice 60 [36] := ⟨[45,51,165,835,63,47,71,55], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone234 : pathTest 60 [36]=false := CheckedSlice.close [cxSlice229,cxSlice230,cxSlice231,cxSlice232,cxSlice233] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice235 : CheckedSlice 60 [838] := ⟨[60,965,591], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice236 : CheckedSlice 60 [838] := ⟨[325,36,579,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice237 : CheckedSlice 60 [838] := ⟨[461,572,205,583,843], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice238 : CheckedSlice 60 [838] := ⟨[69,564,197,1103,566,847,567,587], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice239 : CheckedSlice 60 [838] := ⟨[717,333,574,53,37,973,565,1099], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone240 : pathTest 60 [838]=false := CheckedSlice.close [cxSlice235,cxSlice236,cxSlice237,cxSlice238,cxSlice239] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice241 : CheckedSlice 60 [69] := ⟨[564,461,566,575,79,55], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice242 : CheckedSlice 60 [69] := ⟨[580,317,73,582,971,39], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice243 : CheckedSlice 60 [69] := ⟨[1101,189,196,708], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice244 : CheckedSlice 60 [69] := ⟨[717,36,831,333,565,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice245 : CheckedSlice 60 [69] := ⟨[205,975,37,61,847,38,571,46,14,567,591,587,63], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone246 : pathTest 60 [69]=false := CheckedSlice.close [cxSlice241,cxSlice242,cxSlice243,cxSlice244,cxSlice245] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice247 : CheckedSlice 60 [61] := ⟨[73,564,69,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice248 : CheckedSlice 60 [61] := ⟨[316,461,973,14,55], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice249 : CheckedSlice 60 [61] := ⟨[188,333,565,317,189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice250 : CheckedSlice 60 [61] := ⟨[717,205,566,75,847,37,1103,53,173,591,22,975,719,567,35,587,703,575,39,71,79,47], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone251 : pathTest 60 [61]=false := CheckedSlice.close [cxSlice247,cxSlice248,cxSlice249,cxSlice250] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice252 : CheckedSlice 60 [317] := ⟨[564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice253 : CheckedSlice 60 [317] := ⟨[565,36,53,188,566,461,847,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice254 : CheckedSlice 60 [317] := ⟨[189,37,969,205,717,567,333,149,173,1103,587,335,291,975,719,591,331,311,559,295,327], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone255 : pathTest 60 [317]=false := CheckedSlice.close [cxSlice252,cxSlice253,cxSlice254] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice256 : CheckedSlice 60 [53] := ⟨[461,564,591,39], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice257 : CheckedSlice 60 [53] := ⟨[73,36,205,845,717,566,63,71], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice258 : CheckedSlice 60 [53] := ⟨[333,975,37,1103,61,69,971,38,587,79,75], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone259 : pathTest 60 [53]=false := CheckedSlice.close [cxSlice256,cxSlice257,cxSlice258] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice260 : CheckedSlice 60 [582] := ⟨[44,700,325,69,333,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice261 : CheckedSlice 60 [582] := ⟨[701,61,197,705,709,461,967,717,845,37,702], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice262 : CheckedSlice 60 [582] := ⟨[205,713,45,693,573,181,975,707,1103,839,847,1099,587,711,579,715,575,703,591,719,583,695], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone263 : pathTest 60 [582]=false := CheckedSlice.close [cxSlice260,cxSlice261,cxSlice262] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice264 : CheckedSlice 60 [189] := ⟨[564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice265 : CheckedSlice 60 [189] := ⟨[36,565,53,566,461,37,567,969,333,717,205,847,1103,587,173,719,163,975,197,591,207,203,559,167,175,183,199], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone266 : pathTest 60 [189]=false := CheckedSlice.close [cxSlice264,cxSlice265] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice267 : CheckedSlice 60 [565] := ⟨[461,580,582,581,591], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice268 : CheckedSlice 60 [565] := ⟨[205,36,717,333,975,37,971], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice269 : CheckedSlice 60 [565] := ⟨[845,571,1103,583,575,587], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone270 : pathTest 60 [565]=false := CheckedSlice.close [cxSlice267,cxSlice268,cxSlice269] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice271 : CheckedSlice 60 [581] := ⟨[196,461,36,189,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice272 : CheckedSlice 60 [581] := ⟨[1101,717,333,205,831,61,317,975,571,587,591], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice273 : CheckedSlice 60 [581] := ⟨[53,37,565,847,971,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone274 : pathTest 60 [581]=false := CheckedSlice.close [cxSlice271,cxSlice272,cxSlice273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice275 : CheckedSlice 60 [] := ⟨[831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice276 : CheckedSlice 60 [] := ⟨[37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice277 : CheckedSlice 60 [] := ⟨[839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice278 : CheckedSlice 60 [] := ⟨[709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice279 : CheckedSlice 60 [] := ⟨[967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice280 : CheckedSlice 60 [] := ⟨[461], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice281 : CheckedSlice 60 [] := ⟨[566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice282 : CheckedSlice 60 [] := ⟨[197,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice283 : CheckedSlice 60 [] := ⟨[571,975], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice284 : CheckedSlice 60 [] := ⟨[583,567,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice285 : CheckedSlice 60 [] := ⟨[333,717], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice286 : CheckedSlice 60 [] := ⟨[205,575,1103], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice287 : CheckedSlice 60 [] := ⟨[587,703,971,847,719,591], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state60 : stateTest 60=false := by rw [←pathRoot]; exact CheckedSlice.close [CheckedSlice.child (i:=564) cxDone219,CheckedSlice.child (i:=580) cxDone228,CheckedSlice.child (i:=36) cxDone234,CheckedSlice.child (i:=838) cxDone240,CheckedSlice.child (i:=69) cxDone246,CheckedSlice.child (i:=61) cxDone251,CheckedSlice.child (i:=317) cxDone255,CheckedSlice.child (i:=53) cxDone259,CheckedSlice.child (i:=582) cxDone263,CheckedSlice.child (i:=189) cxDone266,CheckedSlice.child (i:=565) cxDone270,CheckedSlice.child (i:=581) cxDone274,cxSlice275,cxSlice276,cxSlice277,cxSlice278,cxSlice279,cxSlice280,cxSlice281,cxSlice282,cxSlice283,cxSlice284,cxSlice285,cxSlice286,cxSlice287] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice289 : CheckedSlice 62 [] := ⟨[469,461,566,717,1103], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice290 : CheckedSlice 62 [468] := ⟨[582,839,831,587,847,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice291 : CheckedSlice 62 [468] := ⟨[61,717,709,564,1103,719], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice292 : CheckedSlice 62 [468] := ⟨[69,463,581,419,703,439], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice293 : CheckedSlice 62 [468] := ⟨[37,157,430,571,443,423], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice294 : CheckedSlice 62 [468] := ⟨[317,838,575,36,591,455], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice295 : CheckedSlice 62 [468] := ⟨[967,285,580,197,447,971], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice296 : CheckedSlice 62 [468] := ⟨[189,333,53,461,567,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice297 : CheckedSlice 62 [468] := ⟨[205,566,583,565,975,431], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone298 : pathTest 62 [468]=false := CheckedSlice.close [cxSlice290,cxSlice291,cxSlice292,cxSlice293,cxSlice294,cxSlice295,cxSlice296,cxSlice297] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice299 : CheckedSlice 62 [] := ⟨[37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice300 : CheckedSlice 62 [] := ⟨[583,197,975], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice301 : CheckedSlice 62 [] := ⟨[341,838,831,36,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice302 : CheckedSlice 62 [] := ⟨[340,839,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice303 : CheckedSlice 62 [] := ⟨[709,847,719], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice304 : CheckedSlice 62 [] := ⟨[212], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice305 : CheckedSlice 62 [] := ⟨[317,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice306 : CheckedSlice 62 [] := ⟨[580,591,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice307 : CheckedSlice 62 [] := ⟨[213,189,205,587,971,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice308 : CheckedSlice 62 [] := ⟨[582,967,333,581,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice309 : CheckedSlice 62 [] := ⟨[61,69,571,703,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state62 : stateTest 62=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice289,CheckedSlice.child (i:=468) cxDone298,cxSlice299,cxSlice300,cxSlice301,cxSlice302,cxSlice303,cxSlice304,cxSlice305,cxSlice306,cxSlice307,cxSlice308,cxSlice309] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice311 : CheckedSlice 68 [580] := ⟨[317,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice312 : CheckedSlice 68 [580] := ⟨[831,285,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice313 : CheckedSlice 68 [580] := ⟨[44,189,439], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice314 : CheckedSlice 68 [580] := ⟨[12,430,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice315 : CheckedSlice 68 [580] := ⟨[61,53,45,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice316 : CheckedSlice 68 [580] := ⟨[419,157,443,571,703,565,447,567,431,423], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone317 : pathTest 68 [580]=false := CheckedSlice.close [cxSlice311,cxSlice312,cxSlice313,cxSlice314,cxSlice315,cxSlice316] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice318 : CheckedSlice 68 [564] := ⟨[574,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice319 : CheckedSlice 68 [564] := ⟨[285,430,447], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice320 : CheckedSlice 68 [564] := ⟨[157,567,173,439], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice321 : CheckedSlice 68 [564] := ⟨[45,423,563,435,575,431,419,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone322 : pathTest 68 [564]=false := CheckedSlice.close [cxSlice318,cxSlice319,cxSlice320,cxSlice321] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice323 : CheckedSlice 68 [838] := ⟨[325,965,430,455,839,435], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice324 : CheckedSlice 68 [838] := ⟨[12,197,69,572,285,419], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice325 : CheckedSlice 68 [838] := ⟨[44,60,564,574,20,446,53,583,157,37,565,579,566,567,439], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice326 : CheckedSlice 68 [838] := ⟨[451,423], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone327 : pathTest 68 [838]=false := CheckedSlice.close [cxSlice323,cxSlice324,cxSlice325,cxSlice326] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice328 : CheckedSlice 68 [582] := ⟨[700,44,325,705,52,430,181,431,423], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice329 : CheckedSlice 68 [582] := ⟨[709,197,12,701,967,69,61,426,53,693,438,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice330 : CheckedSlice 68 [582] := ⟨[285,157,702,37,839,451,419,707,573,447,455,711,439,703,427,579,575,695,567,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone331 : pathTest 68 [582]=false := CheckedSlice.close [cxSlice328,cxSlice329,cxSlice330] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice332 : CheckedSlice 68 [317] := ⟨[564,188,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice333 : CheckedSlice 68 [317] := ⟨[565,12,442,53,566,189,44,430,45,149,21,567,157,419,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice334 : CheckedSlice 68 [317] := ⟨[37,20,287,285,291,283,439,447,455,327,303,559,423,431,295], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone335 : pathTest 68 [317]=false := CheckedSlice.close [cxSlice332,cxSlice333,cxSlice334] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice336 : CheckedSlice 68 [189] := ⟨[564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice337 : CheckedSlice 68 [189] := ⟨[565,442,20,566,285,53,44,430,567,37,13,45,12,439,157,155,419,173,163,197,447,431,159,455,559,423,175,199,183,167], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone338 : pathTest 68 [189]=false := CheckedSlice.close [cxSlice336,cxSlice337] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice339 : CheckedSlice 68 [] := ⟨[69], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice340 : CheckedSlice 68 [] := ⟨[581], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice341 : CheckedSlice 68 [] := ⟨[565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice342 : CheckedSlice 68 [] := ⟨[61], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice343 : CheckedSlice 68 [] := ⟨[967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice344 : CheckedSlice 68 [] := ⟨[831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice345 : CheckedSlice 68 [] := ⟨[839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice346 : CheckedSlice 68 [] := ⟨[709], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice347 : CheckedSlice 68 [] := ⟨[44,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice348 : CheckedSlice 68 [] := ⟨[566,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice349 : CheckedSlice 68 [] := ⟨[571,430], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice350 : CheckedSlice 68 [] := ⟨[20,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice351 : CheckedSlice 68 [] := ⟨[12,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice352 : CheckedSlice 68 [] := ⟨[197,285], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice353 : CheckedSlice 68 [] := ⟨[583,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice354 : CheckedSlice 68 [] := ⟨[443,567,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice355 : CheckedSlice 68 [] := ⟨[419,157,447,455,423,439,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice356 : CheckedSlice 68 [] := ⟨[431], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state68 : stateTest 68=false := by rw [←pathRoot]; exact CheckedSlice.close [CheckedSlice.child (i:=580) cxDone317,CheckedSlice.child (i:=564) cxDone322,CheckedSlice.child (i:=838) cxDone327,CheckedSlice.child (i:=582) cxDone331,CheckedSlice.child (i:=317) cxDone335,CheckedSlice.child (i:=189) cxDone338,cxSlice339,cxSlice340,cxSlice341,cxSlice342,cxSlice343,cxSlice344,cxSlice345,cxSlice346,cxSlice347,cxSlice348,cxSlice349,cxSlice350,cxSlice351,cxSlice352,cxSlice353,cxSlice354,cxSlice355,cxSlice356] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice358 : CheckedSlice 70 [] := ⟨[332,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice359 : CheckedSlice 70 [] := ⟨[581,430,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice360 : CheckedSlice 70 [] := ⟨[333,831,157,12,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice361 : CheckedSlice 70 [] := ⟨[204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice362 : CheckedSlice 70 [] := ⟨[575,580], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice363 : CheckedSlice 70 [] := ⟨[565,455,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice364 : CheckedSlice 70 [] := ⟨[205,571,285,20,44,431], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice365 : CheckedSlice 70 [] := ⟨[582,838,703,53,45,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice366 : CheckedSlice 70 [] := ⟨[967,839,37,197,443], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice367 : CheckedSlice 70 [] := ⟨[61,69,709,567,447], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice368 : CheckedSlice 70 [] := ⟨[317,189,566,419,423,439], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state70 : stateTest 70=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice358,cxSlice359,cxSlice360,cxSlice361,cxSlice362,cxSlice363,cxSlice364,cxSlice365,cxSlice366,cxSlice367,cxSlice368] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice370 : CheckedSlice 76 [] := ⟨[967,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice371 : CheckedSlice 76 [] := ⟨[197,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice372 : CheckedSlice 76 [] := ⟨[583,319], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice373 : CheckedSlice 76 [] := ⟨[188,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice374 : CheckedSlice 76 [] := ⟨[582], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice375 : CheckedSlice 76 [] := ⟨[703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice376 : CheckedSlice 76 [] := ⟨[581,53,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice377 : CheckedSlice 76 [] := ⟨[575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice378 : CheckedSlice 76 [838] := ⟨[965,196,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice379 : CheckedSlice 76 [838] := ⟨[574,60,325,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice380 : CheckedSlice 76 [838] := ⟨[69,44,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice381 : CheckedSlice 76 [838] := ⟨[197,53,295,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice382 : CheckedSlice 76 [838] := ⟨[307,327,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice383 : CheckedSlice 76 [838] := ⟨[291,37,12,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice384 : CheckedSlice 76 [838] := ⟨[579,149,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice385 : CheckedSlice 76 [838] := ⟨[583,318,572], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone386 : pathTest 76 [838]=false := CheckedSlice.close [cxSlice378,cxSlice379,cxSlice380,cxSlice381,cxSlice382,cxSlice383,cxSlice384,cxSlice385] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice387 : CheckedSlice 76 [] := ⟨[149,12,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice388 : CheckedSlice 76 [] := ⟨[839,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice389 : CheckedSlice 76 [] := ⟨[295,303,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice390 : CheckedSlice 76 [] := ⟨[571,69], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice391 : CheckedSlice 76 [] := ⟨[566,44,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice392 : CheckedSlice 76 [] := ⟨[831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice393 : CheckedSlice 76 [] := ⟨[189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice394 : CheckedSlice 76 [580] := ⟨[291,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice395 : CheckedSlice 76 [580] := ⟨[831,12,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice396 : CheckedSlice 76 [580] := ⟨[61,571,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice397 : CheckedSlice 76 [580] := ⟨[189,303,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice398 : CheckedSlice 76 [580] := ⟨[319,295,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice399 : CheckedSlice 76 [580] := ⟨[575,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice400 : CheckedSlice 76 [580] := ⟨[37,567,44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice401 : CheckedSlice 76 [580] := ⟨[149,559,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone402 : pathTest 76 [580]=false := CheckedSlice.close [cxSlice394,cxSlice395,cxSlice396,cxSlice397,cxSlice398,cxSlice399,cxSlice400,cxSlice401] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice403 : CheckedSlice 76 [] := ⟨[311,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice404 : CheckedSlice 76 [] := ⟨[61,291], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice405 : CheckedSlice 76 [] := ⟨[709,327], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state76 : stateTest 76=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice370,cxSlice371,cxSlice372,cxSlice373,cxSlice374,cxSlice375,cxSlice376,cxSlice377,CheckedSlice.child (i:=838) cxDone386,cxSlice387,cxSlice388,cxSlice389,cxSlice390,cxSlice391,cxSlice392,cxSlice393,CheckedSlice.child (i:=580) cxDone402,cxSlice403,cxSlice404,cxSlice405] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice407 : CheckedSlice 78 [] := ⟨[204,709,53,564,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice408 : CheckedSlice 78 [] := ⟨[205,566,567,319,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice409 : CheckedSlice 78 [] := ⟨[582,37,581,45,295], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice410 : CheckedSlice 78 [] := ⟨[967,831,703,149,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice411 : CheckedSlice 78 [] := ⟨[61,583,188,565,317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice412 : CheckedSlice 78 [] := ⟨[189,575,580,12,327], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice413 : CheckedSlice 78 [] := ⟨[69,838,197,36,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice414 : CheckedSlice 78 [] := ⟨[839,571,291,44,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state78 : stateTest 78=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice407,cxSlice408,cxSlice409,cxSlice410,cxSlice411,cxSlice412,cxSlice413,cxSlice414] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice416 : CheckedSlice 84 [] := ⟨[967], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice417 : CheckedSlice 84 [316] := ⟨[163,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice418 : CheckedSlice 84 [316] := ⟨[291,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice419 : CheckedSlice 84 [316] := ⟨[151,319,149], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice420 : CheckedSlice 84 [316] := ⟨[567,183,175], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice421 : CheckedSlice 84 [316] := ⟨[295,191,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice422 : CheckedSlice 84 [316] := ⟨[21,559,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice423 : CheckedSlice 84 [316] := ⟨[566,167,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice424 : CheckedSlice 84 [316] := ⟨[37,311,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone425 : pathTest 84 [316]=false := CheckedSlice.close [cxSlice417,cxSlice418,cxSlice419,cxSlice420,cxSlice421,cxSlice422,cxSlice423,cxSlice424] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice426 : CheckedSlice 84 [] := ⟨[559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice427 : CheckedSlice 84 [] := ⟨[564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice428 : CheckedSlice 84 [] := ⟨[575,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice429 : CheckedSlice 84 [] := ⟨[708], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice430 : CheckedSlice 84 [] := ⟨[565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice431 : CheckedSlice 84 [] := ⟨[582,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice432 : CheckedSlice 84 [] := ⟨[710,44,189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice433 : CheckedSlice 84 [] := ⟨[583,838], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice434 : CheckedSlice 84 [] := ⟨[709,45,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice435 : CheckedSlice 84 [] := ⟨[163], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice436 : CheckedSlice 84 [] := ⟨[317], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice437 : CheckedSlice 84 [] := ⟨[167,199], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice438 : CheckedSlice 84 [] := ⟨[571,69], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice439 : CheckedSlice 84 [] := ⟨[566,175,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice440 : CheckedSlice 84 [] := ⟨[831,567,191,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice441 : CheckedSlice 84 [] := ⟨[61,839,20,183], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state84 : stateTest 84=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice416,CheckedSlice.child (i:=316) cxDone425,cxSlice426,cxSlice427,cxSlice428,cxSlice429,cxSlice430,cxSlice431,cxSlice432,cxSlice433,cxSlice434,cxSlice435,cxSlice436,cxSlice437,cxSlice438,cxSlice439,cxSlice440,cxSlice441] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice443 : CheckedSlice 86 [] := ⟨[582,163,565,191,199], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice444 : CheckedSlice 86 [] := ⟨[61,316,567,28,167], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice445 : CheckedSlice 86 [] := ⟨[317,709,20,710], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice446 : CheckedSlice 86 [] := ⟨[967,708,53,36,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice447 : CheckedSlice 86 [] := ⟨[69,37,580,44,197], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice448 : CheckedSlice 86 [] := ⟨[839,575,566,45,189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice449 : CheckedSlice 86 [] := ⟨[571,583,581,564,183], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice450 : CheckedSlice 86 [] := ⟨[831,838,703,559,175], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state86 : stateTest 86=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice443,cxSlice444,cxSlice445,cxSlice446,cxSlice447,cxSlice448,cxSlice449,cxSlice450] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice452 : CheckedSlice 111 [] := ⟨[590,20,839,60,574], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice453 : CheckedSlice 111 [] := ⟨[324,838,583,28,983], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice454 : CheckedSlice 111 [] := ⟨[846,69,567,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice455 : CheckedSlice 111 [] := ⟨[76,12,37,188,981], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice456 : CheckedSlice 111 [] := ⟨[196,44,565,571,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice457 : CheckedSlice 111 [] := ⟨[588,197,36,61,831], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice458 : CheckedSlice 111 [] := ⟨[716,68,566,570], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice459 : CheckedSlice 111 [] := ⟨[325,204,53,189,830], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state111 : stateTest 111=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice452,cxSlice453,cxSlice454,cxSlice455,cxSlice456,cxSlice457,cxSlice458,cxSlice459] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice461 : CheckedSlice 117 [] := ⟨[325,565,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice462 : CheckedSlice 117 [] := ⟨[965,12,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice463 : CheckedSlice 117 [] := ⟨[579,44,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice464 : CheckedSlice 117 [] := ⟨[197,60,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice465 : CheckedSlice 117 [] := ⟨[69,53,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice466 : CheckedSlice 117 [] := ⟨[583,37,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice467 : CheckedSlice 117 [] := ⟨[574,572,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice468 : CheckedSlice 117 [] := ⟨[324,196,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state117 : stateTest 117=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice461,cxSlice462,cxSlice463,cxSlice464,cxSlice465,cxSlice466,cxSlice467,cxSlice468] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice470 : CheckedSlice 119 [] := ⟨[590,60,52,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice471 : CheckedSlice 119 [] := ⟨[325,44,583,855], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice472 : CheckedSlice 119 [] := ⟨[76,572,28,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice473 : CheckedSlice 119 [] := ⟨[197,196,12,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice474 : CheckedSlice 119 [] := ⟨[965,579,36,839], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice475 : CheckedSlice 119 [] := ⟨[588,574,20,853], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice476 : CheckedSlice 119 [] := ⟨[69,324,37,837], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice477 : CheckedSlice 119 [] := ⟨[204,716,53,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state119 : stateTest 119=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice470,cxSlice471,cxSlice472,cxSlice473,cxSlice474,cxSlice475,cxSlice476,cxSlice477] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice479 : CheckedSlice 126 [] := ⟨[582,46,37,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice480 : CheckedSlice 126 [] := ⟨[317,566,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice481 : CheckedSlice 126 [] := ⟨[189,79,38], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice482 : CheckedSlice 126 [] := ⟨[571,565,61,44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice483 : CheckedSlice 126 [] := ⟨[831,188,39], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice484 : CheckedSlice 126 [] := ⟨[575,316,55], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice485 : CheckedSlice 126 [] := ⟨[580,708,63,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice486 : CheckedSlice 126 [] := ⟨[196,567,14,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state126 : stateTest 126=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice479,cxSlice480,cxSlice481,cxSlice482,cxSlice483,cxSlice484,cxSlice485,cxSlice486] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice488 : CheckedSlice 132 [] := ⟨[831,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice489 : CheckedSlice 132 [] := ⟨[575,695], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice490 : CheckedSlice 132 [] := ⟨[317,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice491 : CheckedSlice 132 [] := ⟨[571,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice492 : CheckedSlice 132 [] := ⟨[61,37,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice493 : CheckedSlice 132 [] := ⟨[189,559,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice494 : CheckedSlice 132 [] := ⟨[567,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice495 : CheckedSlice 132 [316] := ⟨[291,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice496 : CheckedSlice 132 [316] := ⟨[567,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice497 : CheckedSlice 132 [316] := ⟨[149,695], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice498 : CheckedSlice 132 [316] := ⟨[311,45,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice499 : CheckedSlice 132 [316] := ⟨[295,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice500 : CheckedSlice 132 [316] := ⟨[319,318], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice501 : CheckedSlice 132 [316] := ⟨[21,37,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice502 : CheckedSlice 132 [316] := ⟨[559,703], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone503 : pathTest 132 [316]=false := CheckedSlice.close [cxSlice495,cxSlice496,cxSlice497,cxSlice498,cxSlice499,cxSlice500,cxSlice501,cxSlice502] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice504 : CheckedSlice 132 [] := ⟨[711,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state132 : stateTest 132=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice488,cxSlice489,cxSlice490,cxSlice491,cxSlice492,cxSlice493,cxSlice494,CheckedSlice.child (i:=316) cxDone503,cxSlice504] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice506 : CheckedSlice 133 [] := ⟨[579,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice507 : CheckedSlice 133 [] := ⟨[837,180], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice508 : CheckedSlice 133 [] := ⟨[583,572], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice509 : CheckedSlice 133 [] := ⟨[69,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice510 : CheckedSlice 133 [] := ⟨[325,52], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice511 : CheckedSlice 133 [] := ⟨[197,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice512 : CheckedSlice 133 [] := ⟨[324,196,172], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice513 : CheckedSlice 133 [] := ⟨[37,574,558], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state133 : stateTest 133=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice506,cxSlice507,cxSlice508,cxSlice509,cxSlice510,cxSlice511,cxSlice512,cxSlice513] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice515 : CheckedSlice 134 [] := ⟨[582,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice516 : CheckedSlice 134 [] := ⟨[831,36,44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice517 : CheckedSlice 134 [] := ⟨[317,37,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice518 : CheckedSlice 134 [] := ⟨[571,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice519 : CheckedSlice 134 [] := ⟨[575,53,717], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice520 : CheckedSlice 134 [] := ⟨[61,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice521 : CheckedSlice 134 [] := ⟨[189,316,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice522 : CheckedSlice 134 [] := ⟨[580,196], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state134 : stateTest 134=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice515,cxSlice516,cxSlice517,cxSlice518,cxSlice519,cxSlice520,cxSlice521,cxSlice522] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice524 : CheckedSlice 140 [317] := ⟨[37,570,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice525 : CheckedSlice 140 [317] := ⟨[291,44,579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice526 : CheckedSlice 140 [317] := ⟨[574,53,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice527 : CheckedSlice 140 [317] := ⟨[567,45,327], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice528 : CheckedSlice 140 [317] := ⟨[578,326,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice529 : CheckedSlice 140 [317] := ⟨[21,559,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice530 : CheckedSlice 140 [317] := ⟨[149,12,295,325], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice531 : CheckedSlice 140 [317] := ⟨[188,189,565,324], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone532 : pathTest 140 [317]=false := CheckedSlice.close [cxSlice524,cxSlice525,cxSlice526,cxSlice527,cxSlice528,cxSlice529,cxSlice530,cxSlice531] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice533 : CheckedSlice 140 [] := ⟨[44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice534 : CheckedSlice 140 [] := ⟨[831,45,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice535 : CheckedSlice 140 [] := ⟨[578,12,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice536 : CheckedSlice 140 [] := ⟨[61,571], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice537 : CheckedSlice 140 [] := ⟨[703,579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice538 : CheckedSlice 140 [] := ⟨[189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice539 : CheckedSlice 140 [] := ⟨[316], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice540 : CheckedSlice 140 [] := ⟨[567,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice541 : CheckedSlice 140 [] := ⟨[559,37,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state140 : stateTest 140=false := by rw [←pathRoot]; exact CheckedSlice.close [CheckedSlice.child (i:=317) cxDone532,cxSlice533,cxSlice534,cxSlice535,cxSlice536,cxSlice537,cxSlice538,cxSlice539,cxSlice540,cxSlice541] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice543 : CheckedSlice 141 [] := ⟨[325,702,579,52], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice544 : CheckedSlice 141 [] := ⟨[69,44,12,181], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice545 : CheckedSlice 141 [] := ⟨[197,45,37,587], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice546 : CheckedSlice 141 [] := ⟨[839,701,693,565,573], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice547 : CheckedSlice 141 [] := ⟨[709,586,703,695], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice548 : CheckedSlice 141 [] := ⟨[967,705,53,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice549 : CheckedSlice 141 [] := ⟨[324,196,61,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice550 : CheckedSlice 141 [] := ⟨[707,711,700,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state141 : stateTest 141=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice543,cxSlice544,cxSlice545,cxSlice546,cxSlice547,cxSlice548,cxSlice549,cxSlice550] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice552 : CheckedSlice 142 [] := ⟨[317,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice553 : CheckedSlice 142 [] := ⟨[831,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice554 : CheckedSlice 142 [] := ⟨[586,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice555 : CheckedSlice 142 [] := ⟨[61,44], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice556 : CheckedSlice 142 [] := ⟨[189,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice557 : CheckedSlice 142 [] := ⟨[196,587,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice558 : CheckedSlice 142 [] := ⟨[37,53,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice559 : CheckedSlice 142 [] := ⟨[571,316,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state142 : stateTest 142=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice552,cxSlice553,cxSlice554,cxSlice555,cxSlice556,cxSlice557,cxSlice558,cxSlice559] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice561 : CheckedSlice 143 [] := ⟨[325,20,577,579,575], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice562 : CheckedSlice 143 [] := ⟨[197,12,711,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice563 : CheckedSlice 143 [] := ⟨[204,707,45,595], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice564 : CheckedSlice 143 [] := ⟨[324,967,702,28,583], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice565 : CheckedSlice 143 [] := ⟨[69,52,61,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice566 : CheckedSlice 143 [] := ⟨[196,594,592,573], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice567 : CheckedSlice 143 [] := ⟨[709,705,703,593], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice568 : CheckedSlice 143 [] := ⟨[44,701,700,581], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state143 : stateTest 143=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice561,cxSlice562,cxSlice563,cxSlice564,cxSlice565,cxSlice566,cxSlice567,cxSlice568] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice570 : CheckedSlice 207 [] := ⟨[196,36,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice571 : CheckedSlice 207 [] := ⟨[324,583,845], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice572 : CheckedSlice 207 [] := ⟨[574,69,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice573 : CheckedSlice 207 [] := ⟨[572,60,563,855], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice574 : CheckedSlice 207 [] := ⟨[197,12,562], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice575 : CheckedSlice 207 [] := ⟨[325,20,52,853], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice576 : CheckedSlice 207 [] := ⟨[578,37,53,847], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice577 : CheckedSlice 207 [] := ⟨[44,68,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state207 : stateTest 207=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice570,cxSlice571,cxSlice572,cxSlice573,cxSlice574,cxSlice575,cxSlice576,cxSlice577] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice579 : CheckedSlice 227 [] := ⟨[316,1244,476], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice580 : CheckedSlice 227 [] := ⟨[188,572,348,862], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice581 : CheckedSlice 227 [] := ⟨[565,567,173,860], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice582 : CheckedSlice 227 [] := ⟨[574,53,1246,1118], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice583 : CheckedSlice 227 [] := ⟨[12,37,220,734], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice584 : CheckedSlice 227 [] := ⟨[20,44,45,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice585 : CheckedSlice 227 [] := ⟨[36,564,1116,1372], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice586 : CheckedSlice 227 [] := ⟨[92,566,28,732], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state227 : stateTest 227=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice579,cxSlice580,cxSlice581,cxSlice582,cxSlice583,cxSlice584,cxSlice585,cxSlice586] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice588 : CheckedSlice 252 [] := ⟨[291], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice589 : CheckedSlice 252 [564] := ⟨[291,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice590 : CheckedSlice 252 [564] := ⟨[295,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice591 : CheckedSlice 252 [564] := ⟨[149,566], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice592 : CheckedSlice 252 [564] := ⟨[570,571], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice593 : CheckedSlice 252 [564] := ⟨[303,567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice594 : CheckedSlice 252 [564] := ⟨[319,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice595 : CheckedSlice 252 [564] := ⟨[21,37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice596 : CheckedSlice 252 [564] := ⟨[559,318], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone597 : pathTest 252 [564]=false := CheckedSlice.close [cxSlice589,cxSlice590,cxSlice591,cxSlice592,cxSlice593,cxSlice594,cxSlice595,cxSlice596] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice598 : CheckedSlice 252 [] := ⟨[149,12,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice599 : CheckedSlice 252 [] := ⟨[567,53,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice600 : CheckedSlice 252 [] := ⟨[21,303,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice601 : CheckedSlice 252 [] := ⟨[295,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice602 : CheckedSlice 252 [] := ⟨[327,326], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice603 : CheckedSlice 252 [] := ⟨[566,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice604 : CheckedSlice 252 [] := ⟨[37,319], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state252 : stateTest 252=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice588,CheckedSlice.child (i:=564) cxDone597,cxSlice598,cxSlice599,cxSlice600,cxSlice601,cxSlice602,cxSlice603,cxSlice604] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice606 : CheckedSlice 254 [188] := ⟨[21,327,147,189,325], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice607 : CheckedSlice 254 [188] := ⟨[37,45,28,175], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice608 : CheckedSlice 254 [188] := ⟨[566,44,303,183,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice609 : CheckedSlice 254 [188] := ⟨[13,564,311,191], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice610 : CheckedSlice 254 [188] := ⟨[326,151,36,199,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice611 : CheckedSlice 254 [188] := ⟨[567,291,559,319,196], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice612 : CheckedSlice 254 [188] := ⟨[565,163,149,167,324], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice613 : CheckedSlice 254 [188] := ⟨[53,198,295,12,197], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cxDone614 : pathTest 254 [188]=false := CheckedSlice.close [cxSlice606,cxSlice607,cxSlice608,cxSlice609,cxSlice610,cxSlice611,cxSlice612,cxSlice613] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice615 : CheckedSlice 254 [] := ⟨[44,311], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice616 : CheckedSlice 254 [] := ⟨[189], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice617 : CheckedSlice 254 [] := ⟨[564,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice618 : CheckedSlice 254 [] := ⟨[37,45,335], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice619 : CheckedSlice 254 [] := ⟨[566,12,295,333], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice620 : CheckedSlice 254 [] := ⟨[567,559,327,332], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice621 : CheckedSlice 254 [] := ⟨[21,334,173,20], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice622 : CheckedSlice 254 [] := ⟨[149,53,36], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice623 : CheckedSlice 254 [] := ⟨[291,565,303], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state254 : stateTest 254=false := by rw [←pathRoot]; exact CheckedSlice.close [CheckedSlice.child (i:=188) cxDone614,cxSlice615,cxSlice616,cxSlice617,cxSlice618,cxSlice619,cxSlice620,cxSlice621,cxSlice622,cxSlice623] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice625 : CheckedSlice 260 [] := ⟨[163,565], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice626 : CheckedSlice 260 [] := ⟨[567,564], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice627 : CheckedSlice 260 [] := ⟨[167,53], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice628 : CheckedSlice 260 [] := ⟨[566,20,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice629 : CheckedSlice 260 [] := ⟨[13,198], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice630 : CheckedSlice 260 [] := ⟨[37,175], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice631 : CheckedSlice 260 [] := ⟨[183,199], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice632 : CheckedSlice 260 [] := ⟨[191,559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state260 : stateTest 260=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice625,cxSlice626,cxSlice627,cxSlice628,cxSlice629,cxSlice630,cxSlice631,cxSlice632] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice634 : CheckedSlice 262 [] := ⟨[37,167,12], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice635 : CheckedSlice 262 [] := ⟨[567,175,199], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice636 : CheckedSlice 262 [] := ⟨[566,36,205], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice637 : CheckedSlice 262 [] := ⟨[163,44,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice638 : CheckedSlice 262 [] := ⟨[565,206,197,204], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice639 : CheckedSlice 262 [] := ⟨[53,45,207], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice640 : CheckedSlice 262 [] := ⟨[13,564,28], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice641 : CheckedSlice 262 [] := ⟨[20,559,183], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state262 : stateTest 262=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice634,cxSlice635,cxSlice636,cxSlice637,cxSlice638,cxSlice639,cxSlice640,cxSlice641] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice643 : CheckedSlice 316 [] := ⟨[578], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice644 : CheckedSlice 316 [] := ⟨[567], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice645 : CheckedSlice 316 [] := ⟨[37], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice646 : CheckedSlice 316 [] := ⟨[559], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice647 : CheckedSlice 316 [] := ⟨[563], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice648 : CheckedSlice 316 [] := ⟨[575,173], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice649 : CheckedSlice 316 [] := ⟨[579], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cxSlice650 : CheckedSlice 316 [] := ⟨[574,45], by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state316 : stateTest 316=false := by rw [←pathRoot]; exact CheckedSlice.close [cxSlice643,cxSlice644,cxSlice645,cxSlice646,cxSlice647,cxSlice648,cxSlice649,cxSlice650] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick172 : checkedRoot 172=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state172 : stateTest 172=false := (checkedRoot_eq 172).symm.trans quick172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick174 : checkedRoot 174=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state174 : stateTest 174=false := (checkedRoot_eq 174).symm.trans quick174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick214 : checkedRoot 214=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state214 : stateTest 214=false := (checkedRoot_eq 214).symm.trans quick214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick223 : checkedRoot 223=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state223 : stateTest 223=false := (checkedRoot_eq 223).symm.trans quick223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick231 : checkedRoot 231=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state231 : stateTest 231=false := (checkedRoot_eq 231).symm.trans quick231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick302 : checkedRoot 302=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state302 : stateTest 302=false := (checkedRoot_eq 302).symm.trans quick302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick317 : checkedRoot 317=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state317 : stateTest 317=false := (checkedRoot_eq 317).symm.trans quick317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick318 : checkedRoot 318=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state318 : stateTest 318=false := (checkedRoot_eq 318).symm.trans quick318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick319 : checkedRoot 319=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state319 : stateTest 319=false := (checkedRoot_eq 319).symm.trans quick319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick396 : checkedRoot 396=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state396 : stateTest 396=false := (checkedRoot_eq 396).symm.trans quick396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick397 : checkedRoot 397=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state397 : stateTest 397=false := (checkedRoot_eq 397).symm.trans quick397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick404 : checkedRoot 404=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state404 : stateTest 404=false := (checkedRoot_eq 404).symm.trans quick404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick405 : checkedRoot 405=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state405 : stateTest 405=false := (checkedRoot_eq 405).symm.trans quick405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick420 : checkedRoot 420=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state420 : stateTest 420=false := (checkedRoot_eq 420).symm.trans quick420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick428 : checkedRoot 428=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state428 : stateTest 428=false := (checkedRoot_eq 428).symm.trans quick428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick436 : checkedRoot 436=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state436 : stateTest 436=false := (checkedRoot_eq 436).symm.trans quick436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick495 : checkedRoot 495=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state495 : stateTest 495=false := (checkedRoot_eq 495).symm.trans quick495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def quick526 : checkedRoot 526=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem state526 : stateTest 526=false := (checkedRoot_eq 526).symm.trans quick526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full15 : Imp [] 0 15 := by
  apply reduce15 checkedPrices
  intro c hc
  simp only [rootCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact state15
  · exact state21
  · exact state23
  · exact state31
  · exact state44
  · exact state45
  · exact state46
  · exact state47
  · exact state49
  · exact state51
  · exact state60
  · exact state62
  · exact state68
  · exact state70
  · exact state76
  · exact state78
  · exact state84
  · exact state86
  · exact state111
  · exact state117
  · exact state119
  · exact state126
  · exact state132
  · exact state133
  · exact state134
  · exact state140
  · exact state141
  · exact state142
  · exact state143
  · exact state172
  · exact state174
  · exact state207
  · exact state214
  · exact state223
  · exact state227
  · exact state231
  · exact state252
  · exact state254
  · exact state260
  · exact state262
  · exact state302
  · exact state316
  · exact state317
  · exact state318
  · exact state319
  · exact state396
  · exact state397
  · exact state404
  · exact state405
  · exact state420
  · exact state428
  · exact state436
  · exact state495
  · exact state526
end PEqualNP.Outside.V_meta_124212__k16.Table124212Packed

namespace PEqualNP.Outside.V_meta_124212__k16.Table124212Packed
open PEqualNP.Outside.V_meta_124212__k16.V_meta_124290__k13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scatter : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, w => Nat.bit (w.testBit i) (scatter is w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_zero (is : List Nat) : scatter is 0 = 0 := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.bit]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_meet (is : List Nat) (a b : Nat) : scatter is (a &&& b) = scatter is a &&& scatter is b := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.testBit_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scatter_join (is : List Nat) (a b : Nat) : scatter is (a ||| b) = scatter is a ||| scatter is b := by
  induction is with
  | nil => simp [scatter]
  | cons i is ih => simp [scatter,ih,Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapped_run {m M g : Nat} (f : Nat → Nat) (F0 : f 0=0) (Fm : f m=M)
    (hm : ∀ a b, f (a &&& b) = f a &&& f b) (hj : ∀ a b, f (a ||| b) = f a ||| f b)
    {xs : List Nat} : ∀ {src : List Nat} {S : Set Nat}, WordBuilds m src xs →
      AvailableWord m (xs++src) g → (∀ w∈src, f w∈S) → 0∈S → M∈S → Sol Z0 M (f g) xs.length S := by
  have read {roots : List Nat} {S : Set Nat} {w : Nat} (h : AvailableWord m roots w)
      (s : ∀ w∈roots, f w∈S) (z : 0∈S) (o : M∈S) : f w∈S := by
    rcases h with rfl | rfl | mem
    · simpa only [F0] using z
    · simpa only [Fm] using o
    · exact s _ mem
  induction xs with
  | nil => intro src S _ avail supply z o; exact .done (read avail supply z o)
  | cons v xs ih =>
    intro src S built avail supply z o
    have next : AvailableWord m (xs++v::src) g := by
      rcases avail with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using h))
    have h := ih (S:=insert (f v) S) built.2 next (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr (supply _ hw)) (Or.inr z) (Or.inr o)
    obtain ⟨a,b,ha,hb,eq|eq⟩ := built.1
    · subst v
      exact .bi (d:=false) (read ha supply z o) (read hb supply z o) (al0 ..) (by simpa only [hm,op,Bool.cond_false] using h)
    · subst v
      exact .bi (d:=true) (read ha supply z o) (read hb supply z o) (al0 ..) (by simpa only [hj,op,Bool.cond_true] using h)

end PEqualNP.Outside.V_meta_124212__k16.Table124212Packed

namespace PEqualNP.Outside.V_meta_124212__k16.Table124212Packed
variable {R : ℕ → ℕ}
open PEqualNP.Outside.V_meta_124212__k16.V_meta_124290__k13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scatterIndices : List Nat := [30, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 30, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 30, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 30, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 30, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 30, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 30, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 30, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 30, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 30, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 30, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 30, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 30, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 1, 8, 9, 10, 12, 13, 14, 15, 18, 20, 21, 22, 23, 26, 30, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 2, 3, 4, 5, 6, 7, 11, 16, 17, 19, 24, 25, 27, 28, 29, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 30, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 30, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 30, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 30, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 30, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 30, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 30, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 30, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 30, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 30, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fpack (Z w : Nat) := scatter scatterIndices w &&& mz Z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_meet (Z a b : Nat) : fpack Z (a &&& b) = fpack Z a &&& fpack Z b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [fpack,scatter_meet,Nat.testBit_and]
  cases (mz Z).testBit i <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pack_join (Z a b : Nat) : fpack Z (a ||| b) = fpack Z a ||| fpack Z b := by
  simp only [fpack,scatter_join,Nat.and_or_distrib_right]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem from_packed_word {Z cut t bound : Nat} {roots : List Nat}
    (prior : Imp [] Z bound) (top : fpack Z cut = mz Z) (target : fpack Z t = tz Z)
    (supply : ∀ w∈roots, ∃ v∈rawP, fpack Z w = v &&& mz Z) : Lower cut roots t bound := by
  intro vs built hit
  by_contra! small
  apply prior vs.length small
  rw [← target]
  apply mapped_run (fpack Z) (by simp [fpack,scatter_zero]) top (pack_meet Z) (pack_join Z) built hit
  · intro w hw
    obtain ⟨v,hv,eq⟩ := supply _ hw
    exact Or.inl ⟨v,by simpa [rawL] using hv,eq⟩
  · exact Or.inr (Set.mem_insert _ _)
  · exact Or.inr (Set.mem_insert_of_mem _ rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def stock : List Nat := [63, 4032, 258048, 16515072, 17043521, 34087042, 68174084, 136348168, 272696336, 545392672, 1056964608]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish_word (h : Imp [] 0 15) : Lower 1073741823 stock 83162882 15 := by
  apply from_packed_word h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_124212__k16.Table124212Packed

namespace PEqualNP.Outside.V_meta_124212__k16.Table124212.Via83162882
open PEqualNP.Outside.V_meta_124212__k16.V_meta_124290__k13
open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def minorBase : List Word := [63, 4032, 258048, 16515072, 17043521, 34087042, 68174084, 136348168, 272696336, 545392672, 1056964608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev minorLower := Lower 1073741823 minorBase 83162882 15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cells (i : Fin 36) : Fin 36 := (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 18, 18, 18, 18, 18, 18] : Fin 36 → Fin 36) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def board : Nat := 5321848578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def face : Nat := 0xfff03ffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def keep := sBase.map (· &&& face)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem subtable (prior : minorLower) : Lower face keep (board &&& face) 15 := by
  apply lowerRelabelMasked cells prior
  · decide +kernel
  · decide +kernel
  · unfold AvailableWord
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def forced : Finset Nat := {0xfc0000}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certificates : List (Nat × Nat × Nat) :=
  [(0xfc0000,18,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def certifies (d : Nat × Nat × Nat) : Bool :=
  board.testBit d.2.1 && !board.testBit d.2.2 &&
    sBase.all (fun a => decide (a.testBit d.2.1 = true → a.testBit d.2.2 = false → a = d.1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem forced_mem {k t S} (run : LiveWord (fullMask 36) board k t S)
    (sources : ∀ w ∈ S,w ∈ sBase) : forced ⊆ S := by
  have z := liveZero run
  subst t
  have yes : certificates.all certifies=true := by decide +kernel
  have coverage : forced = (certificates.map Prod.fst).toFinset := by decide +kernel
  intro w hw
  rw [coverage, List.mem_toFinset,List.mem_map] at hw
  obtain ⟨d,hd,rfl⟩ := hw
  have ok := List.all_eq_true.mp yes d hd
  simp only [certifies, Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨a,ha,ap,an⟩ := liveDirected run ok.1.1 ok.1.2
  have eq := (of_decide_eq_true (List.all_eq_true.mp ok.2 a (sources a ha))) ap an
  exact eq ▸ ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerWord (prior : minorLower) : Lower (fullMask 36) sBase board 16 := by
  intro vs made hit
  have proper : properWord (fullMask 36) board := by unfold properWord; decide +kernel
  obtain ⟨k,t,S,limit,run,sub⟩ := extractWordLive (stockMaskedOfCheck (by decide +kernel)) made hit proper
  have every := forced_mem run sub
  have allflat : forced ⊆ flatSet face S := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨every hx,?_⟩
    have flat : ∀ u ∈ forced, maskedFlat face u := by unfold maskedFlat; decide +kernel
    exact flat x hx
  have cards := Finset.card_le_card allflat
  have n3 : forced.card = 1 := by decide +kernel
  rw [n3] at cards
  have nonconstant : ¬maskedFlat face board := by unfold maskedFlat; decide +kernel
  obtain ⟨n, fuel, built⟩ := maskedBuild run face (by decide +kernel) nonconstant
  have available : ∀ v ∈ projectedStock face S, AvailableWord face keep v := by
    intro v hv
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨x,sub _ hx,rfl⟩))
  obtain ⟨ys,length,builds,out⟩ := buildableWords built available
  have hard := subtable prior ys builds out
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower16 (prior : minorLower) (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6*i.val+j.val)) C) : 16 ≤ C.size := by
  let base : List (BitVec 36) := [0x3f,0xfc0,0x3f000,0xfc0000,0x3f000000,0xfc0000000,
    0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
  have fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have spec := hm g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at spec ⊢
    exact ⟨by tauto,spec.2⟩
  exact promLower base (0x13d34f702 : BitVec 36) 16 _ (by decide +kernel) (by decide +kernel) (lowerWord prior) C fan hm hr

end PEqualNP.Outside.V_meta_124212__k16.Table124212.Via83162882

namespace PEqualNP.Outside.V_meta_124212__k16.Table124212Bound16
open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness : Circuit :=
  ⟨[⟨.or, [8, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [25, 26]⟩], 27⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · simp [witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PEqualNP.Outside.V_meta_124212__k16.Table124212Bound16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124212__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C →
  16 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124212__k16.Table124212Bound16.upper, ?_⟩
  intro C hm _ hr
  exact PEqualNP.Outside.V_meta_124212__k16.Table124212.Via83162882.lower16 (PEqualNP.Outside.V_meta_124212__k16.Table124212Packed.finish_word PEqualNP.Outside.V_meta_124212__k16.Table124212Packed.full15) C hm hr
