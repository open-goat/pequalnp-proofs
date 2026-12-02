import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124734__k13


namespace SharedSigned734

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists


class Geometry where
  width : ℕ
  goal : ℕ
  pivot : ℕ
  full : ℕ
  negative : ℕ
  goalLaw : goal = 2^width - 1
  pivotLaw : pivot = 2^width
  fullLaw : full = 2^(2*width) - 1
  negativeLaw : full ^^^ goal = negative
  proper : goal ≠ 0 ∧ goal ≠ full

variable [family : Geometry]
section FastP
def P : ℕ := family.width
def M60 : ℕ := family.goal
def P60 : ℕ := family.pivot
def M2 : ℕ := family.full
def NGOAL : ℕ := family.negative
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := family.goalLaw
lemma hP60_def : P60 = 2 ^ P := family.pivotLaw
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := family.fullLaw
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := family.negativeLaw
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := family.proper

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)


def oneRow {r c : Nat} (p : Fin r × Fin c) := PEqualNP.Represents.oneEach p.1 p.2
def okRoot (fuel : ℕ) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (fuel + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (fuel + 1)) l) M60 &&
    (if NT && Nat.beq l.length fuel then disjPair l else true)
theorem refuteSamples (fuel raw : ℕ) {r c : Nat} (tbl : Fin r → Fin c → Bool) (rows : List (Fin r × Fin c)) (pins : List ℕ)
    (hX2P_len : (rows.map oneRow).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map oneRow, w.length = raw)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range raw).all (fun i => let x := beh (rows.map oneRow) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => tbl p.1 p.2)) = M60)
    (roots_ok : (pins.sublists.filter (okRoot fuel)).all (fun l => !nopt fuel l) = true) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ fuel)
    (hrep : PEqualNP.Represents.Represents tbl C) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map oneRow) i) := by
    intro i; by_cases h : i < raw
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map oneRow)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF raw (rows.map oneRow) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 fuel l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ fuel + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot fuel l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (fuel + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter (okRoot fuel)) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have yes := nopt_complete fuel l hl_nd hlive'
  have no := List.all_eq_true.mp roots_ok l hl_root
  rw [yes] at no
  exact Bool.noConfusion no


end CircP
end SharedSigned734


namespace L_meta_60478_aux

open PEqualNP.Represents
namespace Transfer.Restriction

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, ite_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem getD_ofFn' {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

end Transfer.Restriction

namespace Transfer.WireEval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt2 (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt2 gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt2 gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt2 _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma mono_ops {C : Circuit} (hM : Monotone2 C) :
    ∀ k < C.gates.length, (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  intro k hk
  exact (hM _ (gateAt_mem hk)).1

end Transfer.WireEval

namespace Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval

def pull {n m : ℕ} (source : Fin n → Option (Fin m)) (y : Fin m → Bool) (i : Fin n) : Bool :=
  ((source i).map y).getD false

def code {n m : ℕ} (source : Fin n → Option (Fin m)) (i : Fin n) : Stat :=
  match source i with
  | none => Sum.inl false
  | some j => Sum.inr j.val

end Transfer.DeleteInput

namespace Transfer

def tableEntry {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
  t.testBit (m * u.val + v.val)

def cell {n m : ℕ} (u : Fin n) (v : Fin m) (w : Fin (n + m)) : Bool :=
  (oneEach u v).getD w.val false

theorem cell_toList {n m : ℕ} (u : Fin n) (v : Fin m) :
    List.ofFn (cell u v) = oneEach u v := by
  apply List.ext_getElem
  · simp [oneEach]
  · intro i hi hj
    simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

end Transfer

end L_meta_60478_aux

namespace SignedPinRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open L_meta_60478_aux.Transfer
open L_meta_60478_aux.Transfer.Restriction

deriving instance DecidableEq for GateOp

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def active {α : Type} (op : GateOp) (xs : List α) : List α :=
  if op = .not then xs.take 1 else xs

def charged (pins : Finset ℕ) (g : Gate) : Bool :=
  (active g.op g.inputs).any (fun i => decide (i ∈ pins))

private theorem active_map {α β : Type} (op : GateOp) (f : α → β) (xs : List α) :
    active op (xs.map f) = (active op xs).map f := by
  by_cases h : op = .not <;> cases xs <;> simp [active,h]

def foldNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none,Sum.inl true)
  | Sum.inl b :: _ => (none,Sum.inl (!b))
  | Sum.inr j :: _ => (some ⟨.not,[j]⟩,Sum.inr m)

def reduce (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  if op = .not then foldNot m ins else simplify op m ins

private theorem reduce_legal (op : GateOp) (m : ℕ) (ins : List Stat) (g : Gate)
    (hg : g ∈ (reduce op m ins).1) : legal g := by
  by_cases hn : op = .not
  · subst op
    cases ins with
    | nil => simp [reduce,foldNot] at hg
    | cons a xs =>
      cases a with
      | inl b => simp [reduce,foldNot] at hg
      | inr j =>
        simp [reduce,foldNot] at hg
        subst g
        simp [legal]
  · have h := simplify_ok op m ins g (by simpa [reduce,hn] using hg)
    exact ⟨h.1.elim Or.inl (fun a => Or.inr (Or.inl a)),h.2⟩

private theorem reduce_free (op : GateOp) (m : ℕ) (ins : List Stat)
    (ops : op = .and ∨ op = .or ∨ op = .not) (length : ins.length ≤ 2)
    (hasConst : ∃ b : Bool, Sum.inl b ∈ active op ins) : (reduce op m ins).1 = none := by
  rcases ops with rfl|rfl|rfl
  · simpa [reduce] using simplify_count .and m ins (Or.inl rfl) length (by simpa [active] using hasConst)
  · simpa [reduce] using simplify_count .or m ins (Or.inr rfl) length (by simpa [active] using hasConst)
  · cases ins with
    | nil => rfl
    | cons a xs =>
      cases a with
      | inl b => rfl
      | inr j => simp [active] at hasConst

private theorem reduce_sound (op : GateOp) (ops : op = .and ∨ op = .or ∨ op = .not)
    (w : List Bool) (ins : List Stat) (len : ins.length ≤ 2)
    (valid : ∀ s ∈ ins, s.Valid w.length) :
    ((reduce op w.length ins).2).Valid (w.length + (reduce op w.length ins).1.toList.length) ∧
    ((reduce op w.length ins).2).val (wiresFrom (reduce op w.length ins).1.toList w) =
      op.eval (ins.map (Stat.val w)) := by
  rcases ops with rfl|rfl|rfl
  · simpa [reduce] using simplify_sound .and (Or.inl rfl) w ins len valid
  · simpa [reduce] using simplify_sound .or (Or.inr rfl) w ins len valid
  · cases ins with
    | nil => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval]
    | cons a xs =>
      cases a with
      | inl b => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval]
      | inr j => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval,wiresFrom]

def step (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(reduce g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (reduce g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def run (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (step n) acc

theorem run_legal (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, legal g) → ∀ g ∈ (run n gs acc).2, legal g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (step n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact reduce_legal _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem run_correct (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, legal g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (run n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (step n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := reduce_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := reduce g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [step, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem run_count (n : ℕ) (pins : Finset ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate, (∀ g ∈ gs, legal g) →
    (∀ i ∈ pins, i < acc.1.length ∧ acc.1.getD i (Sum.inl false) = Sum.inl false) →
    (run n gs acc).2.length + gs.countP (charged pins) ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _; simp [run]
  | cons g t ih =>
    intro acc law known
    have nxt (i) (hi : i ∈ pins) :
        i < (step n acc g).1.length ∧ (step n acc g).1.getD i (Sum.inl false) = Sum.inl false := by
      obtain ⟨inside,off⟩ := known i hi
      constructor
      · simp [step]; omega
      · simp only [step]; rw [getD_snoc_ne _ _ _ _ (by omega)]; exact off
    have bound := ih (step n acc g) (fun h hh => law h (List.mem_cons_of_mem _ hh)) nxt
    change (run n t (step n acc g)).2.length + _ ≤ _
    rw [List.length_cons,List.countP_cons]
    by_cases add : charged pins g
    · obtain ⟨i, use, drop⟩ := List.any_eq_true.mp add
      have off := (known i (of_decide_eq_true drop)).2
      have impact : ∃ b : Bool, Sum.inl b ∈ active g.op
          (g.inputs.map fun k => acc.1.getD k (Sum.inl false)) := by
        rw [active_map]
        exact ⟨false,List.mem_map.mpr ⟨i,use,off⟩⟩
      have lawG := law g List.mem_cons_self
      have none := reduce_free g.op (n+acc.2.length) _ lawG.1 (by simpa using lawG.2) impact
      have exactSize : (step n acc g).2.length = acc.2.length := by
        simp only [step,none]; simp
      simp only [add,ite_true]; omega
    · have maxSize : (step n acc g).2.length ≤ acc.2.length+1 := by
        simp only [step,List.length_append]
        have := toList_length_le (reduce g.op (n+acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [add,Bool.false_eq_true,ite_false]; omega

theorem deleteSignedPins {n m : ℕ} (C : Circuit) (fan : FanInTwo C) (source : Fin n → Option (Fin m))
    (pins : Finset ℕ) (removed : ∀ i ∈ pins, ∃ j : Fin n, j.val=i ∧ source j=none)
    (rejects : ∃ y, circuitFun n C (DeleteInput.pull source y) = false) :
    ∃ D : Circuit, FanInTwo D ∧ circuitFun m D = (fun y => circuitFun n C (DeleteInput.pull source y)) ∧
      D.size + C.gates.countP (charged pins) ≤ C.size := by
  let start : List Stat × List Gate := (List.ofFn (DeleteInput.code source),[])
  let finish := run m C.gates start
  have seed (y : Fin m → Bool) : Inv m (List.ofFn y) (List.ofFn (DeleteInput.pull source y)) start := by
    refine ⟨by simp [start],?_⟩
    intro i
    by_cases inside : i < n
    · let t : Fin n := ⟨i,inside⟩
      change ((List.ofFn (DeleteInput.code source)).getD t.val _).Valid (m+0) ∧
        ((List.ofFn (DeleteInput.code source)).getD t.val _).val (List.ofFn y) = (List.ofFn (DeleteInput.pull source y)).getD t.val _
      rw [getD_ofFn',getD_ofFn']
      cases h : source t with
      | none => simp [DeleteInput.code,h,DeleteInput.pull,Stat.Valid,Stat.val]
      | some u => simp [DeleteInput.code,h,DeleteInput.pull,Stat.Valid,Stat.val,u.isLt]
    · have a : start.1.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [start]; omega)
      have b : (List.ofFn (DeleteInput.pull source y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [a,b]; exact ⟨trivial,rfl⟩
  have known (i) (hi : i ∈ pins) :
      i < start.1.length ∧ start.1.getD i (Sum.inl false) = Sum.inl false := by
    obtain ⟨j,rfl,dropped⟩ := removed i hi
    constructor
    · simp [start]
    · change (List.ofFn (DeleteInput.code source)).getD j.val _ = _
      rw [getD_ofFn']; simp [DeleteInput.code,dropped]
  have limit := run_count m pins C.gates start fan known
  have cost : finish.2.length + C.gates.countP (charged pins) ≤ C.size := by
    simpa [start,finish,Circuit.size] using limit
  let out := finish.1.getD C.output (Sum.inl false)
  have eval (y : Fin m → Bool) :
      out.val (wiresFrom finish.2 (List.ofFn y)) = circuitFun n C (DeleteInput.pull source y) :=
    ((run_correct m (List.ofFn y) (by simp) C.gates _ start fan (seed y)).2 C.output).2
  have legal : ∀ h ∈ finish.2, legal h := run_legal m C.gates start (by simp [start])
  cases result : out with
  | inr i =>
    refine ⟨⟨finish.2,i⟩,legal,?_,cost⟩
    funext y
    have h := eval y
    rw [result] at h
    exact h
  | inl b =>
    have const (y : Fin m → Bool) : b = circuitFun n C (DeleteInput.pull source y) := by
      have h := eval y
      rw [result] at h
      exact h
    obtain ⟨y,hy⟩ := rejects
    have off : b = false := (const y).trans hy
    refine ⟨⟨[],m⟩,by intro h mem; simp at mem,?_,by change 0 + _ ≤ _; omega⟩
    funext z
    change (List.ofFn z).getD m false = _
    rw [List.getD_eq_default _ _ (by simp)]
    exact off.symm.trans (const z)


end SignedPinRestriction


namespace Masked734

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction

def readPin (C : Circuit) (p : ℕ) : Prop := ∃ g ∈ C.gates, p ∈ active g.op g.inputs

theorem uniqueReader {L : List Gate} (f : Gate → Bool) (h : L.countP f ≤ 1)
    {x y : Gate} (hx : x ∈ L) (hy : y ∈ L) (fx : f x = true) (fy : f y = true) : x = y := by
  induction L with
  | nil => simp at hx
  | cons g gs ih =>
    by_cases hg : f g = true
    · have zero : gs.countP f = 0 := by simpa [List.countP_cons,hg] using h
      have ux : x = g := by
        rcases List.mem_cons.mp hx with a | a
        · exact a
        · exact False.elim (List.countP_eq_zero.mp zero x a fx)
      have uy : y = g := by
        rcases List.mem_cons.mp hy with a | a
        · exact a
        · exact False.elim (List.countP_eq_zero.mp zero y a fy)
      exact ux.trans uy.symm
    · have h' : gs.countP f ≤ 1 := by simpa [List.countP_cons,hg] using h
      apply ih h'
      · exact (List.mem_cons.mp hx).resolve_left (fun e => hg (e ▸ fx))
      · exact (List.mem_cons.mp hy).resolve_left (fun e => hg (e ▸ fy))

theorem noFork (C : Circuit) (fan : FanInTwo C) {a b c : ℕ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : C.gates.countP (charged {a,b}) ≤ 1)
    (hac : C.gates.countP (charged {a,c}) ≤ 1)
    (ra : readPin C a) (rb : readPin C b) (rc : readPin C c) : False := by
  obtain ⟨g,hg,ha⟩ := ra
  obtain ⟨v,hv,hb⟩ := rb
  obtain ⟨w,hw,hc⟩ := rc
  have eq1 : g = v := uniqueReader _ hab hg hv
    (List.any_eq_true.mpr ⟨a,ha,by simp⟩) (List.any_eq_true.mpr ⟨b,hb,by simp⟩)
  have eq2 : g = w := uniqueReader _ hac hg hw
    (List.any_eq_true.mpr ⟨a,ha,by simp⟩) (List.any_eq_true.mpr ⟨c,hc,by simp⟩)
  subst v
  subst w
  let pins := active g.op g.inputs
  have subset : ({a,b,c} : Finset ℕ) ⊆ pins.toFinset := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
  have three : ({a,b,c} : Finset ℕ).card = 3 := by simp [ab,ac,bc]
  have len : pins.length ≤ 2 := by
    have raw := (fan g hg).2
    by_cases h : g.op = .not
    · simp [pins,active,h]
    · simpa [pins,active,h] using raw
  have hi := Finset.card_le_card subset
  have hj := List.toFinset_card_le pins
  omega

private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


open L_meta_60478_aux.Transfer.WireEval
def maskT (i j : Fin 6) : Bool := (3759739297 : ℕ).testBit (6*i.val+j.val)

theorem mustRead (C : Circuit) (rep : Represents maskT C) (a b : ℕ) (la : a < 12) (lb : b < 12)
    (i j i' j' : Fin 6) (different : maskT i j ≠ maskT i' j')
    (outside : ∀ u : ℕ, u < 12 → u ≠ a → u ≠ b →
      (oneEach i j).getD u false = (oneEach i' j').getD u false) :
    readPin C a ∨ readPin C b := by
  classical
  by_contra! absent
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs :=
    fun h => absent.1 ⟨g,hg,h⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs :=
    fun h => absent.2 ⟨g,hg,h⟩
  let X := oneEach i j
  let Y := oneEach i' j'
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < 12+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have eq := wires C.output (by omega) (by omega)
  exact different ((rep i j).symm.trans (eq.trans (rep i' j')))


open L_meta_60478_aux.Transfer
def smallT {m n : ℕ} (mask : ℕ) (i : Fin m) (j : Fin n) : Bool :=
  mask.testBit (n*i.val+j.val)

def smallFloor (m n mask : ℕ) : Prop := ∀ D : Circuit,
  FanInTwo D → Represents (@smallT m n mask) D → 11 ≤ D.size

private theorem chargeFromFloor {m n : ℕ} (mask : ℕ) (a b : Fin 12)
    (src : Fin 12 → Option (Fin (m+n))) (fa : src a = none) (fb : src b = none)
    (rows cols : Fin m → Fin n → Fin 6)
    (inputs : ∀ (i : Fin m) (j : Fin n), List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i j) (cols i j))
    (eqtab : ∀ (i : Fin m) (j : Fin n), maskT (rows i j) (cols i j) = smallT mask i j)
    (zero : ∃ (i : Fin m) (j : Fin n), smallT mask i j = false)
    (floor : smallFloor m n mask) (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (sz : C.size ≤ 12) : C.gates.countP (charged {a.val,b.val}) ≤ 1 := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun 12 C (DeleteInput.pull src (cell i j)) = smallT mask i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : ℕ) (hp : p ∈ ({a.val,b.val} : Finset ℕ)) : ∃ z : Fin 12, z.val=p ∧ src z=none := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨a,rfl,fa⟩
    · exact ⟨b,rfl,fb⟩
  obtain ⟨i,j,z⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val,b.val} removed ⟨cell i j,(restrict i j).trans z⟩
  have repr : Represents (@smallT m n mask) D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  omega


private theorem charge8_9 (lo : smallFloor 6 4 3679529) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {8,9}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (6+4)) := ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,none,none,some 8,some 9]
  let rs : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
  let cs : Fin 4 → Fin 6 := ![0,1,4,5]
  apply chargeFromFloor (m:=6) (n:=4) 3679529 8 9 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge9_10 (lo : smallFloor 6 4 3694953) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {9,10}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (6+4)) := ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,none,none,some 9]
  let rs : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
  let cs : Fin 4 → Fin 6 := ![0,1,2,5]
  apply chargeFromFloor (m:=6) (n:=4) 3694953 9 10 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge1_4 (lo : smallFloor 4 6 812129) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {1,4}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (4+6)) := ![some 0,none,some 1,some 2,none,some 3,some 4,some 5,some 6,some 7,some 8,some 9]
  let rs : Fin 4 → Fin 6 := ![0,2,3,5]
  let cs : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
  apply chargeFromFloor (m:=4) (n:=6) 812129 1 4 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge3_4 (lo : smallFloor 4 6 812129) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {3,4}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (4+6)) := ![some 0,some 2,some 1,none,none,some 3,some 4,some 5,some 6,some 7,some 8,some 9]
  let rs : Fin 4 → Fin 6 := ![0,2,1,5]
  let cs : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
  apply chargeFromFloor (m:=4) (n:=6) 812129 3 4 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge1_8 (lo : smallFloor 5 5 3672369) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {1,8}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (5+5)) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8,some 9]
  let rs : Fin 5 → Fin 6 := ![0,2,3,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,3,4,5]
  apply chargeFromFloor (m:=5) (n:=5) 3672369 1 8 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge3_8 (lo : smallFloor 5 5 3672369) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 12) : C.gates.countP (charged {3,8}) ≤ 1 := by
  let src : Fin 12 → Option (Fin (5+5)) := ![some 0,some 2,some 1,none,some 3,some 4,some 5,some 6,none,some 7,some 8,some 9]
  let rs : Fin 5 → Fin 6 := ![0,2,1,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,3,4,5]
  apply chargeFromFloor (m:=5) (n:=5) 3672369 3 8 src (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem gate_swap8_9 (g : Gate) (law : legal g)
    (one : 8 ∈ active g.op g.inputs) (five : 9 ∈ active g.op g.inputs)
    (f h : ℕ → Bool) (f1 : f 8 = true) (f5 : f 9 = false)
    (h1 : h 8 = false) (h5 : h 9 = true) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,ins⟩
  change legal ⟨op,ins⟩ at law
  obtain ⟨hop,hlen⟩ := law
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  change 8 ∈ active op ins at one
  change 9 ∈ active op ins at five
  change op.eval (ins.map f) = op.eval (ins.map h)
  cases ins with
  | nil => simp [active] at one
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hop with rfl|rfl|rfl <;> simp [active] at one five <;> omega
    | cons b tl =>
      have empty : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tl
      rcases hop with rfl|rfl|rfl
      all_goals simp [active] at one five
      all_goals try omega
      all_goals rcases one with h|h <;> rcases five with h'|h' <;> first | omega | (subst_vars; simp [GateOp.eval,f1,f5,h1,h5])

private theorem noShared8_9 (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (limit : C.gates.countP (charged {8,9}) ≤ 1)
    (read1 : readPin C 8) (read5 : readPin C 9) : False := by
  classical
  obtain ⟨g,hg,one⟩ := read1
  obtain ⟨v,hv,five⟩ := read5
  have eq : g = v := uniqueReader _ limit hg hv
    (List.any_eq_true.mpr ⟨8,one,by simp⟩) (List.any_eq_true.mpr ⟨9,five,by simp⟩)
  subst v
  let X := oneEach (1 : Fin 6) (2 : Fin 6)
  let Y := oneEach (1 : Fin 6) (3 : Fin 6)
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have extIn : ∀ p : Fin 12, p.val ≠ 8 → p.val ≠ 9 → X.getD p.val false = Y.getD p.val false := by decide +kernel
  have wires (u : ℕ) (hp : u ≠ 8) (hq : u ≠ 9) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact extIn ⟨u,raw⟩ hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      by_cases shared : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g
      · rw [shared]
        apply gate_swap8_9 g (fan g hg) one five
        all_goals simp only [show 8 < 12+k by omega,show 9 < 12+k by omega,ite_true]
        all_goals first | rw [val_input xlen (by decide)] | rw [val_input ylen (by decide)]
        all_goals decide +kernel
      · apply op_agree
        intro w hw
        by_cases before : w < 12+k
        · simp only [before,ite_true]
          apply ih w before
          all_goals rintro rfl
          all_goals apply shared
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨8,hw,by simp⟩) (List.any_eq_true.mpr ⟨8,one,by simp⟩)
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨9,hw,by simp⟩) (List.any_eq_true.mpr ⟨8,one,by simp⟩)
        · simp [before]
  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have same := wires C.output (by omega) (by omega)
  exact (by decide +kernel : maskT 1 2 ≠ maskT 1 3) ((rep 1 2).symm.trans (same.trans (rep 1 3)))

private theorem gate_swap9_10 (g : Gate) (law : legal g)
    (one : 9 ∈ active g.op g.inputs) (five : 10 ∈ active g.op g.inputs)
    (f h : ℕ → Bool) (f1 : f 9 = true) (f5 : f 10 = false)
    (h1 : h 9 = false) (h5 : h 10 = true) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,ins⟩
  change legal ⟨op,ins⟩ at law
  obtain ⟨hop,hlen⟩ := law
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  change 9 ∈ active op ins at one
  change 10 ∈ active op ins at five
  change op.eval (ins.map f) = op.eval (ins.map h)
  cases ins with
  | nil => simp [active] at one
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hop with rfl|rfl|rfl <;> simp [active] at one five <;> omega
    | cons b tl =>
      have empty : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tl
      rcases hop with rfl|rfl|rfl
      all_goals simp [active] at one five
      all_goals try omega
      all_goals rcases one with h|h <;> rcases five with h'|h' <;> first | omega | (subst_vars; simp [GateOp.eval,f1,f5,h1,h5])

private theorem noShared9_10 (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (limit : C.gates.countP (charged {9,10}) ≤ 1)
    (read1 : readPin C 9) (read5 : readPin C 10) : False := by
  classical
  obtain ⟨g,hg,one⟩ := read1
  obtain ⟨v,hv,five⟩ := read5
  have eq : g = v := uniqueReader _ limit hg hv
    (List.any_eq_true.mpr ⟨9,one,by simp⟩) (List.any_eq_true.mpr ⟨10,five,by simp⟩)
  subst v
  let X := oneEach (2 : Fin 6) (3 : Fin 6)
  let Y := oneEach (2 : Fin 6) (4 : Fin 6)
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have extIn : ∀ p : Fin 12, p.val ≠ 9 → p.val ≠ 10 → X.getD p.val false = Y.getD p.val false := by decide +kernel
  have wires (u : ℕ) (hp : u ≠ 9) (hq : u ≠ 10) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact extIn ⟨u,raw⟩ hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      by_cases shared : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g
      · rw [shared]
        apply gate_swap9_10 g (fan g hg) one five
        all_goals simp only [show 9 < 12+k by omega,show 10 < 12+k by omega,ite_true]
        all_goals first | rw [val_input xlen (by decide)] | rw [val_input ylen (by decide)]
        all_goals decide +kernel
      · apply op_agree
        intro w hw
        by_cases before : w < 12+k
        · simp only [before,ite_true]
          apply ih w before
          all_goals rintro rfl
          all_goals apply shared
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨9,hw,by simp⟩) (List.any_eq_true.mpr ⟨9,one,by simp⟩)
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨10,hw,by simp⟩) (List.any_eq_true.mpr ⟨9,one,by simp⟩)
        · simp [before]
  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have same := wires C.output (by omega) (by omega)
  exact (by decide +kernel : maskT 2 3 ≠ maskT 2 4) ((rep 2 3).symm.trans (same.trans (rep 2 4)))

private theorem gate_swap1_4 (g : Gate) (law : legal g)
    (one : 1 ∈ active g.op g.inputs) (five : 4 ∈ active g.op g.inputs)
    (f h : ℕ → Bool) (f1 : f 1 = true) (f5 : f 4 = false)
    (h1 : h 1 = false) (h5 : h 4 = true) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,ins⟩
  change legal ⟨op,ins⟩ at law
  obtain ⟨hop,hlen⟩ := law
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  change 1 ∈ active op ins at one
  change 4 ∈ active op ins at five
  change op.eval (ins.map f) = op.eval (ins.map h)
  cases ins with
  | nil => simp [active] at one
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hop with rfl|rfl|rfl <;> simp [active] at one five <;> omega
    | cons b tl =>
      have empty : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tl
      rcases hop with rfl|rfl|rfl
      all_goals simp [active] at one five
      all_goals try omega
      all_goals rcases one with h|h <;> rcases five with h'|h' <;> first | omega | (subst_vars; simp [GateOp.eval,f1,f5,h1,h5])

private theorem noShared1_4 (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (limit : C.gates.countP (charged {1,4}) ≤ 1)
    (read1 : readPin C 1) (read5 : readPin C 4) : False := by
  classical
  obtain ⟨g,hg,one⟩ := read1
  obtain ⟨v,hv,five⟩ := read5
  have eq : g = v := uniqueReader _ limit hg hv
    (List.any_eq_true.mpr ⟨1,one,by simp⟩) (List.any_eq_true.mpr ⟨4,five,by simp⟩)
  subst v
  let X := oneEach (1 : Fin 6) (1 : Fin 6)
  let Y := oneEach (4 : Fin 6) (1 : Fin 6)
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have extIn : ∀ p : Fin 12, p.val ≠ 1 → p.val ≠ 4 → X.getD p.val false = Y.getD p.val false := by decide +kernel
  have wires (u : ℕ) (hp : u ≠ 1) (hq : u ≠ 4) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact extIn ⟨u,raw⟩ hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      by_cases shared : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g
      · rw [shared]
        apply gate_swap1_4 g (fan g hg) one five
        all_goals simp only [show 1 < 12+k by omega,show 4 < 12+k by omega,ite_true]
        all_goals first | rw [val_input xlen (by decide)] | rw [val_input ylen (by decide)]
        all_goals decide +kernel
      · apply op_agree
        intro w hw
        by_cases before : w < 12+k
        · simp only [before,ite_true]
          apply ih w before
          all_goals rintro rfl
          all_goals apply shared
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨1,hw,by simp⟩) (List.any_eq_true.mpr ⟨1,one,by simp⟩)
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨4,hw,by simp⟩) (List.any_eq_true.mpr ⟨1,one,by simp⟩)
        · simp [before]
  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have same := wires C.output (by omega) (by omega)
  exact (by decide +kernel : maskT 1 1 ≠ maskT 4 1) ((rep 1 1).symm.trans (same.trans (rep 4 1)))

private theorem gate_swap3_4 (g : Gate) (law : legal g)
    (one : 3 ∈ active g.op g.inputs) (five : 4 ∈ active g.op g.inputs)
    (f h : ℕ → Bool) (f1 : f 3 = true) (f5 : f 4 = false)
    (h1 : h 3 = false) (h5 : h 4 = true) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,ins⟩
  change legal ⟨op,ins⟩ at law
  obtain ⟨hop,hlen⟩ := law
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  change 3 ∈ active op ins at one
  change 4 ∈ active op ins at five
  change op.eval (ins.map f) = op.eval (ins.map h)
  cases ins with
  | nil => simp [active] at one
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hop with rfl|rfl|rfl <;> simp [active] at one five <;> omega
    | cons b tl =>
      have empty : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tl
      rcases hop with rfl|rfl|rfl
      all_goals simp [active] at one five
      all_goals try omega
      all_goals rcases one with h|h <;> rcases five with h'|h' <;> first | omega | (subst_vars; simp [GateOp.eval,f1,f5,h1,h5])

private theorem noShared3_4 (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (limit : C.gates.countP (charged {3,4}) ≤ 1)
    (read1 : readPin C 3) (read5 : readPin C 4) : False := by
  classical
  obtain ⟨g,hg,one⟩ := read1
  obtain ⟨v,hv,five⟩ := read5
  have eq : g = v := uniqueReader _ limit hg hv
    (List.any_eq_true.mpr ⟨3,one,by simp⟩) (List.any_eq_true.mpr ⟨4,five,by simp⟩)
  subst v
  let X := oneEach (3 : Fin 6) (1 : Fin 6)
  let Y := oneEach (4 : Fin 6) (1 : Fin 6)
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have extIn : ∀ p : Fin 12, p.val ≠ 3 → p.val ≠ 4 → X.getD p.val false = Y.getD p.val false := by decide +kernel
  have wires (u : ℕ) (hp : u ≠ 3) (hq : u ≠ 4) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact extIn ⟨u,raw⟩ hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      by_cases shared : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g
      · rw [shared]
        apply gate_swap3_4 g (fan g hg) one five
        all_goals simp only [show 3 < 12+k by omega,show 4 < 12+k by omega,ite_true]
        all_goals first | rw [val_input xlen (by decide)] | rw [val_input ylen (by decide)]
        all_goals decide +kernel
      · apply op_agree
        intro w hw
        by_cases before : w < 12+k
        · simp only [before,ite_true]
          apply ih w before
          all_goals rintro rfl
          all_goals apply shared
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨3,hw,by simp⟩) (List.any_eq_true.mpr ⟨3,one,by simp⟩)
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨4,hw,by simp⟩) (List.any_eq_true.mpr ⟨3,one,by simp⟩)
        · simp [before]
  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have same := wires C.output (by omega) (by omega)
  exact (by decide +kernel : maskT 3 1 ≠ maskT 4 1) ((rep 3 1).symm.trans (same.trans (rep 4 1)))


theorem maskedFromFour
    (h89 : smallFloor 6 4 3679529) (h910 : smallFloor 6 4 3694953)
    (h14 : smallFloor 4 6 812129) (h18 : smallFloor 5 5 3672369)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C) (limit : C.size ≤ 12) :
    ¬ readPin C 1 ∧ ¬ readPin C 3 ∧ ¬ readPin C 9 := by
  have h8_9 := charge8_9 h89 C fan rep limit
  have h9_10 := charge9_10 h910 C fan rep limit
  have h1_4 := charge1_4 h14 C fan rep limit
  have h3_4 := charge3_4 h14 C fan rep limit
  have h1_8 := charge1_8 h18 C fan rep limit
  have h3_8 := charge3_8 h18 C fan rep limit
  have read8or10 : readPin C 8 ∨ readPin C 10 :=
    mustRead C rep 8 10 (by decide) (by decide) 1 2 1 4 (by decide)
      (fun p hp => (by decide +kernel : ∀ w : Fin 12, w.val ≠ 8 → w.val ≠ 10 →
        (oneEach (1 : Fin 6) (2 : Fin 6)).getD w.val false =
        (oneEach (1 : Fin 6) (4 : Fin 6)).getD w.val false) ⟨p,hp⟩)
  have not9 : ¬ readPin C 9 := by
    intro r9
    rcases read8or10 with r8 | r10
    · exact noShared8_9 C fan rep h8_9 r8 r9
    · exact noShared9_10 C fan rep h9_10 r9 r10
  have r8 : readPin C 8 := Or.resolve_right
    (mustRead C rep 8 9 (by decide) (by decide) 1 2 1 3 (by decide)
      (fun p hp => (by decide +kernel : ∀ w : Fin 12, w.val ≠ 8 → w.val ≠ 9 →
        (oneEach (1 : Fin 6) (2 : Fin 6)).getD w.val false =
        (oneEach (1 : Fin 6) (3 : Fin 6)).getD w.val false) ⟨p,hp⟩)) not9
  have r4 : readPin C 4 := by
    by_contra no4
    have r1 : readPin C 1 := Or.resolve_right
      (mustRead C rep 1 4 (by decide) (by decide) 1 1 4 1 (by decide)
        (fun p hp => (by decide +kernel : ∀ w : Fin 12, w.val ≠ 1 → w.val ≠ 4 →
          (oneEach (1 : Fin 6) (1 : Fin 6)).getD w.val false =
          (oneEach (4 : Fin 6) (1 : Fin 6)).getD w.val false) ⟨p,hp⟩)) no4
    have r3 : readPin C 3 := Or.resolve_right
      (mustRead C rep 3 4 (by decide) (by decide) 3 1 4 1 (by decide)
        (fun p hp => (by decide +kernel : ∀ w : Fin 12, w.val ≠ 3 → w.val ≠ 4 →
          (oneEach (3 : Fin 6) (1 : Fin 6)).getD w.val false =
          (oneEach (4 : Fin 6) (1 : Fin 6)).getD w.val false) ⟨p,hp⟩)) no4
    exact noFork C fan (a:=8) (b:=1) (c:=3) (by decide) (by decide) (by decide)
      (by simpa only [Finset.pair_comm 8 1] using h1_8)
      (by simpa only [Finset.pair_comm 8 3] using h3_8) r8 r1 r3
  exact ⟨fun p => noShared1_4 C fan rep h1_4 p r4,fun p => noShared3_4 C fan rep h3_4 p r4,not9⟩

def maskedCell (i j : Fin 6) (p : Fin 12) : Bool :=
  if p.val=1 ∨ p.val=3 ∨ p.val=9 then false else cell i j p

def masked (i j : Fin 6) : List Bool := List.ofFn (maskedCell i j)

theorem agreeMasked (C : Circuit) (rep : Represents maskT C)
    (h : ¬ readPin C 1 ∧ ¬ readPin C 3 ∧ ¬ readPin C 9)
    (i j : Fin 6) : C.eval (masked i j) = maskT i j := by
  let X := masked i j
  let Y := oneEach i j
  have hx : X.length = 12 := by simp [X,masked]
  have hy : Y.length = 12 := by simp [Y,oneEach]
  have base (w : ℕ) (hw : w < 12) (a : w ≠ 1) (b : w ≠ 3) (c : w ≠ 9) : X.getD w false = Y.getD w false :=
    (by decide +kernel : ∀ (r c : Fin 6) (p : Fin 12), p.val ≠ 1 → p.val ≠ 3 → p.val ≠ 9 →
      (masked r c).getD p.val false = (oneEach r c).getD p.val false) i j ⟨w,hw⟩ a b c
  have wires (u : ℕ) (u1 : u ≠ 1) (u3 : u ≠ 3) (u9 : u ≠ 9) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input hx raw,val_input hy raw]
        exact base u raw u1 u3 u9
      by_cases past : 12 + C.gates.length ≤ u
      · rw [val_ge hx past,val_ge hy past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate hx valid,val_gate hy valid]
      apply op_agree
      intro w hw
      by_cases before : w < 12+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact h.1 ⟨_,here,hw⟩
        · rintro rfl
          exact h.2.1 ⟨_,here,hw⟩
        · rintro rfl
          exact h.2.2 ⟨_,here,hw⟩
      · simp [before]
  have noRaw : ¬ C.output < 12 := by
    intro ho
    have discr : ∀ p : Fin 12, ∃ r c : Fin 6, (oneEach r c).getD p.val false ≠ maskT r c := by decide +kernel
    obtain ⟨r,c,wrong⟩ := discr ⟨C.output,ho⟩
    apply wrong
    have hv := rep r c
    change val C (oneEach r c) C.output = maskT r c at hv
    rwa [val_input (by simp [oneEach] : (oneEach r c).length=12) ho] at hv
  exact (wires C.output (by omega) (by omega) (by omega)).trans (rep i j)

theorem lowerFromFourAndResidual
    (h89 : smallFloor 6 4 3679529) (h910 : smallFloor 6 4 3694953)
    (h14 : smallFloor 4 6 812129) (h18 : smallFloor 5 5 3672369)
    (residual : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (masked i j) = maskT i j) → 13 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C) : 13 ≤ C.size := by
  by_contra! hs
  have h := maskedFromFour h89 h910 h14 h18 C fan rep (by omega)
  have low := residual C fan (agreeMasked C rep h)
  omega

private theorem mustReadOne (C : Circuit) (p : Fin 12) (X Y Z : List Bool)
    (hx : X.length=12) (hy : Y.length=12) (hz : Z.length=12)
    (away : ∀ k : Fin 12, k.val ≠ p.val → X.getD k.val false = Y.getD k.val false)
    (unequal : C.eval X ≠ C.eval Y) (accept : C.eval Z = true) (zoff : Z.getD p.val false = false) :
    readPin C p.val := by
  by_contra noRead
  have eq (w : ℕ) (ne : w ≠ p.val) : val C X w = val C Y w := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases raw : w < 12
      · rw [val_input hx raw,val_input hy raw]
        exact away ⟨w,raw⟩ ne
      by_cases past : 12+C.gates.length ≤ w
      · rw [val_ge hx past,val_ge hy past]
      obtain ⟨k,rfl⟩ : ∃ k, w=12+k := ⟨w-12,by omega⟩
      have valid : k < C.gates.length := by omega
      rw [val_gate hx valid,val_gate hy valid]
      apply op_agree
      intro w hw
      by_cases before : w < 12+k
      · simp only [before,ite_true]
        apply ih w before
        rintro rfl
        exact noRead ⟨_,gateAt_mem valid,hw⟩
      · simp [before]
  have out : C.output ≠ p.val := by
    intro h
    change val C Z C.output = true at accept
    rw [h,val_input hz p.isLt,zoff] at accept
    contradiction
  exact unequal (eq _ out)

private def disable (p q : Fin 12) : Option (Fin 12) := if q=p then none else some q
private theorem pull_disabled (p : Fin 12) (v : Fin 12 → Bool) (off : v p=false) :
    DeleteInput.pull (disable p) v = v := by
  funext q
  by_cases same : q=p
  · subst q
    simp [DeleteInput.pull,disable,off]
  · simp [DeleteInput.pull,disable,same]

private theorem chargeOne (C : Circuit) (fan : FanInTwo C) (p : Fin 12)
    (reads : readPin C p.val) (v : Fin 12 → Bool) (off : v p = false) (reject : C.eval (List.ofFn v)=false) :
    ∃ D : Circuit, FanInTwo D ∧ D.size+1 ≤ C.size ∧
      ∀ y : Fin 12 → Bool, y p=false → D.eval (List.ofFn y) = C.eval (List.ofFn y) := by
  have removed (k : ℕ) (hk : k ∈ ({p.val} : Finset ℕ)) : ∃ q : Fin 12, q.val=k ∧ disable p q=none := by
    exact ⟨p,(Finset.mem_singleton.mp hk).symm,by simp [disable]⟩
  have fails : ∃ z, circuitFun 12 C (DeleteInput.pull (disable p) z)=false := by
    refine ⟨v,?_⟩
    rw [pull_disabled p v off]
    exact reject
  obtain ⟨D,hd,eqv,count⟩ := deleteSignedPins C fan (disable p) {p.val} removed fails
  have existsGate : C.gates.countP (charged {p.val}) ≠ 0 := by
    intro zero
    obtain ⟨g,hg,hp⟩ := reads
    exact List.countP_eq_zero.mp zero g hg (by simp [charged,hp])
  refine ⟨D,hd,by omega,?_⟩
  intro y off
  change circuitFun 12 D y = circuitFun 12 C y
  rw [eqv]
  exact congrArg (circuitFun 12 C) (pull_disabled p y off)

def terminalFloor : Prop :=
  ∀ E : Circuit, FanInTwo E →
    (∀ i j : Fin 6, i.val ≠ 2 → i.val ≠ 3 → j.val ≠ 4 → E.eval (masked i j) = maskT i j) →
    11 ≤ E.size

theorem maskedResidualFromFace (floor : terminalFloor)
    (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j : Fin 6, C.eval (masked i j) = maskT i j) :
    13 ≤ C.size := by
  have read10 : readPin C 10 := by
    apply mustReadOne C 10 (masked 2 4) (masked 2 3) (masked 0 0) (by decide) (by decide) (by decide)
      (by decide +kernel)
    · rw [rep,rep]
      decide
    · exact rep 0 0
    · decide
  have off10 : ∀ (i j : Fin 6), j.val≠4 → maskedCell i j 10=false := by decide +kernel
  obtain ⟨D,hd,sz1,eq1⟩ := chargeOne C fan 10 read10 (maskedCell 2 3) (by decide) (rep 2 3)
  have rD (i j : Fin 6) (hj : j.val≠4) : D.eval (masked i j)=maskT i j :=
    (eq1 _ (off10 i j hj)).trans (rep i j)
  have read2 : readPin D 2 := by
    apply mustReadOne D 2 (masked 2 0) (masked 1 0) (masked 0 0) (by decide) (by decide) (by decide)
      (by decide +kernel)
    · rw [rD 2 0 (by decide),rD 1 0 (by decide)]
      decide
    · exact rD 0 0 (by decide)
    · decide
  have off2 : ∀ (i j : Fin 6), i.val≠2 → maskedCell i j 2=false := by decide +kernel
  obtain ⟨E,he,sz2,eq2⟩ := chargeOne D hd 2 read2 (maskedCell 1 0) (by decide) (rD 1 0 (by decide))
  have endRep (i j : Fin 6) (hi : i.val≠2) (_ : i.val≠3) (hj : j.val≠4) : E.eval (masked i j)=maskT i j :=
    (eq2 _ (off2 i j hi)).trans (rD i j hj)
  have limit := floor E he endRep
  omega

end Masked734


namespace SecondaryTwin734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SharedSigned734
variable [family : Geometry]
theorem refuteMappedSamples (fuel raw : ℕ) {r c : Nat} (tbl : Fin r → Fin c → Bool) (sampleIn : Fin r × Fin c → List Bool) (rows : List (Fin r × Fin c)) (pins : List ℕ)
    (hX2P_len : (rows.map sampleIn).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map sampleIn, w.length = raw)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range raw).all (fun i => let x := beh (rows.map sampleIn) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => tbl p.1 p.2)) = M60)
    (roots_ok : (pins.sublists.filter (okRoot fuel)).all (fun l => !nopt fuel l) = true) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ fuel)
    (hrep : ∀ i j, C.eval (sampleIn (i,j)) = tbl i j) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map sampleIn) i) := by
    intro i; by_cases h : i < raw
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map sampleIn)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF raw (rows.map sampleIn) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 fuel l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ fuel + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot fuel l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (fuel + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter (okRoot fuel)) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have yes := nopt_complete fuel l hl_nd hlive'
  have no := List.all_eq_true.mp roots_ok l hl_root
  rw [yes] at no
  exact Bool.noConfusion no


end SecondaryTwin734

namespace First3590
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 50
  goal := 0x3ffffffffffff
  pivot := 0x4000000000000
  full := 0xfffffffffffffffffffffffff
  negative := 0xffffffffffffc000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 3) (j : Fin 5) := Nat.testBit 3590 (5*i.val+j.val)
def sampleIn (z : Fin 3 × Fin 5) : List Bool := List.ofFn fun p : Fin 8 => if p.val = 0 ∨ p.val = 6 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 3 × Fin 5) := [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(0,0),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(0,0),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(0,0),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(0,0),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(0,0),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3),(2,4)]
private def pins : List Nat := [0x24090240902400ffc0000000,0x401004010043ff00000003ff,0x1e0781e0781e000003ff00000,0x280a0280a02800000000ffc00,0x812048120481000003ff00000,0xe0380e0380e03ffffc0000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x24090240902400ffc0000000,0x401004010043ff00000003ff,0x1e0781e0781e000003ff00000,0x280a0280a02800000000ffc00,0x812048120481000003ff00000,0xe0380e0380e03ffffc0000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end First3590

namespace First3281
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 54
  goal := 0x3fffffffffffff
  pivot := 0x40000000000000
  full := 0xfffffffffffffffffffffffffff
  negative := 0xfffffffffffffc0000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 3) (j : Fin 5) := Nat.testBit 3281 (5*i.val+j.val)
def sampleIn (z : Fin 3 × Fin 5) : List Bool := List.ofFn fun p : Fin 8 => if p.val = 1 ∨ p.val = 6 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 3 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,2),(2,3),(2,4)]
private def pins : List Nat := [0x804020100807fe00007fc0000,0x381c0e070381c000000003ffff,0x402010080402001ff0000001ff,0x211088442211080000ff8000000,0x90482412090480000000003fe00,0xe070381c0e0703ffff000000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x804020100807fe00007fc0000,0x381c0e070381c000000003ffff,0x402010080402001ff0000001ff,0x211088442211080000ff8000000,0x90482412090480000000003fe00,0xe070381c0e0703ffff000000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end First3281

namespace First6185
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 55
  goal := 0x7fffffffffffff
  pivot := 0x80000000000000
  full := 0x3fffffffffffffffffffffffffff
  negative := 0x3fffffffffffff80000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 4) := Nat.testBit 6185 (4*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 8 => if p.val = 1 ∨ p.val = 6 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
private def pins : List Nat := [0x180300600c01800000003fffff,0x12024048090127ff000000007ff,0x700e01c038070000ffe00000000,0xa0941282504a0800001ffc00000,0x20841082104208000ffe003ff800,0x380700e01c03807ff00000000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x180300600c01800000003fffff,0x12024048090127ff000000007ff,0x700e01c038070000ffe00000000,0xa0941282504a0800001ffc00000,0x20841082104208000ffe003ff800,0x380700e01c03807ff00000000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end First6185

namespace First12385
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 55
  goal := 0x7fffffffffffff
  pivot := 0x80000000000000
  full := 0x3fffffffffffffffffffffffffff
  negative := 0x3fffffffffffff80000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 4) := Nat.testBit 12385 (4*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 8 => if p.val = 1 ∨ p.val = 7 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3)]
private def pins : List Nat := [0x380700e01c03800000000007ff,0x140280500a014000ffe000007ff,0x2084108210420fff000003ff800,0xf01e03c0780f000000000000000,0x141282504a0941000001ffc00000,0x300600c01803007ffffe00000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x380700e01c03800000000007ff,0x140280500a014000ffe000007ff,0x2084108210420fff000003ff800,0xf01e03c0780f000000000000000,0x141282504a0941000001ffc00000,0x300600c01803007ffffe00000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end First12385

namespace FirstReader734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
def rowPick : Fin 4 → Fin 6 := ![0,1,4,5]
def colPick : Fin 5 → Fin 6 := ![0,1,2,3,5]
def target (i : Fin 4) (j : Fin 5) := Nat.testBit 114897 (5*i.val+j.val)
def query (i : Fin 4) (j : Fin 5) : List Bool := Masked734.masked (rowPick i) (colPick j)
private theorem readerBound {h w n m : Nat} (U : Fin h → Fin w → Bool)
    (Y : Fin h → Fin w → Fin m → Bool) (C : Circuit) (fan : FanInTwo C)
    (a : Fin n) (src : Fin n → Option (Fin m)) (fa : src a = none)
    (rep : ∀ i j, C.eval (List.ofFn (DeleteInput.pull src (Y i j))) = U i j)
    (zero : ∃ i j, U i j = false) (sz : C.size ≤ 10)
    (floor : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (List.ofFn (Y i j)) = U i j) → 9 ≤ D.size) :
    C.gates.countP (charged {a.val}) ≤ 1 := by
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin n, z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,h0⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨Y i j,(rep i j).trans h0⟩
  have repr (x : Fin h) (y : Fin w) : D.eval (List.ofFn (Y x y)) = U x y := by
    change circuitFun m D (Y x y) = U x y
    rw [eqv]
    exact rep x y
  have lo := floor D hd repr
  omega
theorem bound0 (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (query i j) = target i j) (sz : C.size ≤ 10) :
    C.gates.countP (charged {0}) ≤ 1 := by
  let src : Fin 12 → Option (Fin 8) := ![none,none,none,none,some 1,some 2,some 3,some 4,some 5,none,none,some 7]
  let rs : Fin 3 → Fin 4 := ![1,2,3]
  let cs : Fin 5 → Fin 5 := ![0,1,2,3,4]
  let X := fun (i : Fin 3) (j : Fin 5) (v : Fin 8) => (First3590.sampleIn (i,j)).getD v.val false
  refine readerBound First3590.truth X C fan (0 : Fin 12) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have e : ∀ i j, List.ofFn (DeleteInput.pull src (X i j)) = query (rs i) (cs j) := by decide +kernel
    rw [e]
    exact (rep _ _).trans ((by decide +kernel : ∀ i j, target (rs i) (cs j) = First3590.truth i j) i j)
  · intro E hf hr
    apply First3590.lower E hf
    intro i j
    have e : ∀ i j, List.ofFn (X i j) = First3590.sampleIn (i,j) := by decide +kernel
    simpa only [e] using hr i j
theorem bound4 (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (query i j) = target i j) (sz : C.size ≤ 10) :
    C.gates.countP (charged {4}) ≤ 1 := by
  let src : Fin 12 → Option (Fin 8) := ![some 0,none,none,none,none,some 2,some 3,some 4,some 5,none,none,some 7]
  let rs : Fin 3 → Fin 4 := ![0,1,3]
  let cs : Fin 5 → Fin 5 := ![0,1,2,3,4]
  let X := fun (i : Fin 3) (j : Fin 5) (v : Fin 8) => (First3281.sampleIn (i,j)).getD v.val false
  refine readerBound First3281.truth X C fan (4 : Fin 12) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have e : ∀ i j, List.ofFn (DeleteInput.pull src (X i j)) = query (rs i) (cs j) := by decide +kernel
    rw [e]
    exact (rep _ _).trans ((by decide +kernel : ∀ i j, target (rs i) (cs j) = First3281.truth i j) i j)
  · intro E hf hr
    apply First3281.lower E hf
    intro i j
    have e : ∀ i j, List.ofFn (X i j) = First3281.sampleIn (i,j) := by decide +kernel
    simpa only [e] using hr i j
theorem bound7 (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (query i j) = target i j) (sz : C.size ≤ 10) :
    C.gates.countP (charged {7}) ≤ 1 := by
  let src : Fin 12 → Option (Fin 8) := ![some 0,none,none,none,some 2,some 3,some 4,none,some 5,none,none,some 7]
  let rs : Fin 4 → Fin 4 := ![0,1,2,3]
  let cs : Fin 4 → Fin 5 := ![0,2,3,4]
  let X := fun (i : Fin 4) (j : Fin 4) (v : Fin 8) => (First6185.sampleIn (i,j)).getD v.val false
  refine readerBound First6185.truth X C fan (7 : Fin 12) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have e : ∀ i j, List.ofFn (DeleteInput.pull src (X i j)) = query (rs i) (cs j) := by decide +kernel
    rw [e]
    exact (rep _ _).trans ((by decide +kernel : ∀ i j, target (rs i) (cs j) = First6185.truth i j) i j)
  · intro E hf hr
    apply First6185.lower E hf
    intro i j
    have e : ∀ i j, List.ofFn (X i j) = First6185.sampleIn (i,j) := by decide +kernel
    simpa only [e] using hr i j
theorem bound11 (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (query i j) = target i j) (sz : C.size ≤ 10) :
    C.gates.countP (charged {11}) ≤ 1 := by
  let src : Fin 12 → Option (Fin 8) := ![some 0,none,none,none,some 2,some 3,some 4,some 5,some 6,none,none,none]
  let rs : Fin 4 → Fin 4 := ![0,1,2,3]
  let cs : Fin 4 → Fin 5 := ![0,1,2,3]
  let X := fun (i : Fin 4) (j : Fin 4) (v : Fin 8) => (First12385.sampleIn (i,j)).getD v.val false
  refine readerBound First12385.truth X C fan (11 : Fin 12) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have e : ∀ i j, List.ofFn (DeleteInput.pull src (X i j)) = query (rs i) (cs j) := by decide +kernel
    rw [e]
    exact (rep _ _).trans ((by decide +kernel : ∀ i j, target (rs i) (cs j) = First12385.truth i j) i j)
  · intro E hf hr
    apply First12385.lower E hf
    intro i j
    have e : ∀ i j, List.ofFn (X i j) = First12385.sampleIn (i,j) := by decide +kernel
    simpa only [e] using hr i j
end FirstReader734

namespace FirstReader734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval

structure Config where
  op : Fin 3
  a : Fin 13
  b : Fin 13
deriving DecidableEq, Fintype

def slot (u : Nat) : Fin 13 := ⟨min u 12,by omega⟩
def unionC (x y : Nat) : Config := ⟨1,slot x,slot y⟩
def interC (x y : Nat) : Config := ⟨0,slot x,slot y⟩
def negC (x : Nat) : Config := ⟨2,slot x,12⟩
def config (g : Gate) : Config :=
  match g.op,g.inputs with
  | .not,x::_ => negC x
  | .not,[] | .and,[] => negC 12
  | .and,x::y::_ => interC x y
  | .or,x::y::_ => unionC x y
  | .and,[x] | .or,[x] => unionC x x
  | _,_ => unionC 12 12
def value (c : Config) (X : List Bool) :=
  if c.op.val = 0 then X.getD c.a.val false && X.getD c.b.val false
  else if c.op.val = 1 then X.getD c.a.val false || X.getD c.b.val false
  else !(X.getD c.a.val false)
def picked (p : Nat) : Bool := p==0 || p==4 || p==7 || p==11
def lost (c : Config) (p : Nat) : Bool := picked p && ((c.a.val == p) || (c.op.val != 2 && c.b.val == p))
def encoded (c : Config) (i : Fin 4) (j : Fin 5) : List Bool :=
  List.ofFn fun w : Fin 13 =>
    if w.val=12 then value c (query i j)
    else if lost c w.val then false else (query i j).getD w.val false

private theorem slot_read {X : List Bool} (hlen : X.length=12) (x : Nat) :
    X.getD (slot x).val false = X.getD x false := by
  by_cases h : x<12
  · simp [slot,Nat.min_eq_left (by omega : x≤12)]
  · have hx : X.length ≤ x := by omega
    have h12 : X.length ≤ 12 := by omega
    simp only [slot,Nat.min_eq_right (by omega : 12≤x)]
    rw [List.getD_eq_default _ _ hx,List.getD_eq_default _ _ h12]

private theorem headValue (g : Gate) (valid : g.op ∈ ({.and,.or,.not} : Set GateOp)) (len : g.inputs.length ≤ 2)
    (X : List Bool) (hlen : X.length=12) :
    g.op.eval (g.inputs.map fun p => X.getD p false) = value (config g) X := by
  obtain ⟨op,xs⟩ := g
  have zero : X.getD 12 false = false := List.getD_eq_default _ _ (by omega)
  have z0 : X[12]?.getD false = false := by simpa only [List.getD_eq_getElem?_getD] using zero
  have sr (x : Nat) : X[(slot x).val]?.getD false = X[x]?.getD false := by
    simpa only [List.getD_eq_getElem?_getD] using slot_read hlen x
  rcases valid with h|h|h <;> change op = _ at h <;> subst op <;>
    cases xs with
    | nil => simp [config,unionC,negC,value,slot,GateOp.eval,z0]
    | cons a tl =>
      cases tl with
      | nil => simp [config,unionC,negC,value,GateOp.eval,sr]
      | cons b tail =>
        cases tail with
        | nil => simp [config,interC,unionC,negC,value,GateOp.eval,sr]
        | cons x rest => simp at len

private theorem lost_picked (c : Config) (p : Nat) (h : lost c p = true) :
    p = 0 ∨ p = 4 ∨ p = 7 ∨ p = 11 := by
  simp only [lost,Bool.and_eq_true] at h
  simpa [picked,or_assoc] using h.1

private theorem headReads (g : Gate) (valid : g.op ∈ ({.and,.or,.not} : Set GateOp)) (len : g.inputs.length ≤ 2)
    (p : Nat) (gone : lost (config g) p = true) : p ∈ active g.op g.inputs := by
  have psmall : p<12 := by rcases lost_picked _ _ gone with h|h|h|h <;> omega
  have eqSlot (u : Nat) : (slot u).val = p ↔ u=p := by
    simp only [slot]
    omega
  simp only [lost,Bool.and_eq_true] at gone
  have used := gone.2
  obtain ⟨op,xs⟩ := g
  rcases valid with h|h|h <;> change op = _ at h <;> subst op <;>
    cases xs with
    | nil => simp [config,unionC,negC,slot,psmall.ne,Ne.symm psmall.ne] at used
    | cons a tl =>
      cases tl with
      | nil =>
        simp [config,unionC,negC,eqSlot] at used
        simp [active,used]
      | cons b tail =>
        cases tail with
        | nil =>
          simp [config,interC,unionC,negC,eqSlot] at used
          first
          | rcases used with h|h <;> subst p <;> simp [active]
          | subst p; simp [active]
        | cons x rest => simp at len

private theorem opAgreeSuffix (g : Gate) (f h : Nat → Bool)
    (same : ∀ x ∈ active g.op g.inputs, f x = h x) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  obtain ⟨op,xs⟩ := g
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have e := same a (by simp [active])
      simp [GateOp.eval,e]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)

private theorem agreeExcept (C : Circuit) (X Y : List Bool) (len : Nat) (keep : Nat → Bool)
    (xlen : X.length=len) (ylen : Y.length=len) (out : keep C.output = true)
    (uses : ∀ g ∈ C.gates, ∀ p ∈ active g.op g.inputs, keep p = true)
    (raw : ∀ p<len, keep p=true → X.getD p false = Y.getD p false) : C.eval X = C.eval Y := by
  have wires (u : Nat) (ok : keep u = true) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases low : u<len
      · rw [val_input xlen low,val_input ylen low]
        exact raw _ low ok
      by_cases past : len+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k,u=len+k := ⟨u-len,by omega⟩
      have valid : k<C.gates.length := by omega
      have mem := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply opAgreeSuffix
      intro p hp
      by_cases before : p<len+k
      · simp only [before,ite_true]
        exact ih p before (uses _ mem p hp)
      · simp [before]
  exact wires _ out

theorem terminalOutputHigh (C : Circuit) (rep : ∀ i j, C.eval (query i j) = target i j) : 12 ≤ C.output := by
  by_contra! small
  obtain ⟨i,j,e⟩ := (by decide +kernel : ∀ u : Fin 12, ∃ i j, (query i j).getD u.val false ≠ target i j) ⟨C.output,small⟩
  apply e
  have h := rep i j
  change val C (query i j) C.output = target i j at h
  rw [val_input (by simp [query,Masked734.masked] : (query i j).length =12) small] at h
  exact h

theorem suffixReduction (g : Gate) (tail : List Gate) (o : Nat)
    (fan : FanInTwo (⟨g::tail,o⟩ : Circuit)) (size : (⟨g::tail,o⟩ : Circuit).size ≤ 10)
    (rep : ∀ i j, (⟨g::tail,o⟩ : Circuit).eval (query i j) = target i j) :
    ∀ i j, (⟨tail,o⟩ : Circuit).eval (encoded (config g) i j) = target i j := by
  let C : Circuit := ⟨g::tail,o⟩
  let E : Circuit := ⟨tail,o⟩
  have fg := fan g (by simp)
  have uses (f : Gate) (hf : f ∈ tail) (p : Nat) (hp : p ∈ active f.op f.inputs) : lost (config g) p = false := by
    by_contra! bad
    have yes : lost (config g) p = true := by cases h : lost (config g) p <;> simp_all
    have oh := headReads g fg.1 fg.2 p yes
    have low : C.gates.countP (charged {p}) ≤ 1 := by
      rcases lost_picked _ _ yes with h|h|h|h <;> subst p
      · exact bound0 C fan rep size
      · exact bound4 C fan rep size
      · exact bound7 C fan rep size
      · exact bound11 C fan rep size
    have applied : charged {p} g = true := List.any_eq_true.mpr ⟨p,oh,by simp⟩
    have none : tail.countP (charged {p}) = 0 := by
      simpa [C,List.countP_cons,applied] using low
    exact (List.countP_eq_zero.mp none f hf) (List.any_eq_true.mpr ⟨p,hp,by simp⟩)
  have out : lost (config g) o = false := by
    have lo : 12 ≤ o := terminalOutputHigh C rep
    by_contra! no
    have e : lost (config g) o = true := by cases h : lost (config g) o <;> simp_all
    rcases lost_picked _ _ e with h|h|h|h <;> omega
  intro i j
  let X := query i j
  let Y := X ++ [value (config g) X]
  have xlen : X.length = 12 := by simp [X,query,Masked734.masked]
  have exactY : E.eval Y = target i j := by
    have he := rep i j
    change E.eval (X ++ [g.op.eval (g.inputs.map fun u => X.getD u false)]) = target i j at he
    rwa [headValue g fg.1 fg.2 X xlen] at he
  apply Eq.trans _ exactY
  apply agreeExcept E (encoded (config g) i j) Y 13 (fun p => !lost (config g) p)
    (by simp [encoded]) (by simp [Y,xlen]) (by simpa [E] using out) (by
      intro f hf p hp
      simpa using uses f hf p hp)
  intro p hp ok
  have keep : lost (config g) p = false := by simpa using ok
  unfold encoded
  rw [getD_ofFn' 13 _ false ⟨p,hp⟩]
  by_cases last : p=12
  · subst p
    simp [Y,List.getD_eq_getElem?_getD,List.getElem?_append,xlen]
    rfl
  · have sub : p<12 := by omega
    simp [last,keep,Y,List.getD_eq_getElem?_getD,List.getElem?_append,xlen,sub,X]

end FirstReader734

namespace FirstReader734
open SharedSigned734 L_meta_60478_aux.Transfer.Restriction

theorem behOf {α : Type} (L : List α) (X : α → List Bool) (p : Nat) :
    beh (L.map X) p = enc (L.map fun a => (X a).getD p false) := by
  simp only [beh,List.map_map,Function.comp_def]

private theorem enc_and [Geometry] {α : Type} (L : List α) (f g : α → Bool) :
    enc (L.map fun a => f a && g a) = enc (L.map f) &&& enc (L.map g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_enc,Nat.testBit_land,testBit_enc,testBit_enc]
  by_cases h : i<L.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have n := List.getElem?_eq_none (i:=i) (l:=L) (by omega)
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,n]
private theorem enc_or [Geometry] {α : Type} (L : List α) (f g : α → Bool) :
    enc (L.map fun a => f a || g a) = enc (L.map f) ||| enc (L.map g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_enc,Nat.testBit_lor,testBit_enc,testBit_enc]
  by_cases h : i<L.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have n := List.getElem?_eq_none (i:=i) (l:=L) (by omega)
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,n]
private theorem enc_neg [Geometry] {α : Type} (L : List α) (f : α → Bool) (len : L.length=2*P) :
    enc (L.map fun a => !f a) = M2 ^^^ enc (L.map f) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_enc,Nat.testBit_xor,testBit_enc,testBit_M2]
  by_cases h : i<L.length
  · have hi : i<2*P := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h,hi]
  · have nh : ¬i<2*P := by omega
    have n := List.getElem?_eq_none (i:=i) (l:=L) (by omega)
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,n,nh]

private theorem enc_zero {α : Type} (L : List α) : enc (L.map fun _ => false) = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,enc,ih]; rfl

def gateWord [Geometry] (base : Fin 13 → Nat) (c : Config) : Nat :=
  if c.op.val=0 then base c.a &&& base c.b
  else if c.op.val=1 then base c.a ||| base c.b
  else M2 ^^^ base c.a
def word [Geometry] (base : Fin 13 → Nat) (c : Config) (p : Fin 13) : Nat :=
  if p.val=12 then gateWord base c else if lost c p.val then 0 else base p

theorem wordCorrect [Geometry] (L : List (Fin 4 × Fin 5)) (len : L.length=2*P) (base : Fin 13 → Nat)
    (base_ok : ∀ p : Fin 13, enc (L.map fun z => (query z.1 z.2).getD p.val false) = base p)
    (c : Config) (p : Fin 13) :
    beh (L.map fun z => encoded c z.1 z.2) p.val = word base c p := by
  rw [behOf]
  simp only [encoded,getD_ofFn' 13 _ false p]
  unfold word
  by_cases last : p.val=12
  · simp only [last,if_true,value,gateWord]
    split_ifs with a b
    · simp only [enc_and,base_ok]
    · simp only [enc_or,base_ok]
    · rw [enc_neg L _ len,base_ok]
  · by_cases drop : lost c p.val = true
    · simp only [last,if_false,drop,if_true]
      exact enc_zero L
    · simp only [last,if_false,drop]
      exact base_ok p
end FirstReader734

namespace FirstReaderCover734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SharedSigned734 FirstReader734
local instance : Geometry where
  width := 91
  goal := 0x7ffffffffffffffffffffff
  pivot := 0x80000000000000000000000
  full := 0x3fffffffffffffffffffffffffffffffffffffffffffff
  negative := 0x3ffffffffffffffffffffff80000000000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
private def rows : List (Fin 4 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,2),(3,3),(3,4)]
private def base : Fin 13 → Nat := ![0xe007003801c00e00700380000000000000003ffffff,0x0,0x0,0x0,0x7803c01e00f007803c01e00000001fff0000000000000,0x3801c00e007003801c00e007fffffe0000000000000000,0x9004802401200900480240003ffe0000000000001fff,0x1020810408204102081040fffc0000000007ffc000000,0xa045022811408a045022810000000000fff8000000000,0x0,0x0,0x204102081040820410208100000001fff0000003ffe000,0x0]
private theorem width : rows.length = 2*P := by decide +kernel
private theorem base_ok : ∀ p : Fin 13, enc (rows.map fun z => (query z.1 z.2).getD p.val false) = base p := by decide +kernel
private theorem outcome : enc (rows.map fun z => target z.1 z.2) = M60 := by decide +kernel
private def w0 : Nat := 0x1fff
private def w1 : Nat := 0x3ffe000
private def w2 : Nat := 0x1fff0000000000000
private def w3 : Nat := 0x3ffe0000000000000000
private def w4 : Nat := 0x7ffc0000000000000000000
private def w5 : Nat := 0x2001000800400200100080000000000000000000000
private def w6 : Nat := 0x4002001000800400200100000000000000000000000
private def w7 : Nat := 0xe007003801c00e00700380000000000000003ffffff
private def w8 : Nat := 0x80040020010008004002000000000000000000000000
private def w9 : Nat := 0x9004802401200900480240003ffe0000000000001fff
private def w10 : Nat := 0x9e04f027813c09e04f0278003ffe0000000003ffffff
private def w11 : Nat := 0x100080040020010008004000000000000000000000000
private def w12 : Nat := 0x1020810408204102081040fffc0000000007ffc000000
private def w13 : Nat := 0x10e087043821c10e087043fffc0000000007fffffffff
private def w14 : Nat := 0x1920c906483241920c9064ffffffe0000007ffc001fff
private def w15 : Nat := 0x200100080040020010008000000000000000000000000
private def w16 : Nat := 0x7803c01e00f007803c01e00000001fff0000000000000
private def w17 : Nat := 0x7823c11e08f047823c11e0fffc001fff0007ffc000000
private def w18 : Nat := 0x78e3c71e38f1c78e3c71e38000001fff0000003ffffff
private def w19 : Nat := 0x7903c81e40f207903c81e40003ffffff0000000001fff
private def w20 : Nat := 0x7fe3ff1ff8ffc7fe3ff1ff8000001ffffffffffffffff
private def w21 : Nat := 0x800400200100080040020000000000000000000000000
private def w22 : Nat := 0xa045022811408a045022810000000000fff8000000000
private def w23 : Nat := 0xa0e507283941ca0e5072838000000000fff8003ffffff
private def w24 : Nat := 0xa9454a2a51528a9454a2a50003ffe000fff8000001fff
private def w25 : Nat := 0xb065832c1960cb065832c1fffc000000ffffffc000000
private def w26 : Nat := 0xf847c23e11f08f847c23e10000001ffffff8000000000
private def w27 : Nat := 0x1fbefdf7efbf7dfbefdf7efffffffe000ffffffc001fff
private def w28 : Nat := 0x2001000800400200100080000000000000000000000000
private def w29 : Nat := 0x204102081040820410208100000001fff0000003ffe000
private def w30 : Nat := 0x204f027813c09e04f0278138000001fff0000003ffffff
private def w31 : Nat := 0x20d106883441a20d10688340003ffffff0000003ffffff
private def w32 : Nat := 0x21430a1850c2861430a1850fffc001fff0007fffffe000
private def w33 : Nat := 0x27c13e09f04f827c13e09f00000001fff0000003ffe000
private def w34 : Nat := 0x2a45522a91548aa45522a910000001ffffff8003ffe000
private def w35 : Nat := 0x35fbafdd7eebf75fbafdd7effffffffff0007fffffffff
private def w36 : Nat := 0x3801c00e007003801c00e007fffffe0000000000000000
private def w37 : Nat := 0x380fc07e03f01f80fc07e03ffffffe0000000003ffffff
private def w38 : Nat := 0x3841c20e107083841c20e107fffffffff0000003ffe000
private def w39 : Nat := 0x387fc3fe1ff0ff87fc3fe1fffffffe000fffffffffffff
private def w40 : Nat := 0x3891c48e247123891c48e247fffffe0000000000001fff
private def w41 : Nat := 0x3903c81e40f207903c81e40ffffffe0000007ffc000000
private def w42 : Nat := 0x3a05d02e81740ba05d02e817fffffe000fff8000000000
private def w43 : Nat := 0x3efdf7efbf7dfbefdf7efbf0003fffffffff8003ffffff
private def w44 : Nat := 0x3f6ffb7fdbfedff6ffb7fdbfffc001ffffffffffffe000
private def w45 : Nat := 0x3f81fc0fe07f03f81fc0fe07fffffffff0000000000000
private def w46 : Nat := 0x3ff1ff8ffc7fe3ff1ff8ffc7fffffffffffffffc000000
private def pool : Fin 40 → List Nat := ![[w3,w7,w9,w12,w16,w22,w29,w36],[w7,w9,w12,w16,w20,w22,w29,w36],[w7,w9,w12,w16,w21,w22,w29,w36],[w7,w9,w12,w16,w22,w24,w29,w36],[w7,w9,w12,w16,w22,w29,w35,w36],[w7,w9,w12,w16,w22,w29,w36,w40],[w7,w9,w12,w16,w22,w29,w36,w42],[w7,w9,w12,w16,w22,w29,w36,w44],[w0,w9,w12,w16,w22,w29,w36],[w4,w7,w9,w16,w22,w29,w36],[w6,w9,w12,w16,w22,w29,w36],[w7,w8,w9,w12,w22,w29,w36],[w7,w9,w12,w15,w22,w29,w36],[w7,w9,w12,w16,w22,w27,w36],[w7,w9,w12,w16,w22,w28,w36],[w7,w9,w12,w16,w22,w31,w36],[w7,w9,w12,w16,w22,w34,w36],[w7,w9,w12,w16,w22,w36,w38],[w7,w9,w12,w19,w22,w29,w36],[w7,w9,w12,w22,w26,w29,w36],[w7,w9,w12,w22,w29,w36,w39],[w7,w9,w12,w22,w29,w36,w45],[w7,w9,w14,w16,w22,w29,w36],[w7,w9,w16,w22,w25,w29,w36],[w7,w9,w16,w22,w29,w36,w41],[w7,w9,w16,w22,w29,w36,w43],[w9,w10,w12,w16,w22,w29,w36],[w9,w12,w16,w22,w23,w29,w36],[w9,w12,w16,w22,w29,w36,w37],[w9,w12,w16,w22,w29,w36,w46],[w1,w9,w12,w16,w22,w36],[w2,w7,w9,w12,w22,w36],[w5,w9,w16,w22,w29,w36],[w7,w9,w11,w22,w29,w36],[w7,w9,w12,w22,w33,w36],[w7,w9,w16,w22,w32,w36],[w7,w9,w17,w22,w29,w36],[w9,w12,w16,w22,w30,w36],[w9,w12,w18,w22,w29,w36],[w9,w13,w16,w22,w29,w36]]
private def selectors : Nat → Nat
  | 0 => 0x78000a808000000000
  | 1 => 0x7c000c84b000000000000000000000000000000000000000
  | 2 => 0x84000080000000000000b00000800e000089000000000000
  | 3 => 0x8c00000a000000000009
  | 4 => 0xe7c0000780000000000000000000000
  | 5 => 0x250006e769c980000000000000000000
  | 6 => 0x980000000000000000000000000000000000000000000
  | 7 => 0xd600548000068044000660501500001c0220004e4495000
  | 8 => 0x100000170c64c00006c08c001701662400002700f000
  | 9 => 0x8cf462000025000000000000000000000000000000000000
  | 10 => 0x1d75d75d75d75d75d75d000000000000000000000000010
  | 11 => 0x0
  | 12 => 0x41041041041041041054514514514514514514000000000
  | 13 => 0x1041041046596596596596596596471c71c71c71c71c71c7
  | 14 => 0x4104104104
  | 15 => 0x34d34d34d34d34d34d340
  | _ => 0
private def pick (c : Config) : Fin 40 :=
  let u := c.op.val*169+c.a.val*13+c.b.val
  ⟨min 39 ((selectors (u/32) >>> (6*(u%32))) % 64),by omega⟩
private theorem pools_nd : ∀ (i : Fin 40), (pool i).Nodup := by decide +kernel
private theorem covered : ∀ (c : Config) (p : Fin 13),
    (let x := word base c p; Nat.beq x 0 || Nat.beq x M2 || (pool (pick c)).contains x) = true := by decide +kernel
private def r0 : List Nat := [w3,w7,w9,w12,w16,w22,w29,w36]
private def r1 : List Nat := [w7,w9,w12,w16,w20,w22,w29]
private def r2 : List Nat := [w7,w9,w12,w16,w20,w22,w29,w36]
private def r3 : List Nat := [w7,w9,w12,w16,w21,w22,w29,w36]
private def r4 : List Nat := [w7,w9,w12,w16,w22,w24,w29,w36]
private def r5 : List Nat := [w7,w9,w12,w16,w22,w27,w36]
private def r6 : List Nat := [w7,w9,w12,w16,w22,w29,w35,w36]
private def r7 : List Nat := [w7,w9,w12,w16,w22,w29,w36]
private def r8 : List Nat := [w7,w9,w12,w16,w22,w29,w36,w40]
private def r9 : List Nat := [w7,w9,w12,w16,w22,w29,w36,w42]
private def r10 : List Nat := [w7,w9,w12,w16,w22,w29,w36,w44]
private def r11 : List Nat := [w7,w9,w12,w16,w22,w31,w36]
private def r12 : List Nat := [w7,w9,w12,w16,w22,w34,w36]
private def r13 : List Nat := [w7,w9,w12,w16,w22,w36,w38]
private def r14 : List Nat := [w7,w9,w12,w16,w22,w38]
private def r15 : List Nat := [w7,w9,w12,w16,w24,w29,w36]
private def r16 : List Nat := [w7,w9,w12,w16,w29,w35,w36]
private def r17 : List Nat := [w7,w9,w12,w16,w29,w36,w42]
private def r18 : List Nat := [w7,w9,w12,w19,w22,w29,w36]
private def r19 : List Nat := [w7,w9,w12,w22,w29,w36,w39]
private def r20 : List Nat := [w7,w9,w12,w22,w29,w36,w45]
private def r21 : List Nat := [w7,w9,w14,w16,w22,w29,w36]
private def r22 : List Nat := [w7,w9,w16,w22,w25,w29,w36]
private def r23 : List Nat := [w7,w9,w16,w22,w29,w36,w43]
private def r24 : List Nat := [w7,w12,w16,w22,w24,w29,w36]
private def r25 : List Nat := [w7,w12,w16,w22,w29,w36,w44]
private def r26 : List Nat := [w7,w12,w19,w22,w29,w36]
private def r27 : List Nat := [w9,w12,w16,w22,w29,w36,w37]
private def r28 : List Nat := [w9,w12,w16,w22,w29,w36,w46]
private def page0 : List (List Nat) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12]
private def page1 : List (List Nat) := [r13]
private def page2 : List (List Nat) := [r14]
private def page3 : List (List Nat) := [r15,r16,r17]
private def page4 : List (List Nat) := [r18,r19,r20,r21]
private def page5 : List (List Nat) := [r22,r23,r24,r25]
private def page6 : List (List Nat) := [r26]
private def page7 : List (List Nat) := [r27,r28]
private def ledger := (((page0 ++ page1) ++ (page2 ++ page3)) ++ ((page4 ++ page5) ++ (page6 ++ page7)))
private theorem witnessed : ∀ (j : Fin 40), ((pool j).sublists.filter (okRoot 9)).all (fun s => ledger.contains s) = true := by decide +kernel
private theorem done0 : page0.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done1 : page1.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done2 : page2.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done3 : page3.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done4 : page4.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done5 : page5.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done6 : page6.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem done7 : page7.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem checked : ledger.all (fun s => !nopt 9 s) = true := by simp only [ledger,List.all_append,done0,done1,done2,done3,done4,done5,done6,done7,Bool.and_self]
theorem impossible (c : Config) (E : Circuit) (fan : FanInTwo E) (sz : E.size ≤ 9) (rep : ∀ i j, E.eval (encoded c i j) = target i j) : False := by
  have roots : ((pool (pick c)).sublists.filter (okRoot 9)).all (fun s => !nopt 9 s) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have present := List.all_eq_true.mp (witnessed (pick c)) s hs
    exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp present)
  apply SecondaryTwin734.refuteMappedSamples 9 13 target (fun z => encoded c z.1 z.2) rows (pool (pick c))
    (by simpa only [List.length_map] using width) _ (pools_nd _) _ outcome roots E
    (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) sz rep
  · intro w hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    simp [encoded]
  · apply List.all_eq_true.mpr
    intro i hi
    let p : Fin 13 := ⟨i,List.mem_range.mp hi⟩
    have w := wordCorrect rows width base base_ok c p
    simpa only [← w] using covered c p
end FirstReaderCover734
namespace PairResidual734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def target (i j : Fin 6) : Bool := Nat.testBit 3759739297 (6*i.val+j.val)
def masked (i j : Fin 6) : List Bool := List.ofFn (fun p : Fin 12 =>
  if p.val=1 ∨ p.val=3 ∨ p.val=9 then false else (PEqualNP.Represents.oneEach i j).getD p.val false)
theorem floor (C : Circuit) (fan : FanInTwo C)
    (rep : ∀ (i j : Fin 6), i.val ≠ 2 → i.val ≠ 3 → j.val ≠ 4 → C.eval (masked i j) = target i j) :
    11 ≤ C.size := by
  by_contra! bad
  have given (i : Fin 4) (j : Fin 5) : C.eval (FirstReader734.query i j) = FirstReader734.target i j := by
    have e := rep (FirstReader734.rowPick i) (FirstReader734.colPick j) ((by decide +kernel : ∀ i, (FirstReader734.rowPick i).val ≠ 2) i) ((by decide +kernel : ∀ i, (FirstReader734.rowPick i).val ≠ 3) i) ((by decide +kernel : ∀ j, (FirstReader734.colPick j).val ≠ 4) j)
    exact e.trans ((by decide +kernel : ∀ i j, target (FirstReader734.rowPick i) (FirstReader734.colPick j) = FirstReader734.target i j) i j)
  rcases C with ⟨gs,o⟩
  cases gs with
  | nil =>
    have ho : 12 ≤ o := FirstReader734.terminalOutputHigh ⟨[],o⟩ given
    have h := given 0 0
    change (FirstReader734.query 0 0).getD o false = FirstReader734.target 0 0 at h
    have len : (FirstReader734.query 0 0).length=12 := by decide +kernel
    rw [List.getD_eq_default _ _ (by omega)] at h
    exact Bool.noConfusion h
  | cons g gs =>
    apply FirstReaderCover734.impossible (FirstReader734.config g) ⟨gs,o⟩
    · intro f hf
      exact fan f (List.mem_cons_of_mem g hf)
    · change gs.length ≤ 9
      change (g::gs).length < 11 at bad
      simp only [List.length_cons] at bad
      omega
    · exact FirstReader734.suffixReduction g gs o fan (by omega) given
end PairResidual734


namespace PNP124734Witness13

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.or, [4, 12]⟩,
      ⟨GateOp.or, [1, 14]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [5, 18]⟩,
      ⟨GateOp.and, [11, 16]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.and, [17, 19]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.or, [22, 23]⟩], 24⟩

theorem upper :
    ∃ C : Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) =>
        Nat.testBit 3759739297 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PNP124734Witness13




namespace TwinMinor12889
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 63
  goal := 0x7fffffffffffffff
  pivot := 0x8000000000000000
  full := 0x3fffffffffffffffffffffffffffffff
  negative := 0x3fffffffffffffff8000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth := (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 12889 (4*i.val+j.val))
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(2,1),(2,1),(2,1),(2,1),(2,1),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(2,1),(0,0),(3,0),(1,2),(3,0),(2,1),(1,2),(3,1),(1,0),(1,0),(1,2),(0,0),(0,0),(0,3),(3,1),(3,1),(3,0),(2,1),(1,0),(3,0),(0,0),(3,0),(0,0),(0,3),(1,0),(2,1),(3,1),(1,0),(3,0),(1,0),(0,3),(1,2),(0,0),(0,3),(0,1),(0,2),(2,0),(0,1),(0,2),(1,3),(2,3),(3,3),(1,1),(1,3),(2,0),(0,2),(1,1),(1,3),(2,2),(3,2),(0,1),(1,1),(2,0),(2,2),(2,3),(2,0),(3,2),(3,3),(0,1),(1,1),(3,2),(3,3),(2,2),(3,2),(2,2),(2,3),(3,3),(1,1),(3,3),(2,0),(2,0),(0,1),(0,2),(2,3),(3,3),(1,3),(3,2),(1,3),(2,3),(2,2),(1,3),(2,3),(0,2),(1,1),(1,3),(2,3),(1,1),(2,2),(0,2),(0,2),(3,2),(0,1),(3,3),(2,0),(0,1),(3,2),(2,2)]
private def x0 : Nat := 0xb250101011990152080e90000ff00
private def x1 : Nat := 0x2066dc2c448117048100400000000f8
private def x2 : Nat := 0x400000c00120202272fa362c0e00707
private def x3 : Nat := 0x90900110181888480c058143f1f0000
private def x4 : Nat := 0x96080300080840de81a0700400000ff
private def x5 : Nat := 0x1280028296604040028538129fe00000
private def x6 : Nat := 0x2414584c681e222200404004201f0000
private def x7 : Nat := 0x30f092203a246409100000890000f800
private def pins : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
private def roots := pins.sublists.filter (okRoot 8)
private theorem fromKids {s : List Nat} (hng : (s == [M60]) = false)
    (hc : (kidsL 7 s).all (fun c => !nopt 7 c) = true) : (!nopt 8 s) = true := by
  have hn : (kidsL 7 s).any (nopt 7) = false := by
    cases e : (kidsL 7 s).any (nopt 7) with
    | false => rfl
    | true =>
      obtain ⟨c,hm,hp⟩ := List.any_eq_true.mp e
      have no := List.all_eq_true.mp hc c hm
      simp [hp] at no
  change (!stepF 7 (nopt 7) s) = true
  rw [stepF_eq,hng,hn]
  rfl
private def s0 : List Nat := [x0,x1,x2,x3,x4,x5]
private theorem proof0 : (!nopt 8 s0) = true := by decide +kernel
private def s1 : List Nat := [x0,x1,x2,x3,x4,x6]
private theorem proof1 : (!nopt 8 s1) = true := by decide +kernel
private def s2 : List Nat := [x0,x1,x2,x3,x5,x6]
private theorem proof2 : (!nopt 8 s2) = true := by decide +kernel
private def s3 : List Nat := [x0,x1,x2,x4,x5,x7]
private theorem proof3 : (!nopt 8 s3) = true := by decide +kernel
private def s4 : List Nat := [x0,x1,x2,x4,x6,x7]
private theorem proof4 : (!nopt 8 s4) = true := by decide +kernel
private def s5 : List Nat := [x0,x1,x2,x5,x6,x7]
private theorem proof5 : (!nopt 8 s5) = true := by decide +kernel
private def s6 : List Nat := [x0,x1,x3,x4,x5,x7]
private theorem proof6 : (!nopt 8 s6) = true := by decide +kernel
private def s7 : List Nat := [x0,x1,x3,x4,x6,x7]
private theorem proof7 : (!nopt 8 s7) = true := by decide +kernel
private def s8 : List Nat := [x0,x1,x3,x5,x6,x7]
private theorem proof8 : (!nopt 8 s8) = true := by decide +kernel
private def s9 : List Nat := [x0,x2,x3,x4,x5,x7]
private theorem proof9 : (!nopt 8 s9) = true := by decide +kernel
private def s10 : List Nat := [x0,x2,x3,x4,x6,x7]
private theorem proof10 : (!nopt 8 s10) = true := by decide +kernel
private def s11 : List Nat := [x0,x2,x3,x5,x6,x7]
private theorem proof11 : (!nopt 8 s11) = true := by decide +kernel
private def s12 : List Nat := [x1,x2,x3,x4,x5,x6]
private theorem proof12 : (!nopt 8 s12) = true := by decide +kernel
private def s13 : List Nat := [x1,x2,x4,x5,x6,x7]
private theorem proof13 : (!nopt 8 s13) = true := by decide +kernel
private def s14 : List Nat := [x1,x3,x4,x5,x6,x7]
private theorem proof14 : (!nopt 8 s14) = true := by decide +kernel
private def s15 : List Nat := [x2,x3,x4,x5,x6,x7]
private theorem proof15 : (!nopt 8 s15) = true := by decide +kernel
private def s16 : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private theorem proof16 : (!nopt 8 s16) = true := by decide +kernel
private def s17 : List Nat := [x0,x1,x2,x3,x4,x5,x7]
private theorem proof17 : (!nopt 8 s17) = true := by decide +kernel
private def s18 : List Nat := [x0,x1,x2,x3,x4,x6,x7]
private theorem proof18 : (!nopt 8 s18) = true := by decide +kernel
private def s19 : List Nat := [x0,x1,x2,x3,x5,x6,x7]
private theorem proof19 : (!nopt 8 s19) = true := by decide +kernel
private def s20 : List Nat := [x0,x1,x2,x4,x5,x6,x7]
private theorem proof20 : (!nopt 8 s20) = true := by decide +kernel
private def s21 : List Nat := [x0,x1,x3,x4,x5,x6,x7]
private theorem proof21 : (!nopt 8 s21) = true := by decide +kernel
private def s22 : List Nat := [x0,x2,x3,x4,x5,x6,x7]
private theorem proof22 : (!nopt 8 s22) = true := by decide +kernel
private def s23 : List Nat := [x1,x2,x3,x4,x5,x6,x7]
private theorem proof23 : (!nopt 8 s23) = true := by decide +kernel
private def s24 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
private theorem proof24 : (!nopt 8 s24) = true := by decide +kernel
private def literalRoots : List (List Nat) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24]
private theorem addRoot {s : List Nat} {tail : List (List Nat)} (one : (!nopt 8 s) = true)
    (rest : tail.all (fun x => !nopt 8 x) = true) : (s :: tail).all (fun x => !nopt 8 x) = true := by
  change ((!nopt 8 s) && tail.all (fun x => !nopt 8 x)) = true
  rw [one,rest]
  rfl
private theorem coverage : roots.all (fun s => literalRoots.contains s) = true := by decide +kernel
private theorem rootsClosed : roots.all (fun s => !nopt 8 s) = true := by
  have checked : literalRoots.all (fun s => !nopt 8 s) = true := (addRoot proof0 (addRoot proof1 (addRoot proof2 (addRoot proof3 (addRoot proof4 (addRoot proof5 (addRoot proof6 (addRoot proof7 (addRoot proof8 (addRoot proof9 (addRoot proof10 (addRoot proof11 (addRoot proof12 (addRoot proof13 (addRoot proof14 (addRoot proof15 (addRoot proof16 (addRoot proof17 (addRoot proof18 (addRoot proof19 (addRoot proof20 (addRoot proof21 (addRoot proof22 (addRoot proof23 (addRoot proof24 rfl)))))))))))))))))))))))))
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp (List.all_eq_true.mp coverage s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 12889 (4*i.val+j.val)) C) : 9 ≤ C.size := by
  by_contra! bad
  apply refuteSamples 8 8 truth rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [oneRow,PEqualNP.Represents.oneEach]
end TwinMinor12889

namespace MinorQ873
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 36
  goal := 0xfffffffff
  pivot := 0x1000000000
  full := 0xffffffffffffffffff
  negative := 0xfffffffff000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 3) (j : Fin 4) := Nat.testBit 873 (4*i.val+j.val)
def sampleIn (z : Fin 3 × Fin 4) : List Bool := PEqualNP.Represents.oneEach z.1 z.2
private def rows : List (Fin 3 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3),(0,1),(0,2),(1,0),(1,3),(2,2),(2,3)]
private def pins : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private def roots := pins.sublists.filter (okRoot 7)
private def s0 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000]
private theorem v0 : (!nopt 7 s0) = true := by decide +kernel
private def s1 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0xa28a28a28000000fc0]
private theorem v1 : (!nopt 7 s1) = true := by decide +kernel
private def s2 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x492492492000fc0000,0xc30c30c30fff000000]
private theorem v2 : (!nopt 7 s2) = true := by decide +kernel
private def s3 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v3 : (!nopt 7 s3) = true := by decide +kernel
private def s4 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0]
private theorem v4 : (!nopt 7 s4) = true := by decide +kernel
private def s5 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v5 : (!nopt 7 s5) = true := by decide +kernel
private def s6 : List Nat := [0x41041041fc003f000,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xc30c30c30fff000000]
private theorem v6 : (!nopt 7 s6) = true := by decide +kernel
private def s7 : List Nat := [0x41041041fc003f000,0x10410410403f00003f,0x30c30c30c000fff000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v7 : (!nopt 7 s7) = true := by decide +kernel
private def s8 : List Nat := [0x41041041fc003f000,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v8 : (!nopt 7 s8) = true := by decide +kernel
private def s9 : List Nat := [0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0]
private theorem v9 : (!nopt 7 s9) = true := by decide +kernel
private def s10 : List Nat := [0xc30c30c3000000fff,0x10410410403f00003f,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v10 : (!nopt 7 s10) = true := by decide +kernel
private def s11 : List Nat := [0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v11 : (!nopt 7 s11) = true := by decide +kernel
private def s12 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0]
private theorem v12 : (!nopt 7 s12) = true := by decide +kernel
private def s13 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xc30c30c30fff000000]
private theorem v13 : (!nopt 7 s13) = true := by decide +kernel
private def s14 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v14 : (!nopt 7 s14) = true := by decide +kernel
private def s15 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v15 : (!nopt 7 s15) = true := by decide +kernel
private def s16 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v16 : (!nopt 7 s16) = true := by decide +kernel
private def s17 : List Nat := [0x41041041fc003f000,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v17 : (!nopt 7 s17) = true := by decide +kernel
private def s18 : List Nat := [0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v18 : (!nopt 7 s18) = true := by decide +kernel
private def s19 : List Nat := [0x41041041fc003f000,0xc30c30c3000000fff,0x10410410403f00003f,0x30c30c30c000fff000,0x492492492000fc0000,0xa28a28a28000000fc0,0xc30c30c30fff000000]
private theorem v19 : (!nopt 7 s19) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 7 s) = true := by
  let L : List (List Nat) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19]
  have verified : L.all (fun s => !nopt 7 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 8 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 7 7 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end MinorQ873

namespace MaskedQ14441
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 63
  goal := 0x7fffffffffffffff
  pivot := 0x8000000000000000
  full := 0x3fffffffffffffffffffffffffffffff
  negative := 0x3fffffffffffffff8000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 4) := Nat.testBit 14441 (4*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 8 => if p.val = 2 ∨ p.val = 6 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1),(2,2),(3,2),(3,3)]
private def pins : List Nat := [0x6030180c060301800000000003ffff,0x180c06030180c060000000ffffc0000,0x28140a05028140a003fe000000001ff,0x422110884422110ffc0000007fc0000,0x211088442211088400001ff00003fe00,0x30180c06030180c07fffe00000000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x6030180c060301800000000003ffff,0x180c06030180c060000000ffffc0000,0x28140a05028140a003fe000000001ff,0x422110884422110ffc0000007fc0000,0x211088442211088400001ff00003fe00,0x30180c06030180c07fffe00000000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end MaskedQ14441

namespace TwinMinor14441
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem offAgreement (C : Circuit) (X Y : List Bool) (n a b : Nat) (la : a<n) (lb : b<n)
    (xlen : X.length = n) (ylen : Y.length = n) (high : n ≤ C.output)
    (na : ¬readPin C a) (nb : ¬readPin C b)
    (outside : ∀ u, u<n → u≠a → u≠b → X.getD u false = Y.getD u false) : C.eval X = C.eval Y := by
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs := fun hm => na ⟨g,hg,hm⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs := fun hm => nb ⟨g,hg,hm⟩
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < n
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : n+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=n+k := ⟨u-n,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < n+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  exact wires C.output (by omega) (by omega)

private theorem highOutput {n m : Nat} (T : Fin n → Fin m → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (n+m), ∃ x y, (oneEach x y).getD v.val false ≠ T x y) : n+m ≤ C.output := by
  by_contra! small
  obtain ⟨x,y,hy⟩ := discr ⟨C.output,small⟩
  apply hy
  have hv := rep x y
  change val C (oneEach x y) C.output = T x y at hv
  rw [val_input (by simp [oneEach] : (oneEach x y).length = n+m) small] at hv
  exact hv
private theorem faceOff {h w n m : Nat} (U : Fin h → Fin w → Bool)
    (Y : Fin h → Fin w → Fin m → Bool) (C : Circuit) (fan : FanInTwo C)
    (a : Fin n) (src : Fin n → Option (Fin m)) (fa : src a = none)
    (rep : ∀ i j, C.eval (List.ofFn (DeleteInput.pull src (Y i j))) = U i j)
    (zero : ∃ i j, U i j = false) (sz : C.size ≤ 8)
    (floor : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (List.ofFn (Y i j)) = U i j) → 8 ≤ D.size) :
    ¬readPin C a.val := by
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin n, z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,h0⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨Y i j,(rep i j).trans h0⟩
  have repr (x : Fin h) (y : Fin w) : D.eval (List.ofFn (Y x y)) = U x y := by
    change circuitFun m D (Y x y) = U x y
    rw [eqv]
    exact rep x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)
private theorem off2 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 4 14441) C) (sz : C.size ≤ 8) : ¬ readPin C 2 := by
  let src : Fin 8 → Option (Fin 7) := ![some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]
  let rs : Fin 3 → Fin 4 := ![0,1,3]
  let cs : Fin 4 → Fin 4 := ![0,1,2,3]
  refine faceOff (@smallT 3 4 873) cell C fan (2 : Fin 8) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have eq : ∀ (i : Fin 3) (j : Fin 4), List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rs i) (cs j) := by decide +kernel
    rw [eq]
    exact (rep _ _).trans ((by decide +kernel : ∀ (i : Fin 3) (j : Fin 4), @smallT 4 4 14441 (rs i) (cs j) = @smallT 3 4 873 i j) i j)
  · intro E hf hr
    apply MinorQ873.lower E hf
    intro i j
    simpa only [MinorQ873.sampleIn,MinorQ873.truth,smallT,cell_toList] using hr i j
private theorem off6 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 4 14441) C) (sz : C.size ≤ 8) : ¬ readPin C 6 := by
  let src : Fin 8 → Option (Fin 7) := ![some 3,some 5,some 6,some 4,some 2,some 1,none,some 0]
  let rs : Fin 4 → Fin 4 := ![0,3,1,2]
  let cs : Fin 3 → Fin 4 := ![3,1,0]
  refine faceOff (@smallT 3 4 873) cell C fan (6 : Fin 8) src (by decide +kernel) ?_ (by decide +kernel) sz ?_
  · intro i j
    have eq : ∀ (i : Fin 3) (j : Fin 4), List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rs j) (cs i) := by decide +kernel
    rw [eq]
    exact (rep _ _).trans ((by decide +kernel : ∀ (i : Fin 3) (j : Fin 4), @smallT 4 4 14441 (rs j) (cs i) = @smallT 3 4 873 i j) i j)
  · intro E hf hr
    apply MinorQ873.lower E hf
    intro i j
    simpa only [MinorQ873.sampleIn,MinorQ873.truth,smallT,cell_toList] using hr i j
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 4 14441) C) : 9 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 8 := by omega
  have na := off2 C fan rep sz
  have nb := off6 C fan rep sz
  have hi := highOutput (@smallT 4 4 14441) C rep (by decide +kernel)
  have good (i j : Fin 4) : C.eval (MaskedQ14441.sampleIn (i,j)) = MaskedQ14441.truth i j := by
    have he := offAgreement C (oneEach i j) (MaskedQ14441.sampleIn (i,j)) 8 2 6 (by decide) (by decide)
      (by simp [oneEach]) (by simp [MaskedQ14441.sampleIn]) hi na nb (by
        intro u hu ha hb
        exact (by decide +kernel : ∀ (i j : Fin 4) (v : Fin 8), v.val ≠ 2 → v.val ≠ 6 →
          (oneEach i j).getD v.val false = (MaskedQ14441.sampleIn (i,j)).getD v.val false) i j ⟨u,hu⟩ ha hb)
    exact he.symm.trans (rep i j)
  have h := MaskedQ14441.lower C fan good
  omega
end TwinMinor14441

namespace QuickFloor601
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 35
  goal := 0x7ffffffff
  pivot := 0x800000000
  full := 0x3fffffffffffffffff
  negative := 0x3ffffffff800000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 3) (j : Fin 4) := Nat.testBit 601 (4*i.val+j.val)
def sampleIn (z : Fin 3 × Fin 4) : List Bool := List.ofFn fun p : Fin 7 => if p.val = 2 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 3 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(2,3),(0,1),(0,2),(1,1),(1,3),(2,0),(2,2),(2,3)]
private def pins : List Nat := [0x183060c1800003fff,0x2850a142ff0000000,0x60c1830600fffc000,0x810204080001fc07f,0x11224489100fe00000,0x244891224000003f80]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x183060c1800003fff,0x2850a142ff0000000,0x60c1830600fffc000,0x810204080001fc07f,0x11224489100fe00000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private def s1 : List Nat := [0x183060c1800003fff,0x2850a142ff0000000,0x60c1830600fffc000,0x810204080001fc07f,0x244891224000003f80]
private theorem v1 : (!nopt 8 s1) = true := by decide +kernel
private def s2 : List Nat := [0x183060c1800003fff,0x2850a142ff0000000,0x60c1830600fffc000,0x11224489100fe00000,0x244891224000003f80]
private theorem v2 : (!nopt 8 s2) = true := by decide +kernel
private def s3 : List Nat := [0x183060c1800003fff,0x60c1830600fffc000,0x810204080001fc07f,0x11224489100fe00000,0x244891224000003f80]
private theorem v3 : (!nopt 8 s3) = true := by decide +kernel
private def s4 : List Nat := [0x183060c1800003fff,0x2850a142ff0000000,0x60c1830600fffc000,0x810204080001fc07f,0x11224489100fe00000,0x244891224000003f80]
private theorem v4 : (!nopt 8 s4) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0,s1,s2,s3,s4]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,v1,v2,v3,v4,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 7 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end QuickFloor601

namespace QuickFloor789
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 35
  goal := 0x7ffffffff
  pivot := 0x800000000
  full := 0x3fffffffffffffffff
  negative := 0x3ffffffff800000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 3) := Nat.testBit 789 (3*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 3) : List Bool := List.ofFn fun p : Fin 7 => if p.val = 1 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 4 × Fin 3) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(0,1),(1,0),(1,2),(2,0),(2,1),(3,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,1),(3,2)]
private def pins : List Nat := [0x8102040800003fff,0x50a142857f000007f,0xc183060c00fe00000,0x18b162c588001fc000,0x22448912200fe03f80,0x3060c18307f0000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x8102040800003fff,0x50a142857f000007f,0xc183060c00fe00000,0x18b162c588001fc000,0x3060c18307f0000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private def s1 : List Nat := [0x8102040800003fff,0x50a142857f000007f,0xc183060c00fe00000,0x22448912200fe03f80,0x3060c18307f0000000]
private theorem v1 : (!nopt 8 s1) = true := by decide +kernel
private def s2 : List Nat := [0x8102040800003fff,0xc183060c00fe00000,0x18b162c588001fc000,0x22448912200fe03f80,0x3060c18307f0000000]
private theorem v2 : (!nopt 8 s2) = true := by decide +kernel
private def s3 : List Nat := [0x8102040800003fff,0x50a142857f000007f,0xc183060c00fe00000,0x18b162c588001fc000,0x22448912200fe03f80,0x3060c18307f0000000]
private theorem v3 : (!nopt 8 s3) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0,s1,s2,s3]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,v1,v2,v3,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 7 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end QuickFloor789

namespace QuickFloor1813
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 36
  goal := 0xfffffffff
  pivot := 0x1000000000
  full := 0xffffffffffffffffff
  negative := 0xfffffffff000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 3) := Nat.testBit 1813 (3*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 3) : List Bool := List.ofFn fun p : Fin 7 => if p.val = 1 ∨ p.val = 5 then false else (PEqualNP.Represents.oneEach z.1 z.2).getD p.val false
private def rows : List (Fin 4 × Fin 3) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2),(0,1),(1,0),(1,2),(2,0),(2,1),(3,2)]
private def pins : List Nat := [0x41041041000000fff,0x28a28a28a03f00003f,0x618618618000fc0000,0x820820820fff000000,0x924924924000fc0fc0]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x41041041000000fff,0x28a28a28a03f00003f,0x618618618000fc0000,0x820820820fff000000,0x924924924000fc0fc0]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 7 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end QuickFloor1813

namespace QuickFloor13849
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 63
  goal := 0x7fffffffffffffff
  pivot := 0x8000000000000000
  full := 0x3fffffffffffffffffffffffffffffff
  negative := 0x3fffffffffffffff8000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 4) := Nat.testBit 13849 (4*i.val+j.val)
def sampleIn (z : Fin 4 × Fin 4) : List Bool := PEqualNP.Represents.oneEach z.1 z.2
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,3),(3,2),(3,3)]
private def pins : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private def roots := pins.sublists.filter (okRoot 8)
private def s0 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000]
private theorem v0 : (!nopt 8 s0) = true := by decide +kernel
private def s1 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x2a150a8542a150a8000000000003fe00]
private theorem v1 : (!nopt 8 s1) = true := by decide +kernel
private def s2 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0x1148a45229148a4500001ff000000000,0x30180c06030180c07fffe00000000000]
private theorem v2 : (!nopt 8 s2) = true := by decide +kernel
private def s3 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v3 : (!nopt 8 s3) = true := by decide +kernel
private def s4 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00]
private theorem v4 : (!nopt 8 s4) = true := by decide +kernel
private def s5 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v5 : (!nopt 8 s5) = true := by decide +kernel
private def s6 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x30180c06030180c07fffe00000000000]
private theorem v6 : (!nopt 8 s6) = true := by decide +kernel
private def s7 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v7 : (!nopt 8 s7) = true := by decide +kernel
private def s8 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v8 : (!nopt 8 s8) = true := by decide +kernel
private def s9 : List Nat := [0x6030180c060301800000000003ffff,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00]
private theorem v9 : (!nopt 8 s9) = true := by decide +kernel
private def s10 : List Nat := [0x6030180c060301800000000003ffff,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v10 : (!nopt 8 s10) = true := by decide +kernel
private def s11 : List Nat := [0x6030180c060301800000000003ffff,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v11 : (!nopt 8 s11) = true := by decide +kernel
private def s12 : List Nat := [0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x30180c06030180c07fffe00000000000]
private theorem v12 : (!nopt 8 s12) = true := by decide +kernel
private def s13 : List Nat := [0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v13 : (!nopt 8 s13) = true := by decide +kernel
private def s14 : List Nat := [0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v14 : (!nopt 8 s14) = true := by decide +kernel
private def s15 : List Nat := [0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v15 : (!nopt 8 s15) = true := by decide +kernel
private def s16 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00]
private theorem v16 : (!nopt 8 s16) = true := by decide +kernel
private def s17 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x30180c06030180c07fffe00000000000]
private theorem v17 : (!nopt 8 s17) = true := by decide +kernel
private def s18 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v18 : (!nopt 8 s18) = true := by decide +kernel
private def s19 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v19 : (!nopt 8 s19) = true := by decide +kernel
private def s20 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v20 : (!nopt 8 s20) = true := by decide +kernel
private def s21 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v21 : (!nopt 8 s21) = true := by decide +kernel
private def s22 : List Nat := [0x6030180c060301800000000003ffff,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v22 : (!nopt 8 s22) = true := by decide +kernel
private def s23 : List Nat := [0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v23 : (!nopt 8 s23) = true := by decide +kernel
private def s24 : List Nat := [0x6030180c060301800000000003ffff,0xa05028140a0502ffc0000ff8000000,0x381c0e070381c0e0000000007fc0000,0x402010080402010003fe00007fc01ff,0xc06030180c0603000001ffff8000000,0x1148a45229148a4500001ff000000000,0x2a150a8542a150a8000000000003fe00,0x30180c06030180c07fffe00000000000]
private theorem v24 : (!nopt 8 s24) = true := by decide +kernel
private theorem allRoots : roots.all (fun s => !nopt 8 s) = true := by
  let L : List (List Nat) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24]
  have verified : L.all (fun s => !nopt 8 s) = true := by simp only [L,List.all_cons,List.all_nil,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,Bool.and_self]
  have covers : roots.all (fun s => L.contains s) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp verified s (List.contains_iff_mem.mp (List.all_eq_true.mp covers s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 9 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 8 8 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) allRoots C (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega) rep
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  simp [sampleIn,PEqualNP.Represents.oneEach]
end QuickFloor13849

namespace QuickRow734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction Masked734
open L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem mustRead {nr nc : Nat} (T : Fin nr → Fin nc → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (nr+nc), ∃ x y, (oneEach x y).getD v.val false ≠ T x y)
    (a b : Nat) (la : a < nr+nc) (lb : b < nr+nc) (i i' : Fin nr) (j j' : Fin nc)
    (different : T i j ≠ T i' j') (outside : ∀ u : Nat, u < nr+nc → u ≠ a → u ≠ b →
      (oneEach i j).getD u false = (oneEach i' j').getD u false) : readPin C a ∨ readPin C b := by
  classical
  by_contra! absent
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs :=
    fun h => absent.1 ⟨g,hg,h⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs :=
    fun h => absent.2 ⟨g,hg,h⟩
  let X := oneEach i j
  let Y := oneEach i' j'
  have xlen : X.length = (nr+nc) := by simp [X,oneEach]
  have ylen : Y.length = (nr+nc) := by simp [Y,oneEach]
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < (nr+nc)
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : (nr+nc)+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=(nr+nc)+k := ⟨u-(nr+nc),by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < (nr+nc)+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  have notRaw : ¬ C.output < (nr+nc) := by
    intro h
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = T x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = (nr+nc)) h] at hv
    exact hv
  have eq := wires C.output (by omega) (by omega)
  exact different ((rep i j).symm.trans (eq.trans (rep i' j')))


private theorem noReaderSmall {h w m n : Nat} (T : Fin h → Fin w → Bool) (U : Fin m → Fin n → Bool)
    (a : Fin (h+w)) (src : Fin (h+w) → Option (Fin (m+n))) (fa : src a = none)
    (rows : Fin m → Fin h) (cols : Fin n → Fin w)
    (inputs : ∀ i j, List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i) (cols j))
    (eqtab : ∀ i j, T (rows i) (cols j) = U i j) (zero : ∃ i j, U i j = false)
    (floor : ∀ D : Circuit, FanInTwo D → Represents U D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents T C) (sz : C.size ≤ 9) : ¬readPin C a.val := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun (h+w) C (DeleteInput.pull src (cell i j)) = U i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin (h+w), z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,hz⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨cell i j,(restrict i j).trans hz⟩
  have repr : Represents U D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)


private theorem off229977_2 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 12889) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 229977) C) (sz : C.size ≤ 9) : ¬ readPin C 2 := by
  let src : Fin 9 → Option (Fin 8) := ![some 3,some 0,none,some 2,some 1,some 4,some 6,some 7,some 5]
  let rs : Fin 4 → Fin 5 := ![1,4,3,0]
  let cs : Fin 4 → Fin 4 := ![0,3,1,2]
  apply noReaderSmall (@smallT 5 4 229977) (@smallT 4 4 12889) 2 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem off229977_3 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 12889) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 229977) C) (sz : C.size ≤ 9) : ¬ readPin C 3 := by
  let src : Fin 9 → Option (Fin 8) := ![some 0,some 1,some 2,none,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,1,2,4]
  let cs : Fin 4 → Fin 4 := ![0,1,2,3]
  apply noReaderSmall (@smallT 5 4 229977) (@smallT 4 4 12889) 3 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem floor229977 (f12889 : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 12889) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 229977) C) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have r := mustRead (@smallT 5 4 229977) C rep (by decide +kernel) 2 3 (by decide) (by decide)
    2 3 1 1 (by decide +kernel) (by
      intro u hu ha hb
      exact (by decide +kernel : ∀ v : Fin 9, v.val ≠ 2 → v.val ≠ 3 →
        (oneEach (2 : Fin 5) (1 : Fin 4)).getD v.val false = (oneEach (3 : Fin 5) (1 : Fin 4)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact r.elim (off229977_2 f12889 C fan rep sz) (off229977_3 f12889 C fan rep sz)
private theorem off230937_1 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 14441) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 230937) C) (sz : C.size ≤ 9) : ¬ readPin C 1 := by
  let src : Fin 9 → Option (Fin 8) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,2,3,4]
  let cs : Fin 4 → Fin 4 := ![0,1,2,3]
  apply noReaderSmall (@smallT 5 4 230937) (@smallT 4 4 14441) 1 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem off230937_3 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 13849) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 230937) C) (sz : C.size ≤ 9) : ¬ readPin C 3 := by
  let src : Fin 9 → Option (Fin 8) := ![some 0,some 1,some 2,none,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,1,2,4]
  let cs : Fin 4 → Fin 4 := ![0,1,2,3]
  apply noReaderSmall (@smallT 5 4 230937) (@smallT 4 4 13849) 3 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem floor230937 (f13849 : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 13849) D → 9 ≤ D.size) (f14441 : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 14441) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 230937) C) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have r := mustRead (@smallT 5 4 230937) C rep (by decide +kernel) 1 3 (by decide) (by decide)
    1 3 0 0 (by decide +kernel) (by
      intro u hu ha hb
      exact (by decide +kernel : ∀ v : Fin 9, v.val ≠ 1 → v.val ≠ 3 →
        (oneEach (1 : Fin 5) (0 : Fin 4)).getD v.val false = (oneEach (3 : Fin 5) (0 : Fin 4)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact r.elim (off230937_1 f14441 C fan rep sz) (off230937_3 f13849 C fan rep sz)
end QuickRow734

namespace QuickTwin734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction Masked734
open L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem offAgreement (C : Circuit) (X Y : List Bool) (n a b : Nat) (la : a<n) (lb : b<n)
    (xlen : X.length = n) (ylen : Y.length = n) (high : n ≤ C.output)
    (na : ¬readPin C a) (nb : ¬readPin C b)
    (outside : ∀ u, u<n → u≠a → u≠b → X.getD u false = Y.getD u false) : C.eval X = C.eval Y := by
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs := fun hm => na ⟨g,hg,hm⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs := fun hm => nb ⟨g,hg,hm⟩
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < n
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : n+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=n+k := ⟨u-n,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < n+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  exact wires C.output (by omega) (by omega)


private theorem highMapped {r c n : Nat} (T : Fin r → Fin c → Bool) (X : Fin r × Fin c → List Bool)
    (C : Circuit) (rep : ∀ i j, C.eval (X (i,j)) = T i j)
    (len : ∀ i j, (X (i,j)).length = n)
    (discr : ∀ p : Fin n, ∃ i j, (X (i,j)).getD p.val false ≠ T i j) : n ≤ C.output := by
  by_contra! small
  obtain ⟨i,j,hd⟩ := discr ⟨C.output,small⟩
  apply hd
  have e := rep i j
  change val C (X (i,j)) C.output = T i j at e
  rw [val_input (len i j) small] at e
  exact e

private theorem faceOff {h w n m : Nat} (U : Fin h → Fin w → Bool)
    (Y : Fin h → Fin w → Fin m → Bool) (C : Circuit) (fan : FanInTwo C)
    (a : Fin n) (src : Fin n → Option (Fin m)) (fa : src a = none)
    (rep : ∀ i j, C.eval (List.ofFn (DeleteInput.pull src (Y i j))) = U i j)
    (zero : ∃ i j, U i j = false) (sz : C.size ≤ 9)
    (floor : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (List.ofFn (Y i j)) = U i j) → 9 ≤ D.size) :
    ¬readPin C a.val := by
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin n, z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,h0⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨Y i j,(rep i j).trans h0⟩
  have repr (x : Fin h) (y : Fin w) : D.eval (List.ofFn (Y x y)) = U x y := by
    change circuitFun m D (Y x y) = U x y
    rw [eqv]
    exact rep x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)
end QuickTwin734
namespace TwinResidual206121
def truth := (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 12889 (4*i.val+j.val))
def lift : Fin 4 → Fin 5 := ![0,2,3,4]
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 9 =>
  if p.val = 1 ∨ p.val = 3 then false else (PEqualNP.Represents.oneEach (lift z.1) z.2).getD p.val false
end TwinResidual206121
namespace QuickTwin734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
theorem lower206121 (lo601 : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (QuickFloor601.sampleIn (i,j)) = QuickFloor601.truth i j) → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (TwinResidual206121.sampleIn (i,j)) = TwinResidual206121.truth i j) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have hi := highMapped (n:=9) TwinResidual206121.truth TwinResidual206121.sampleIn C rep (by decide +kernel) (by decide +kernel)
  let s601 : Fin 9 → Option (Fin 7) := ![some 0,none,some 1,none,none,some 3,some 4,some 5,some 6]
  let r601 : Fin 3 → Fin 4 := ![0,1,2]
  let c601 : Fin 4 → Fin 4 := ![0,1,2,3]
  let Y601 := fun (i : Fin 3) (j : Fin 4) (v : Fin 7) => (QuickFloor601.sampleIn (i,j)).getD v.val false
  have off4 : ¬readPin C 4 := by
    refine faceOff QuickFloor601.truth Y601 C fan (4 : Fin 9) s601 (by decide +kernel) ?_ (by decide +kernel) sz ?_
    · intro i j
      have he : ∀ i j, List.ofFn (DeleteInput.pull s601 (Y601 i j)) = TwinResidual206121.sampleIn (r601 i,c601 j) := by decide +kernel
      rw [he]
      exact (rep _ _).trans ((by decide +kernel : ∀ i j, TwinResidual206121.truth (r601 i) (c601 j) = QuickFloor601.truth i j) i j)
    · intro D hd hr
      apply lo601 D hd
      intro i j
      have he : ∀ i j, List.ofFn (Y601 i j) = QuickFloor601.sampleIn (i,j) := by decide +kernel
      simpa only [he] using hr i j
  have e := offAgreement C (TwinResidual206121.sampleIn (3,0)) (TwinResidual206121.sampleIn (2,0)) 9 4 4 (by decide) (by decide) (by decide) (by decide) hi off4 off4 (by
    intro u hu ha hb
    exact (by decide +kernel : ∀ v : Fin 9, v.val ≠ 4 → v.val ≠ 4 →
      (TwinResidual206121.sampleIn (3,0)).getD v.val false = (TwinResidual206121.sampleIn (2,0)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact (by decide +kernel : TwinResidual206121.truth 3 0 ≠ TwinResidual206121.truth 2 0) ((rep 3 0).symm.trans (e.trans (rep 2 0)))
end QuickTwin734
namespace TwinResidual231017
def truth := (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 14441 (4*i.val+j.val))
def lift : Fin 4 → Fin 5 := ![0,2,3,4]
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 9 =>
  if p.val = 1 ∨ p.val = 2 then false else (PEqualNP.Represents.oneEach (lift z.1) z.2).getD p.val false
end TwinResidual231017
namespace QuickTwin734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
theorem lower231017 (lo789 : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (QuickFloor789.sampleIn (i,j)) = QuickFloor789.truth i j) → 9 ≤ D.size) (lo1813 : ∀ D : Circuit, FanInTwo D → (∀ i j, D.eval (QuickFloor1813.sampleIn (i,j)) = QuickFloor1813.truth i j) → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (TwinResidual231017.sampleIn (i,j)) = TwinResidual231017.truth i j) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have hi := highMapped (n:=9) TwinResidual231017.truth TwinResidual231017.sampleIn C rep (by decide +kernel) (by decide +kernel)
  let s789 : Fin 9 → Option (Fin 7) := ![some 0,none,none,some 2,some 3,some 4,none,some 5,some 6]
  let r789 : Fin 4 → Fin 4 := ![0,1,2,3]
  let c789 : Fin 3 → Fin 4 := ![0,2,3]
  let Y789 := fun (i : Fin 4) (j : Fin 3) (v : Fin 7) => (QuickFloor789.sampleIn (i,j)).getD v.val false
  have off6 : ¬readPin C 6 := by
    refine faceOff QuickFloor789.truth Y789 C fan (6 : Fin 9) s789 (by decide +kernel) ?_ (by decide +kernel) sz ?_
    · intro i j
      have he : ∀ i j, List.ofFn (DeleteInput.pull s789 (Y789 i j)) = TwinResidual231017.sampleIn (r789 i,c789 j) := by decide +kernel
      rw [he]
      exact (rep _ _).trans ((by decide +kernel : ∀ i j, TwinResidual231017.truth (r789 i) (c789 j) = QuickFloor789.truth i j) i j)
    · intro D hd hr
      apply lo789 D hd
      intro i j
      have he : ∀ i j, List.ofFn (Y789 i j) = QuickFloor789.sampleIn (i,j) := by decide +kernel
      simpa only [he] using hr i j
  let s1813 : Fin 9 → Option (Fin 7) := ![some 0,none,none,some 2,some 3,some 4,none,none,some 6]
  let r1813 : Fin 4 → Fin 4 := ![0,1,2,3]
  let c1813 : Fin 3 → Fin 4 := ![0,1,3]
  let Y1813 := fun (i : Fin 4) (j : Fin 3) (v : Fin 7) => (QuickFloor1813.sampleIn (i,j)).getD v.val false
  have off7 : ¬readPin C 7 := by
    refine faceOff QuickFloor1813.truth Y1813 C fan (7 : Fin 9) s1813 (by decide +kernel) ?_ (by decide +kernel) sz ?_
    · intro i j
      have he := offAgreement C (List.ofFn (DeleteInput.pull s1813 (Y1813 i j))) (TwinResidual231017.sampleIn (r1813 i,c1813 j)) 9 6 6 (by decide) (by decide) (by simp) (by simp [TwinResidual231017.sampleIn]) hi off6 off6 (by
        intro v hv ha hb
        exact (by decide +kernel : ∀ i j (u : Fin 9), u.val ≠ 6 →
          (List.ofFn (DeleteInput.pull s1813 (Y1813 i j))).getD u.val false = (TwinResidual231017.sampleIn (r1813 i,c1813 j)).getD u.val false) i j ⟨v,hv⟩ ha)
      rw [he]
      exact (rep _ _).trans ((by decide +kernel : ∀ i j, TwinResidual231017.truth (r1813 i) (c1813 j) = QuickFloor1813.truth i j) i j)
    · intro D hd hr
      apply lo1813 D hd
      intro i j
      have he : ∀ i j, List.ofFn (Y1813 i j) = QuickFloor1813.sampleIn (i,j) := by decide +kernel
      simpa only [he] using hr i j
  have e := offAgreement C (TwinResidual231017.sampleIn (3,1)) (TwinResidual231017.sampleIn (3,2)) 9 6 7 (by decide) (by decide) (by decide) (by decide) hi off6 off7 (by
    intro u hu ha hb
    exact (by decide +kernel : ∀ v : Fin 9, v.val ≠ 6 → v.val ≠ 7 →
      (TwinResidual231017.sampleIn (3,1)).getD v.val false = (TwinResidual231017.sampleIn (3,2)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact (by decide +kernel : TwinResidual231017.truth 3 1 ≠ TwinResidual231017.truth 3 2) ((rep 3 1).symm.trans (e.trans (rep 3 2)))
end QuickTwin734

namespace SecondaryTwin734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction Masked734
open L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
private theorem noReaderSmall {h w m n : Nat} (T : Fin h → Fin w → Bool) (U : Fin m → Fin n → Bool)
    (a : Fin (h+w)) (src : Fin (h+w) → Option (Fin (m+n))) (fa : src a = none)
    (rows : Fin m → Fin h) (cols : Fin n → Fin w)
    (inputs : ∀ i j, List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i) (cols j))
    (eqtab : ∀ i j, T (rows i) (cols j) = U i j) (zero : ∃ i j, U i j = false)
    (floor : ∀ D : Circuit, FanInTwo D → Represents U D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents T C) (sz : C.size ≤ 9) : ¬readPin C a.val := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun (h+w) C (DeleteInput.pull src (cell i j)) = U i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin (h+w), z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,hz⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨cell i j,(restrict i j).trans hz⟩
  have repr : Represents U D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)

private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem offAgreement (C : Circuit) (X Y : List Bool) (n a b : Nat) (la : a<n) (lb : b<n)
    (xlen : X.length = n) (ylen : Y.length = n) (high : n ≤ C.output)
    (na : ¬readPin C a) (nb : ¬readPin C b)
    (outside : ∀ u, u<n → u≠a → u≠b → X.getD u false = Y.getD u false) : C.eval X = C.eval Y := by
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs := fun hm => na ⟨g,hg,hm⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs := fun hm => nb ⟨g,hg,hm⟩
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < n
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : n+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=n+k := ⟨u-n,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < n+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  exact wires C.output (by omega) (by omega)

private theorem highOutput {n m : Nat} (T : Fin n → Fin m → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (n+m), ∃ x y, (oneEach x y).getD v.val false ≠ T x y) : n+m ≤ C.output := by
  by_contra! small
  obtain ⟨x,y,hy⟩ := discr ⟨C.output,small⟩
  apply hy
  have hv := rep x y
  change val C (oneEach x y) C.output = T x y at hv
  rw [val_input (by simp [oneEach] : (oneEach x y).length = n+m) small] at hv
  exact hv
private theorem unavailable206121_1 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 206121) C) (sz : C.size ≤ 9) : ¬readPin C 1 := by
  let src : Fin (5+4) → Option (Fin (4+4)) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,2,3,4]
  apply noReaderSmall (@smallT 5 4 206121) (@smallT 4 4 12889) 1 src (by decide +kernel) rs id _ _ _ TwinMinor12889.lower C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem unavailable206121_3 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 206121) C) (sz : C.size ≤ 9) : ¬readPin C 3 := by
  let src : Fin (5+4) → Option (Fin (4+4)) := ![some 0,some 2,some 1,none,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,2,1,4]
  apply noReaderSmall (@smallT 5 4 206121) (@smallT 4 4 12889) 3 src (by decide +kernel) rs id _ _ _ TwinMinor12889.lower C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem floor206121 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 206121) C) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have na := unavailable206121_1 C fan rep sz
  have nb := unavailable206121_3 C fan rep sz
  have ho := highOutput (@smallT 5 4 206121) C rep (by decide +kernel)
  have good (i j : Fin 4) : C.eval (TwinResidual206121.sampleIn (i,j)) = TwinResidual206121.truth i j := by
    have eq := offAgreement C (oneEach (TwinResidual206121.lift i) j) (TwinResidual206121.sampleIn (i,j)) 9 1 3
      (by decide) (by decide) (by simp [oneEach]) (by simp [TwinResidual206121.sampleIn]) ho na nb (by
        intro u hu h1 h2
        exact (by decide +kernel : ∀ i j (v : Fin 9), v.val ≠ 1 → v.val ≠ 3 →
          (oneEach (TwinResidual206121.lift i) j).getD v.val false = (TwinResidual206121.sampleIn (i,j)).getD v.val false) i j ⟨u,hu⟩ h1 h2)
    exact eq.symm.trans ((rep _ _).trans ((by decide +kernel : ∀ i j, smallT 206121 (TwinResidual206121.lift i) j = TwinResidual206121.truth i j) i j))
  have h := QuickTwin734.lower206121 QuickFloor601.lower C fan good
  omega
private theorem unavailable231017_1 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 231017) C) (sz : C.size ≤ 9) : ¬readPin C 1 := by
  let src : Fin (5+4) → Option (Fin (4+4)) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,2,3,4]
  apply noReaderSmall (@smallT 5 4 231017) (@smallT 4 4 14441) 1 src (by decide +kernel) rs id _ _ _ TwinMinor14441.lower C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem unavailable231017_2 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 231017) C) (sz : C.size ≤ 9) : ¬readPin C 2 := by
  let src : Fin (5+4) → Option (Fin (4+4)) := ![some 0,some 1,none,some 2,some 3,some 4,some 5,some 6,some 7]
  let rs : Fin 4 → Fin 5 := ![0,1,3,4]
  apply noReaderSmall (@smallT 5 4 231017) (@smallT 4 4 14441) 2 src (by decide +kernel) rs id _ _ _ TwinMinor14441.lower C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem floor231017 (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 4 231017) C) : 10 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 9 := by omega
  have na := unavailable231017_1 C fan rep sz
  have nb := unavailable231017_2 C fan rep sz
  have ho := highOutput (@smallT 5 4 231017) C rep (by decide +kernel)
  have good (i j : Fin 4) : C.eval (TwinResidual231017.sampleIn (i,j)) = TwinResidual231017.truth i j := by
    have eq := offAgreement C (oneEach (TwinResidual231017.lift i) j) (TwinResidual231017.sampleIn (i,j)) 9 1 2
      (by decide) (by decide) (by simp [oneEach]) (by simp [TwinResidual231017.sampleIn]) ho na nb (by
        intro u hu h1 h2
        exact (by decide +kernel : ∀ i j (v : Fin 9), v.val ≠ 1 → v.val ≠ 2 →
          (oneEach (TwinResidual231017.lift i) j).getD v.val false = (TwinResidual231017.sampleIn (i,j)).getD v.val false) i j ⟨u,hu⟩ h1 h2)
    exact eq.symm.trans ((rep _ _).trans ((by decide +kernel : ∀ i j, smallT 231017 (TwinResidual231017.lift i) j = TwinResidual231017.truth i j) i j))
  have h := QuickTwin734.lower231017 QuickFloor789.lower QuickFloor1813.lower C fan good
  omega
end SecondaryTwin734

namespace SecondaryRows734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction Masked734
open L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
def leafFloor (mask : Nat) : Prop := ∀ D : Circuit, FanInTwo D → Represents (@Masked734.smallT 5 4 mask) D → 10 ≤ D.size

private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem mustRead {nr nc : Nat} (T : Fin nr → Fin nc → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (nr+nc), ∃ x y, (oneEach x y).getD v.val false ≠ T x y)
    (a b : Nat) (la : a < nr+nc) (lb : b < nr+nc) (i i' : Fin nr) (j j' : Fin nc)
    (different : T i j ≠ T i' j') (outside : ∀ u : Nat, u < nr+nc → u ≠ a → u ≠ b →
      (oneEach i j).getD u false = (oneEach i' j').getD u false) : readPin C a ∨ readPin C b := by
  classical
  by_contra! absent
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs :=
    fun h => absent.1 ⟨g,hg,h⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs :=
    fun h => absent.2 ⟨g,hg,h⟩
  let X := oneEach i j
  let Y := oneEach i' j'
  have xlen : X.length = (nr+nc) := by simp [X,oneEach]
  have ylen : Y.length = (nr+nc) := by simp [Y,oneEach]
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < (nr+nc)
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : (nr+nc)+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=(nr+nc)+k := ⟨u-(nr+nc),by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < (nr+nc)+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  have notRaw : ¬ C.output < (nr+nc) := by
    intro h
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = T x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = (nr+nc)) h] at hv
    exact hv
  have eq := wires C.output (by omega) (by omega)
  exact different ((rep i j).symm.trans (eq.trans (rep i' j')))

private theorem noReader {h w m n : Nat} (T : Fin h → Fin w → Bool) (U : Fin m → Fin n → Bool)
    (a : Fin (h+w)) (src : Fin (h+w) → Option (Fin (m+n))) (fa : src a = none)
    (rows : Fin m → Fin h) (cols : Fin n → Fin w)
    (inputs : ∀ i j, List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i) (cols j))
    (eqtab : ∀ i j, T (rows i) (cols j) = U i j) (zero : ∃ i j, U i j = false)
    (floor : ∀ D : Circuit, FanInTwo D → Represents U D → 10 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents T C) (sz : C.size ≤ 10) : ¬readPin C a.val := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun (h+w) C (DeleteInput.pull src (cell i j)) = U i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin (h+w), z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,hz⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨cell i j,(restrict i j).trans hz⟩
  have repr : Represents U D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)

private theorem missing3679529_1 (floor : leafFloor 229977) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (@smallT 6 4 3679529) C) (sz : C.size ≤ 10) : ¬readPin C 1 := by
  let src : Fin (6+4) → Option (Fin (5+4)) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8]
  let rs : Fin 5 → Fin 6 := ![0,2,3,4,5]
  apply noReader (@smallT 6 4 3679529) (@smallT 5 4 229977) 1 src (by decide +kernel) rs id _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem missing3679529_4 (floor : leafFloor 206121) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (@smallT 6 4 3679529) C) (sz : C.size ≤ 10) : ¬readPin C 4 := by
  let src : Fin (6+4) → Option (Fin (5+4)) := ![some 0,some 1,some 2,some 3,none,some 4,some 5,some 6,some 7,some 8]
  let rs : Fin 5 → Fin 6 := ![0,1,2,3,5]
  apply noReader (@smallT 6 4 3679529) (@smallT 5 4 206121) 4 src (by decide +kernel) rs id _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem floor3679529 (h1 : leafFloor 229977) (h2 : leafFloor 206121)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 6 4 3679529) C) : 11 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 10 := by omega
  have either := mustRead (@smallT 6 4 3679529) C rep (by decide +kernel) 1 4 (by decide) (by decide)
    1 4 1 1 (by decide +kernel) (by
      intro u hu ha hb
      exact (by decide +kernel : ∀ v : Fin 10, v.val ≠ 1 → v.val ≠ 4 →
        (oneEach (1 : Fin 6) (1 : Fin 4)).getD v.val false = (oneEach (4 : Fin 6) (1 : Fin 4)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact either.elim (missing3679529_1 h1 C fan rep sz) (missing3679529_4 h2 C fan rep sz)

private theorem missing3694953_1 (floor : leafFloor 230937) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (@smallT 6 4 3694953) C) (sz : C.size ≤ 10) : ¬readPin C 1 := by
  let src : Fin (6+4) → Option (Fin (5+4)) := ![some 0,none,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8]
  let rs : Fin 5 → Fin 6 := ![0,2,3,4,5]
  apply noReader (@smallT 6 4 3694953) (@smallT 5 4 230937) 1 src (by decide +kernel) rs id _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem missing3694953_2 (floor : leafFloor 231017) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (@smallT 6 4 3694953) C) (sz : C.size ≤ 10) : ¬readPin C 2 := by
  let src : Fin (6+4) → Option (Fin (5+4)) := ![some 0,some 1,none,some 2,some 3,some 4,some 5,some 6,some 7,some 8]
  let rs : Fin 5 → Fin 6 := ![0,1,3,4,5]
  apply noReader (@smallT 6 4 3694953) (@smallT 5 4 231017) 2 src (by decide +kernel) rs id _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem floor3694953 (h1 : leafFloor 230937) (h2 : leafFloor 231017)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 6 4 3694953) C) : 11 ≤ C.size := by
  by_contra! bad
  have sz : C.size ≤ 10 := by omega
  have either := mustRead (@smallT 6 4 3694953) C rep (by decide +kernel) 1 2 (by decide) (by decide)
    1 2 0 0 (by decide +kernel) (by
      intro u hu ha hb
      exact (by decide +kernel : ∀ v : Fin 10, v.val ≠ 1 → v.val ≠ 2 →
        (oneEach (1 : Fin 6) (0 : Fin 4)).getD v.val false = (oneEach (2 : Fin 6) (0 : Fin 4)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact either.elim (missing3694953_1 h1 C fan rep sz) (missing3694953_2 h2 C fan rep sz)

end SecondaryRows734

namespace SecondaryRows734
theorem closed3679529 : Masked734.smallFloor 6 4 3679529 := floor3679529 (QuickRow734.floor229977 TwinMinor12889.lower) SecondaryTwin734.floor206121
theorem closed3694953 : Masked734.smallFloor 6 4 3694953 := floor3694953 (QuickRow734.floor230937 QuickFloor13849.lower TwinMinor14441.lower) SecondaryTwin734.floor231017
end SecondaryRows734


namespace CompactSearch734
open SharedSigned734

structure Codec where
  key : List Nat → Nat
  stock : Nat → List Nat

structure Page where
  base : Nat
  bits : Nat
  count : Nat
  data : Nat

def getDelta (group : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | fuel+1, data =>
    let digit := data % (2^(group+1))
    let rest := data >>> (group+1)
    if digit < 2^group then (digit,rest) else
      let tail := getDelta group fuel rest
      (digit % (2^group) + (tail.1 <<< group),tail.2)

def following (group : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | count+1, base, data =>
    let p := getDelta group 64 data
    frcT (base+p.1) fun key => key :: following group count key p.2

def positions (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count+1, data =>
    let rest := data-1
    (base+(data ^^^ rest).log2) :: positions base count (data &&& rest)

def Page.keys (p : Page) : List Nat :=
  match p.bits with
  | 0 => positions p.base p.count p.data
  | 1 => p.base :: following 2 (p.count-1) p.base p.data
  | 2 => p.base :: following 4 (p.count-1) p.base p.data
  | 3 => p.base :: following 7 (p.count-1) p.base p.data
  | bits + 4 =>
    (List.range p.count).map fun i => p.base + ((p.data >>> (i * (bits+1))) % (2^(bits+1)))

inductive Table where
  | empty
  | page (p : Page)
  | node (pivot : Nat) (left right : Table)

def Table.contains (t : Table) (k : Nat) : Bool :=
  match t with
  | .empty => false
  | .page p => p.keys.contains k
  | .node pivot left right => if k ≤ pivot then left.contains k else right.contains k

def Table.proven (t : Table) (d : Codec) (f : List Nat → Bool) : Bool :=
  match t with
  | .empty => true
  | .page p => p.keys.all fun key => !f (d.stock key)
  | .node _ left right => left.proven d f && right.proven d f

theorem atNode {p : Nat} {a b : Table} {d : Codec} {f : List Nat → Bool}
    (u : a.proven d f = true) (v : b.proven d f = true) : (Table.node p a b).proven d f = true := by
  simp only [Table.proven,u,v,Bool.and_self]

theorem Table.contains_sound (t : Table) (d : Codec) (f : List Nat → Bool) (k : Nat)
    (ok : t.proven d f = true) (inside : t.contains k = true) : f (d.stock k) = false := by
  induction t with
  | empty => contradiction
  | page p =>
    have hm := List.contains_iff_mem.mp inside
    simpa using List.all_eq_true.mp ok k hm
  | node pivot a b ia ib =>
    simp only [Table.proven, Bool.and_eq_true] at ok
    simp only [Table.contains] at inside
    split at inside
    · exact ia ok.1 inside
    · exact ib ok.2 inside

def Table.hit (t : Table) (d : Codec) (s : List Nat) : Bool :=
  frc (d.key s) fun k => t.contains k && (d.stock k == s)

theorem Table.hit_sound (t : Table) (d : Codec) (f : List Nat → Bool) (s : List Nat)
    (ok : t.proven d f = true) (inside : t.hit d s = true) : f s = false := by
  have force (n : Nat) (g : Nat → Bool) : frc n g = g n := by cases n <;> rfl
  simp only [Table.hit, force, Bool.and_eq_true, beq_iff_eq] at inside
  rw [←inside.2]
  exact t.contains_sound d f _ ok inside.1

variable [Geometry]

def cached (tab : Nat → Table) (d : Codec) : Nat → List Nat → Bool
  | 0 => reach1
  | k + 1 => stepF (k + 1) fun s =>
    match tab (k + 1) with
    | .empty => cached tab d k s
    | t => if t.hit d s then false else cached tab d k s

theorem cached_eq (tab : Nat → Table) (d : Codec)
    (ok : ∀ k, (tab (k + 1)).proven d (cached tab d k) = true) (k : Nat) :
    cached tab d k = nopt1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepF (k+1) _ = stepF (k+1) (nopt1 k)
    congr 1
    funext s
    cases e : tab (k+1) with
    | empty => simp [e,ih]
    | page p =>
      simp only [e]
      split
      next found =>
        have hp := ok k
        rw [e] at hp
        simpa only [ih] using ((Table.page p).hit_sound d _ s hp found).symm
      next => exact congrFun ih s
    | node pivot a b =>
      simp only [e]
      split
      next found =>
        have hp := ok k
        rw [e] at hp
        simpa only [ih] using ((Table.node pivot a b).hit_sound d _ s hp found).symm
      next => exact congrFun ih s

end CompactSearch734

namespace SharedSigned734.StockSymmetry734
theorem live_map {α : Type} [DecidableEq α] (B : α → α → Finset α) (U : α → Finset α) (g : α)
    (f : α → α) (inj : Function.Injective f) (fg : f g = g)
    (bmap : ∀ {a b z}, z ∈ B a b → f z ∈ B (f a) (f b))
    (umap : ∀ {a z}, z ∈ U a → f z ∈ U (f a))
    (k : Nat) (s : Finset α) (h : live B U g k s) : live B U g k (s.image f) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at h
    change s.image f = {g}
    simp [h,fg]
  | succ k ih =>
    rcases h with prev | bin | un
    · exact Or.inl (ih s prev)
    · obtain ⟨a,ha,b,hb,ab,z,hz,fresh,r,rfl,after⟩ := bin
      refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        inj.ne ab,f z,bmap hz,?_,r.image f,?_,?_⟩)
      · intro hm;obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
        exact fresh (inj eq ▸ hv)
      · simp only [Finset.image_insert]
      · simpa only [Finset.image_insert] using ih _ after
    · obtain ⟨a,ha,z,hz,fresh,r,rfl,after⟩ := un
      refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,umap hz,?_,r.image f,?_,?_⟩)
      · intro hm;obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
        exact fresh (inj eq ▸ hv)
      · simp only [Finset.image_insert]
      · simpa only [Finset.image_insert] using ih _ after


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable [Geometry]
theorem refuteSamplesLive (fuel raw : ℕ) {r c : Nat} (tbl : Fin r → Fin c → Bool) (rows : List (Fin r × Fin c)) (pins : List ℕ)
    (hX2P_len : (rows.map oneRow).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map oneRow, w.length = raw)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range raw).all (fun i => let x := beh (rows.map oneRow) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => tbl p.1 p.2)) = M60)
    (roots_ok : ∀ l ∈ pins.sublists.filter (okRoot fuel), l.Nodup → ¬live bopP uopP M60 fuel l.toFinset) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ fuel)
    (hrep : PEqualNP.Represents.Represents tbl C) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map oneRow) i) := by
    intro i; by_cases h : i < raw
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map oneRow)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF raw (rows.map oneRow) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 fuel l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ fuel + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot fuel l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (fuel + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter (okRoot fuel)) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_ok l hl_root hl_nd hlive'
end SharedSigned734.StockSymmetry734

namespace SharedSigned734.StockSymmetry734
def cross (m w : Nat) :=
  let d := ((w >>> 1) ^^^ w) &&& m
  (w ^^^ d) ^^^ (d <<< 1)

def pairIndex (m : Nat) (i : Nat) : Nat :=
  if m.testBit i then i+1 else match i with
    | 0 => 0
    | n+1 => if m.testBit n then n else n+1

theorem nonadj {m : Nat} (no : m &&& (m >>> 1) = 0) (i : Nat)
    (yes : m.testBit i = true) : m.testBit (i+1) = false := by
  have h := congrArg (fun v : Nat => v.testBit i) no
  simpa [Nat.testBit_and,Nat.testBit_shiftRight,yes,Nat.add_comm] using h

theorem cross_bit {m : Nat} (no : m &&& (m >>> 1) = 0) (w i : Nat) :
    (cross m w).testBit i = w.testBit (pairIndex m i) := by
  cases i with
  | zero =>
    simp only [cross,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.add_zero,pairIndex]
    cases a : m.testBit 0 <;> cases b : w.testBit 0 <;> cases c : w.testBit 1 <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,a,b,c] <;> rfl
  | succ i =>
    have h1 := nonadj no i
    cases a : m.testBit i <;> cases b : m.testBit (i+1) <;>
      cases c : w.testBit i <;> cases d : w.testBit (i+1) <;> cases e : w.testBit (i+2) <;>
      simp_all [cross,pairIndex,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
        Nat.add_comm 1 i,Nat.add_comm 1 (i+1)]

theorem pairIndex_inv {m : Nat} (no : m &&& (m >>> 1) = 0) (i : Nat) :
    pairIndex m (pairIndex m i) = i := by
  cases a : m.testBit i with
  | true => simp [pairIndex,a,nonadj no i a]
  | false =>
    cases i with
    | zero => simp [pairIndex,a]
    | succ i => cases b : m.testBit i <;> simp [pairIndex,a,b]

theorem cross_inj {m : Nat} (no : m &&& (m >>> 1) = 0) : Function.Injective (cross m) := by
  intro a b h
  apply Nat.eq_of_testBit_eq;intro i
  have eq := congrArg (fun w : Nat => w.testBit (pairIndex m i)) h
  simpa only [cross_bit no,pairIndex_inv no] using eq

variable [Geometry]
theorem live_cross (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (k : Nat) (s : Finset Nat) (h : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image (cross m)) := by
  have ij := cross_inj disj
  have h0 : cross m 0 = 0 := by apply Nat.eq_of_testBit_eq;intro i;simp [cross_bit disj]
  have ng (w : Nat) (z : w ≠ 0) (o : w ≠ M2) : cross m w ≠ 0 ∧ cross m w ≠ M2 :=
    ⟨fun eq => z (ij (eq.trans h0.symm)),fun eq => o (ij (eq.trans full.symm))⟩
  apply live_map bopP uopP M60 (cross m) ij goal _ _ k s h
  · intro a b z hz
    simp only [bopP,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    refine ⟨?_,ng z hz.2.1 hz.2.2⟩
    rcases hz.1 with eq|eq <;> subst z
    · apply Or.inl;apply Nat.eq_of_testBit_eq;intro i;simp only [cross_bit disj,Nat.testBit_and]
    · apply Or.inr;apply Nat.eq_of_testBit_eq;intro i;simp only [cross_bit disj,Nat.testBit_or]
  · intro a z hz
    simp only [uopP,NT,if_true,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
    refine ⟨?_,ng z hz.2.1 hz.2.2⟩
    rw [hz.1,← full]
    apply Nat.eq_of_testBit_eq;intro i;simp only [cross_bit disj,Nat.testBit_xor]
    have he := congrArg (fun v : Nat => v.testBit (pairIndex m i)) full
    simpa only [cross_bit disj] using congrArg (fun t => t ^^ a.testBit (pairIndex m i)) he

def orient (m : Nat) (ws : List Nat) : List Nat :=
  let tw := sortL (ws.map (cross m))
  if compare ws tw == Ordering.gt then tw else ws

theorem orient_live (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (k : Nat) (ws : List Nat) (nd : ws.Nodup) (h : live bopP uopP M60 k ws.toFinset) :
    (orient m ws).Nodup ∧ live bopP uopP M60 k (orient m ws).toFinset := by
  simp only [orient]
  split
  · refine ⟨(sortL_perm _).nodup_iff.mpr (nd.map (cross_inj disj)),?_⟩
    have he : (sortL (ws.map (cross m))).toFinset = ws.toFinset.image (cross m) := by
      ext a;simp only [List.mem_toFinset,(sortL_perm _).mem_iff,List.mem_map,Finset.mem_image]
    rw [he]
    exact live_cross m disj goal full k _ h
  · exact ⟨nd,h⟩

def walk (norm : List Nat → List Nat) (skip : Nat → List Nat → Bool) : Nat → List Nat → Bool
  | 0 => reach1
  | k+1 => stepF (k+1) fun ws =>
      let s := norm ws
      if skip (k+1) s then false else walk norm skip k s

theorem walk_complete (norm : List Nat → List Nat) (skip : Nat → List Nat → Bool)
    (ns : ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset →
      (norm ws).Nodup ∧ live bopP uopP M60 k (norm ws).toFinset)
    (cert : ∀ k s, skip (k+1) s = true → walk norm skip k s = false)
    (k : Nat) (ws : List Nat) (nd : ws.Nodup) (liveStock : live bopP uopP M60 (k+1) ws.toFinset) :
    walk norm skip k ws = true := by
  induction k generalizing ws with
  | zero => exact reach1_complete nd liveStock
  | succ k ih =>
    simp only [walk,stepF_eq,Bool.or_eq_true]
    by_cases g : ws = [M60]
    · exact Or.inl (beq_iff_eq.mpr g)
    · obtain ⟨w,hm,hd,hc⟩ := step_kidsL nd liveStock g
      obtain ⟨dns,hnorm⟩ := ns (k+1) w hd hc
      have yes := ih _ dns hnorm
      have nope : skip (k+1) (norm w) = false := by
        cases b : skip (k+1) (norm w) with
        | false => rfl
        | true => rw [cert k (norm w) b] at yes;contradiction
      apply Or.inr;apply List.any_eq_true.mpr
      exact ⟨w,hm,by simp [nope,yes]⟩

end SharedSigned734.StockSymmetry734

namespace SharedSigned734.StockSymmetry734
variable [Geometry]
open CompactSearch734

def compactSkip (tab : Nat → CompactSearch734.Table) (d : Codec) (k : Nat) (s : List Nat) : Bool :=
  match tab k with
  | .empty => false
  | t => t.hit d s

theorem compactWalkComplete (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (tab : Nat → CompactSearch734.Table) (d : Codec)
    (ready : ∀ k, (tab (k+1)).proven d (walk (orient m) (compactSkip tab d) k) = true)
    (k : Nat) (ws : List Nat) (nd : ws.Nodup) (hl : live bopP uopP M60 (k+1) ws.toFinset) :
    walk (orient m) (compactSkip tab d) k ws = true := by
  apply walk_complete (orient m) (compactSkip tab d) (orient_live m disj goal full) _ k ws nd hl
  intro a s yes
  cases e : tab (a+1) with
  | empty => simp [compactSkip,e] at yes
  | page p =>
    have h := ready a
    rw [e] at h
    exact CompactSearch734.Table.hit_sound (.page p) d _ s h (by simpa [compactSkip,e] using yes)
  | node x l r =>
    have h := ready a
    rw [e] at h
    exact CompactSearch734.Table.hit_sound (.node x l r) d _ s h (by simpa [compactSkip,e] using yes)

theorem rootsByCompactWalk (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (tab : Nat → CompactSearch734.Table) (d : Codec)
    (ready : ∀ k, (tab (k+1)).proven d (walk (orient m) (compactSkip tab d) k) = true)
    (k : Nat) (roots reps : List (List Nat)) (cover : roots.all (fun s => reps.contains (orient m s)) = true)
    (work : reps.all (fun s => !walk (orient m) (compactSkip tab d) k s) = true)
    (s : List Nat) (mem : s ∈ roots) (nd : s.Nodup) : ¬live bopP uopP M60 (k+1) s.toFinset := by
  intro hl
  obtain ⟨nd',hl'⟩ := orient_live m disj goal full (k+1) s nd hl
  have drawn := List.contains_iff_mem.mp (List.all_eq_true.mp cover s mem)
  have check := List.all_eq_true.mp work (orient m s) drawn
  rw [compactWalkComplete m disj goal full tab d ready k _ nd' hl'] at check
  contradiction
end SharedSigned734.StockSymmetry734

namespace SharedSigned734.StockSymmetry734
variable [Geometry]
def guardWalk (guard : Nat → List Nat → Bool) (norm : List Nat → List Nat) (skip : Nat → List Nat → Bool) : Nat → List Nat → Bool
  | 0 => reach1
  | k+1 => fun ws => if guard (k+2) ws then false else stepF (k+1) (fun c =>
      let s := norm c
      if skip (k+1) s then false else guardWalk guard norm skip k s) ws

theorem guardWalk_complete (guard : Nat → List Nat → Bool) (norm : List Nat → List Nat) (skip : Nat → List Nat → Bool)
    (safe : ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset → guard k ws = false)
    (ns : ∀ k ws, ws.Nodup → live bopP uopP M60 k ws.toFinset →
      (norm ws).Nodup ∧ live bopP uopP M60 k (norm ws).toFinset)
    (cert : ∀ k s, skip (k+1) s = true → guardWalk guard norm skip k s = false)
    (k : Nat) (ws : List Nat) (nd : ws.Nodup) (liveStock : live bopP uopP M60 (k+1) ws.toFinset) :
    guardWalk guard norm skip k ws = true := by
  induction k generalizing ws with
  | zero => exact reach1_complete nd liveStock
  | succ k ih =>
    simp only [guardWalk,safe _ ws nd liveStock,Bool.false_eq_true,ite_false,stepF_eq,Bool.or_eq_true]
    by_cases g : ws = [M60]
    · exact Or.inl (beq_iff_eq.mpr g)
    · obtain ⟨w,hm,hd,hc⟩ := step_kidsL nd liveStock g
      obtain ⟨dns,hnorm⟩ := ns (k+1) w hd hc
      have yes := ih _ dns hnorm
      have nope : skip (k+1) (norm w) = false := by
        cases b : skip (k+1) (norm w) with
        | false => rfl
        | true => rw [cert k (norm w) b] at yes;contradiction
      apply Or.inr;apply List.any_eq_true.mpr
      exact ⟨w,hm,by simp [nope,yes]⟩

end SharedSigned734.StockSymmetry734


namespace TightRectangle734
open SharedSigned734

variable {X I J : Type} [DecidableEq X]

def Rect (f : I → J → X) : Prop :=
  ∀ i i' j j', f i j' = f i' j → f i j = f i j'

private theorem splitRow {f : I → J → X} (hr : Rect f) (a b z : X) (pick : I → Bool)
    (fa : ∀ i j, f i j ≠ a) (fb : ∀ i j, f i j ≠ b) :
    Rect (fun i j => if f i j = z then (if pick i then a else b) else f i j) := by
  let collapse := fun w : X => if w = a ∨ w = b then z else w
  have recover (i : I) (j : J) :
      collapse (if f i j = z then (if pick i then a else b) else f i j) = f i j := by
    by_cases e : f i j = z <;> cases h : pick i <;> simp [e,h,collapse,fa,fb]
  intro i i' j j' h
  have eq := congrArg collapse h
  dsimp only at eq
  rw [recover, recover] at eq
  have cross := hr i i' j j' eq
  simp only [cross]

private theorem rectFlip {f : I → J → X} (hr : Rect f) : Rect (fun j i => f i j) := by
  intro j j' i i' h
  exact (hr i i' j j' h.symm).trans h.symm

private theorem splitCol {f : I → J → X} (hr : Rect f) (a b z : X) (pick : J → Bool)
    (fa : ∀ i j, f i j ≠ a) (fb : ∀ i j, f i j ≠ b) :
    Rect (fun i j => if f i j = z then (if pick j then a else b) else f i j) :=
  rectFlip (splitRow (rectFlip hr) a b z pick (fun j i => fa i j) (fun j i => fb i j))

structure Routing (s : Finset X) (pos : X → I → Bool) (neg : X → J → Bool) where
  wire : I → J → X
  mem : ∀ i j, wire i j ∈ s
  yes : ∀ i j, pos (wire i j) i = true
  no : ∀ i j, neg (wire i j) j = false
  rect : Rect wire

private theorem routeStep {s r : Finset X} {pos : X → I → Bool} {neg : X → J → Bool}
    {a b z} (old : Routing (insert z r) pos neg)
    (ha : a ∈ s) (hb : b ∈ s) (ha' : a ∉ insert z r) (hb' : b ∉ insert z r) (sub : r ⊆ s)
    (op : (∀ i, pos z i = (pos a i && pos b i)) ∧ (∀ j, neg z j = (neg a j && neg b j)) ∨
          (∀ i, pos z i = (pos a i || pos b i)) ∧ (∀ j, neg z j = (neg a j || neg b j))) :
    Nonempty (Routing s pos neg) := by
  have fa i j : old.wire i j ≠ a := fun e => ha' (e ▸ old.mem i j)
  have fb i j : old.wire i j ≠ b := fun e => hb' (e ▸ old.mem i j)
  have other i j (e : old.wire i j ≠ z) := sub ((Finset.mem_insert.mp (old.mem i j)).resolve_left e)
  obtain ⟨hp,hn⟩ | ⟨hp,hn⟩ := op
  · let choose := fun j => !neg a j
    refine ⟨⟨fun i j => if old.wire i j = z then (if choose j then a else b) else old.wire i j,
      ?_,?_,?_,splitCol old.rect a b z choose fa fb⟩⟩
    · intro i j; by_cases e : old.wire i j = z <;> cases v : choose j <;> simp [e,v,ha,hb,other]
    · intro i j; have y := old.yes i j; by_cases e : old.wire i j = z
      · rw [e,hp] at y; obtain ⟨ya,yb⟩ := Bool.and_eq_true_iff.mp y
        cases v : choose j <;> simp [e,v,ya,yb]
      · simp [e,y]
    · intro i j; have n := old.no i j; by_cases e : old.wire i j = z
      · rw [e,hn] at n; cases u : neg a j <;> simp [choose,e,u] at n ⊢ <;> assumption
      · simp [e,n]
  · let choose := fun i => pos a i
    refine ⟨⟨fun i j => if old.wire i j = z then (if choose i then a else b) else old.wire i j,
      ?_,?_,?_,splitRow old.rect a b z choose fa fb⟩⟩
    · intro i j; by_cases e : old.wire i j = z <;> cases v : choose i <;> simp [e,v,ha,hb,other]
    · intro i j; have y := old.yes i j; by_cases e : old.wire i j = z
      · rw [e,hp] at y; cases u : pos a i <;> simp [choose,e,u] at y ⊢ <;> assumption
      · simp [e,y]
    · intro i j; have n := old.no i j; by_cases e : old.wire i j = z
      · rw [e,hn] at n; obtain ⟨na,nb⟩ := Bool.or_eq_false_iff.mp n
        cases v : choose i <;> simp [e,v,na,nb]
      · simp [e,n]

theorem tightRouting {bo : X → X → Finset X} {uo : X → Finset X} {goal : X}
    (pos : X → I → Bool) (neg : X → J → Bool) (yg : ∀ i, pos goal i = true) (ng : ∀ j, neg goal j = false)
    (bin : ∀ a b z, z ∈ bo a b →
      (∀ i, pos z i = (pos a i && pos b i)) ∧ (∀ j, neg z j = (neg a j && neg b j)) ∨
      (∀ i, pos z i = (pos a i || pos b i)) ∧ (∀ j, neg z j = (neg a j || neg b j)))
    {k s} (h : live bo uo goal k s) (hc : s.card = k+1) : Nonempty (Routing s pos neg) := by
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    exact ⟨⟨fun _ _ => goal, by simp [h], fun i _ => yg i, fun _ j => ng j, fun _ _ _ _ _ => rfl⟩⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, r, rfl, tail⟩ | ⟨a, _, z, _, hout, r, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail
      have hzcard := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a (insert b r)
      have h2 := Finset.card_insert_le b r
      have hcard : (insert z r).card = k+1 := by omega
      have hbr : b ∉ r := fun e => by rw [Finset.insert_eq_of_mem e] at h2 h1 hc; omega
      have har : a ∉ insert b r := fun e => by rw [Finset.insert_eq_of_mem e] at h1 hc; omega
      have haz : z ≠ a := fun e => hout (e ▸ ha)
      have hbz : z ≠ b := fun e => hout (e ▸ hb)
      obtain ⟨old⟩ := ih tail hcard
      exact routeStep old ha hb (by simp_all [Ne.symm haz]) (by simp_all [Ne.symm hbz]) (by intro x hx; simp [hx]) (bin a b z hz)
    · have hzr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a r; omega

def Forces (s : Finset X) (pos : X → I → Bool) (neg : X → J → Bool) (i : I) (j : J) (x : X) : Prop :=
  ∀ w ∈ s, pos w i = true → neg w j = false → w = x

theorem forced_eq {s : Finset X} {pos : X → I → Bool} {neg : X → J → Bool} (routing : Routing s pos neg)
    {x y : X} {i ix iy : I} {j jx jy : J}
    (px : Forces s pos neg i jx x) (nx : Forces s pos neg ix j x)
    (py : Forces s pos neg i jy y) (ny : Forces s pos neg iy j y) : x = y := by
  have hit {a b w} (h : Forces s pos neg a b w) := h _ (routing.mem a b) (routing.yes a b) (routing.no a b)
  have cross {u v w} (h1 : Forces s pos neg i v w) (h2 : Forces s pos neg u j w) : routing.wire i j = w :=
    (routing.rect i u j v ((hit h1).trans (hit h2).symm)).trans (hit h1)
  exact (cross px nx).symm.trans (cross py ny)

section Encoded
variable [Geometry]

def yesAt (w : Nat) (i : Fin P) := w.testBit i.val
def noAt (w : Nat) (j : Fin P) := w.testBit (P+j.val)

theorem tightBits {k : Nat} {ws : List Nat} (nw : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k+1) :
    Nonempty (Routing ws.toFinset yesAt noAt) := by
  apply tightRouting yesAt noAt (fun i => by simp [yesAt,testBit_M60,i.isLt]) (fun j => by simp [noAt,testBit_M60]) _ h
  · rw [List.toFinset_card_of_nodup nw,hc]
  · intro a b z hz
    have op := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at op
    obtain rfl | rfl := op
    · left; constructor <;> intros <;> simp [yesAt,noAt,Nat.testBit_land]
    · right; constructor <;> intros <;> simp [yesAt,noAt,Nat.testBit_lor]

structure Cut where
  x : Nat
  y : Nat
  p : Nat
  n : Nat
  px : Nat
  nx : Nat
  py : Nat
  ny : Nat

def forcedB (ws : List Nat) (i j x : Nat) : Bool :=
  ws.all fun w => w == x || !w.testBit i || w.testBit (P+j)

theorem forcedB_sound {ws : List Nat} {i j x : Nat} (hi : i < P) (hj : j < P)
    (h : forcedB ws i j x = true) : Forces ws.toFinset yesAt noAt ⟨i,hi⟩ ⟨j,hj⟩ x := by
  intro w hw y n
  have q := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  change w.testBit i = true at y
  change w.testBit (P+j) = false at n
  simpa [y,n] using q

def inspectCut (ws : List Nat) (c : Cut) : Bool :=
  c.x != c.y && ([c.p,c.n,c.px,c.nx,c.py,c.ny].all (· < P)) &&
    forcedB ws c.p c.px c.x && forcedB ws c.nx c.n c.x &&
    forcedB ws c.p c.py c.y && forcedB ws c.ny c.n c.y

theorem inspectCut_safe {ws : List Nat} (r : Routing ws.toFinset yesAt noAt) (c : Cut) : inspectCut ws c = false := by
  cases e : inspectCut ws c with
  | false => rfl
  | true =>
    simp only [inspectCut,Bool.and_eq_true,bne_iff_ne,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨hne, hp, hn, hpx, hnx, hpy, hny⟩,fx1⟩,fx2⟩,fy1⟩,fy2⟩ := e
    exact False.elim (hne (forced_eq r (forcedB_sound hp hpx fx1) (forcedB_sound hnx hn fx2)
      (forcedB_sound hp hpy fy1) (forcedB_sound hny hn fy2)))

structure Grid where
  pos : List Nat
  neg : List Nat

private def intersecting (groups : List Nat) (u v : Nat) : Option Nat :=
  groups.find? (fun g => (g &&& u) != 0 && (g &&& v) != 0)

private def pairCut (g : Grid) (a b : Nat × Nat) : Option Cut := do
  let p ← intersecting g.pos a.2 b.2
  let n ← intersecting g.neg a.2 b.2
  return ⟨a.1,b.1,p.log2,n.log2,(p &&& a.2).log2,(n &&& a.2).log2,(p &&& b.2).log2,(n &&& b.2).log2⟩

private def pairScan (g : Grid) : List (Nat × Nat) → Option Cut
  | [] => none
  | x::xs => match xs.findSome? (pairCut g x) with
    | some c => some c
    | none => pairScan g xs

def proposal (g : Grid) (ws : List Nat) : Option Cut :=
  let edges := ws.map (fun w => (w,nsep0 w))
  let seen := edges.foldl (fun (s : Nat × Nat) x => (s.1 ||| x.2,s.2 ||| (s.1 &&& x.2))) (0,0)
  let mask := M60 ^^^ seen.2
  let unique := edges.filterMap (fun x => let u := x.2 &&& mask; if u = 0 then none else some (x.1,u))
  pairScan g unique

def veto (g : Grid) (k : Nat) (ws : List Nat) : Bool :=
  if ws.length = k+1 then match proposal g ws with
    | some c => inspectCut ws c
    | none => false
  else false

theorem veto_safe (g : Grid) (k : Nat) (ws : List Nat) (nw : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : veto g k ws = false := by
  by_cases hc : ws.length = k+1
  · obtain ⟨r⟩ := tightBits nw h hc
    cases e : proposal g ws with
    | none => simp [veto,hc,e]
    | some c => simp [veto,hc,e,inspectCut_safe r c]
  · simp [veto,hc]

def solve1 (g : Grid) : Nat → List Nat → Bool
  | 0 => reach1
  | k+1 => fun ws => if veto g (k+2) ws then false else stepF (k+1) (solve1 g k) ws

theorem solve1_complete (g : Grid) (k : Nat) {ws : List Nat} (nw : ws.Nodup)
    (h : live bopP uopP M60 (k+1) ws.toFinset) : solve1 g k ws = true := by
  induction k generalizing ws with
  | zero => exact reach1_complete nw h
  | succ k ih =>
    simp only [solve1,veto_safe g _ _ nw h,Bool.false_eq_true,↓reduceIte,stepF_eq,Bool.or_eq_true]
    by_cases hg : ws = [M60]
    · left; simp [hg]
    · right; rw [List.any_eq_true]
      obtain ⟨a,ha,hna,hla⟩ := step_kidsL nw h hg
      exact ⟨a,ha,ih hna hla⟩

end Encoded

end TightRectangle734

namespace SharedSigned734.StockSymmetry734
variable [Geometry]
open CompactSearch734
theorem rectOrbitComplete (g : TightRectangle734.Grid) (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (tab : Nat → CompactSearch734.Table) (d : Codec)
    (ready : ∀ k, (tab (k+1)).proven d (guardWalk (TightRectangle734.veto g) (orient m) (compactSkip tab d) k) = true)
    (k : Nat) (ws : List Nat) (nd : ws.Nodup) (hl : live bopP uopP M60 (k+1) ws.toFinset) :
    guardWalk (TightRectangle734.veto g) (orient m) (compactSkip tab d) k ws = true := by
  apply guardWalk_complete (TightRectangle734.veto g) (orient m) (compactSkip tab d) (TightRectangle734.veto_safe g) (orient_live m disj goal full) _ k ws nd hl
  intro a s yes
  cases e : tab (a+1) with
  | empty => simp [compactSkip,e] at yes
  | page p =>
    have h := ready a
    rw [e] at h
    exact CompactSearch734.Table.hit_sound (.page p) d _ s h (by simpa [compactSkip,e] using yes)
  | node x l r =>
    have h := ready a
    rw [e] at h
    exact CompactSearch734.Table.hit_sound (.node x l r) d _ s h (by simpa [compactSkip,e] using yes)

theorem rootsByRectOrbit (g : TightRectangle734.Grid) (m : Nat) (disj : m &&& (m >>> 1) = 0) (goal : cross m M60 = M60)
    (full : cross m M2 = M2) (tab : Nat → CompactSearch734.Table) (d : Codec)
    (ready : ∀ k, (tab (k+1)).proven d (guardWalk (TightRectangle734.veto g) (orient m) (compactSkip tab d) k) = true)
    (k : Nat) (roots reps : List (List Nat)) (cover : roots.all (fun s => reps.contains (orient m s)) = true)
    (work : reps.all (fun s => !guardWalk (TightRectangle734.veto g) (orient m) (compactSkip tab d) k s) = true)
    (s : List Nat) (mem : s ∈ roots) (nd : s.Nodup) : ¬live bopP uopP M60 (k+1) s.toFinset := by
  intro hl
  obtain ⟨nd',hl'⟩ := orient_live m disj goal full (k+1) s nd hl
  have drawn := List.contains_iff_mem.mp (List.all_eq_true.mp cover s mem)
  have check := List.all_eq_true.mp work (orient m s) drawn
  rw [rectOrbitComplete g m disj goal full tab d ready k _ nd' hl'] at check
  contradiction
end SharedSigned734.StockSymmetry734

namespace ZeroColumn734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents SignedPinRestriction Masked734 L_meta_60478_aux.Transfer L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval
private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


private theorem mustRead {nr nc : Nat} (T : Fin nr → Fin nc → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (nr+nc), ∃ x y, (oneEach x y).getD v.val false ≠ T x y)
    (a b : Nat) (la : a < nr+nc) (lb : b < nr+nc) (i i' : Fin nr) (j j' : Fin nc)
    (different : T i j ≠ T i' j') (outside : ∀ u : Nat, u < nr+nc → u ≠ a → u ≠ b →
      (oneEach i j).getD u false = (oneEach i' j').getD u false) : readPin C a ∨ readPin C b := by
  classical
  by_contra! absent
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs :=
    fun h => absent.1 ⟨g,hg,h⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs :=
    fun h => absent.2 ⟨g,hg,h⟩
  let X := oneEach i j
  let Y := oneEach i' j'
  have xlen : X.length = (nr+nc) := by simp [X,oneEach]
  have ylen : Y.length = (nr+nc) := by simp [Y,oneEach]
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < (nr+nc)
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : (nr+nc)+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=(nr+nc)+k := ⟨u-(nr+nc),by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < (nr+nc)+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  have notRaw : ¬ C.output < (nr+nc) := by
    intro h
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = T x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = (nr+nc)) h] at hv
    exact hv
  have eq := wires C.output (by omega) (by omega)
  exact different ((rep i j).symm.trans (eq.trans (rep i' j')))

private theorem noReader (k : Nat) {h w m n : Nat} (T : Fin h → Fin w → Bool) (U : Fin m → Fin n → Bool)
    (a : Fin (h+w)) (src : Fin (h+w) → Option (Fin (m+n))) (fa : src a = none)
    (rows : Fin m → Fin h) (cols : Fin n → Fin w)
    (inputs : ∀ i j, List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i) (cols j))
    (eqtab : ∀ i j, T (rows i) (cols j) = U i j) (zero : ∃ i j, U i j = false)
    (floor : ∀ D : Circuit, FanInTwo D → Represents U D → k ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents T C) (sz : C.size ≤ k) : ¬readPin C a.val := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun (h+w) C (DeleteInput.pull src (cell i j)) = U i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : Nat) (hp : p ∈ ({a.val} : Finset Nat)) : ∃ z : Fin (h+w), z.val=p ∧ src z=none := by
    exact ⟨a,(Finset.mem_singleton.mp hp).symm,fa⟩
  obtain ⟨i,j,hz⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val} removed ⟨cell i j,(restrict i j).trans hz⟩
  have repr : Represents U D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  have off : C.gates.countP (charged {a.val}) = 0 := by omega
  rintro ⟨g,hg,hp⟩
  exact List.countP_eq_zero.mp off g hg (List.any_eq_true.mpr ⟨a.val,hp,by simp⟩)

private theorem offAgreement (C : Circuit) (X Y : List Bool) (n a b : Nat) (la : a<n) (lb : b<n)
    (xlen : X.length = n) (ylen : Y.length = n) (high : n ≤ C.output)
    (na : ¬readPin C a) (nb : ¬readPin C b)
    (outside : ∀ u, u<n → u≠a → u≠b → X.getD u false = Y.getD u false) : C.eval X = C.eval Y := by
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs := fun hm => na ⟨g,hg,hm⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs := fun hm => nb ⟨g,hg,hm⟩
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < n
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : n+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=n+k := ⟨u-n,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < n+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  exact wires C.output (by omega) (by omega)

private theorem highOutput {n m : Nat} (T : Fin n → Fin m → Bool) (C : Circuit) (rep : Represents T C)
    (discr : ∀ v : Fin (n+m), ∃ x y, (oneEach x y).getD v.val false ≠ T x y) : n+m ≤ C.output := by
  by_contra! small
  obtain ⟨x,y,hy⟩ := discr ⟨C.output,small⟩
  apply hy
  have hv := rep x y
  change val C (oneEach x y) C.output = T x y at hv
  rw [val_input (by simp [oneEach] : (oneEach x y).length = n+m) small] at hv
  exact hv
private theorem off104753_6 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 12889) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 5 104753) C) (sz : C.size ≤ 9) : ¬readPin C 6 := by
  let src : Fin 9 → Option (Fin 8) := ![some 0,some 1,some 2,some 3,some 4,some 5,none,some 6,some 7]
  let rs : Fin 4 → Fin 4 := ![0,1,2,3]
  let cs : Fin 4 → Fin 5 := ![0,1,3,4]
  apply noReader 9 (@smallT 4 5 104753) (@smallT 4 4 12889) 6 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem off104753_7 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 13849) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 5 104753) C) (sz : C.size ≤ 9) : ¬readPin C 7 := by
  let src : Fin 9 → Option (Fin 8) := ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7]
  let rs : Fin 4 → Fin 4 := ![0,1,2,3]
  let cs : Fin 4 → Fin 5 := ![0,1,2,4]
  apply noReader 9 (@smallT 4 5 104753) (@smallT 4 4 13849) 7 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem off3672369_7 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 5 4 229977) D → 10 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 5 3672369) C) (sz : C.size ≤ 10) : ¬readPin C 7 := by
  let src : Fin 10 → Option (Fin 9) := ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8]
  let rs : Fin 5 → Fin 5 := ![0,1,2,3,4]
  let cs : Fin 4 → Fin 5 := ![0,1,3,4]
  apply noReader 10 (@smallT 5 5 3672369) (@smallT 5 4 229977) 7 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem off812129_7 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 5 104753) D → 10 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 6 812129) C) (sz : C.size ≤ 10) : ¬readPin C 7 := by
  let src : Fin 10 → Option (Fin 9) := ![some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8]
  let rs : Fin 4 → Fin 4 := ![0,1,2,3]
  let cs : Fin 5 → Fin 6 := ![0,1,2,4,5]
  apply noReader 10 (@smallT 4 6 812129) (@smallT 4 5 104753) 7 src (by decide +kernel) rs cs _ _ _ floor C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem floor104753 (a : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 12889) D → 9 ≤ D.size)
    (b : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 4 13849) D → 9 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 5 104753) C) : 10 ≤ C.size := by
  by_contra! bad
  have either := mustRead (@smallT 4 5 104753) C rep (by decide +kernel) 6 7 (by decide) (by decide) 1 1 2 3 (by decide +kernel) (by
    intro u hu ha hb
    exact (by decide +kernel : ∀ v : Fin 9, v.val ≠ 6 → v.val ≠ 7 →
       (oneEach (1 : Fin 4) (2 : Fin 5)).getD v.val false = (oneEach (1 : Fin 4) (3 : Fin 5)).getD v.val false) ⟨u,hu⟩ ha hb)
  exact either.elim (off104753_6 a C fan rep (by omega)) (off104753_7 b C fan rep (by omega))
def masked {h w : Nat} (z : Fin h × Fin w) := List.ofFn fun p : Fin (h+w) =>
  if p.val = 7 then false else (oneEach z.1 z.2).getD p.val false
theorem masked812129 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 4 5 104753) D → 10 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 4 6 812129) C) (sz : C.size ≤ 10) :
    ∀ i j, C.eval (masked (i,j)) = @smallT 4 6 812129 i j := by
  have off := off812129_7 floor C fan rep sz
  have hi := highOutput (@smallT 4 6 812129) C rep (by decide +kernel)
  intro i j
  have he := offAgreement C (oneEach i j) (masked (i,j)) 10 7 7 (by decide) (by decide)
    (by simp [oneEach]) (by simp [masked]) hi off off (by
      intro v hv ha hb
      exact (by decide +kernel : ∀ (i : Fin 4) (j : Fin 6) (u : Fin 10), u.val ≠ 7 →
         (oneEach i j).getD u.val false = (masked (i,j)).getD u.val false) i j ⟨v,hv⟩ ha)
  exact he.symm.trans (rep i j)
theorem masked3672369 (floor : ∀ D : Circuit, FanInTwo D → Represents (@smallT 5 4 229977) D → 10 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents (@smallT 5 5 3672369) C) (sz : C.size ≤ 10) :
    ∀ i j, C.eval (masked (i,j)) = @smallT 5 5 3672369 i j := by
  have off := off3672369_7 floor C fan rep sz
  have hi := highOutput (@smallT 5 5 3672369) C rep (by decide +kernel)
  intro i j
  have he := offAgreement C (oneEach i j) (masked (i,j)) 10 7 7 (by decide) (by decide)
    (by simp [oneEach]) (by simp [masked]) hi off off (by
      intro v hv ha hb
      exact (by decide +kernel : ∀ (i : Fin 5) (j : Fin 5) (u : Fin 10), u.val ≠ 7 →
         (oneEach i j).getD u.val false = (masked (i,j)).getD u.val false) i j ⟨v,hv⟩ ha)
  exact he.symm.trans (rep i j)
end ZeroColumn734

namespace SharedSigned734.StockSymmetry734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable [Geometry]
theorem refuteMaskedSamplesLive (fuel raw : ℕ) {r c : Nat} (tbl : Fin r → Fin c → Bool) (sampleIn : Fin r × Fin c → List Bool) (rows : List (Fin r × Fin c)) (pins : List ℕ)
    (hX2P_len : (rows.map sampleIn).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map sampleIn, w.length = raw)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range raw).all (fun i => let x := beh (rows.map sampleIn) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => tbl p.1 p.2)) = M60)
    (roots_ok : ∀ l ∈ pins.sublists.filter (okRoot fuel), l.Nodup → ¬live bopP uopP M60 fuel l.toFinset) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ fuel)
    (hrep : ∀ i j, C.eval (sampleIn (i,j)) = tbl i j) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map sampleIn) i) := by
    intro i; by_cases h : i < raw
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map sampleIn)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF raw (rows.map sampleIn) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 fuel l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ fuel + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot fuel l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (fuel + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter (okRoot fuel)) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_ok l hl_root hl_nd hlive'
end SharedSigned734.StockSymmetry734

namespace JointOrbit812129
open SharedSigned734
local instance : Geometry where
  width := 128
  goal := 0xffffffffffffffffffffffffffffffff
  pivot := 0x100000000000000000000000000000000
  full := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  negative := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 4) (j : Fin 6) := Nat.testBit 812129 (6*i.val+j.val)
def rows : List (Fin 4 × Fin 6) := [(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,0),(1,0),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(0,5),(1,4),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(1,1),(0,1),(1,2),(0,2),(1,3),(0,3),(1,5),(0,4),(2,0),(2,0),(2,3),(2,3),(2,4),(2,5),(2,5),(2,4),(3,2),(3,2),(3,3),(3,3),(3,4),(3,5),(3,5),(3,4),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(1,1),(0,1),(1,2),(0,2),(1,3),(0,3),(1,5),(0,4),(2,0),(2,0),(2,3),(2,3),(2,4),(2,5),(2,5),(2,4),(3,2),(3,2),(3,3),(3,3),(3,4),(3,5),(3,5),(3,4),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(2,4),(2,5),(3,4),(3,5),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(2,4),(2,5),(3,4),(3,5),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(2,4),(2,5),(3,4),(3,5),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,5),(2,4),(2,5),(3,4),(3,5),(2,0),(2,3),(3,2),(3,3),(2,0),(2,3),(3,2),(3,3),(2,0),(2,3),(3,2),(3,3),(2,0),(2,3),(3,2),(3,3)]
def pins : List Nat := [0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000]
def roots := pins.sublists.filter (okRoot 10)
def symmetryMask : Nat := 0x555555555555555555555555555500005555555555555555555555555555
def reps : List (List Nat) := [[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000]]

open CompactSearch734
private def wordBlocks : Nat → Nat
  | 0 => 0x8a28a251451449249247f451186fc61451450000201861860c30c386186141043f10413f451451fd0410fc410443f41083f820082fc2820fe007f041fe08200820bf000fc0104fc482082010410403f000fc000008208241041000003f041041
  | 1 => 0xfc104103f0200ff0c3efb03b004fc0006000fc003fc3fc3003f03ffff000fff820086082fc002007f441000fff924fe4000021befbef03f400efbefbfc0fff03ffff0410610414410040007df7dffff03ff7df7dc30c30924924fbefbe87f861
  | 2 => 0x8a2fe2fc2082fe1861fc413f861fe1fff0417df01f03befbbc0bef0004000c30ff4924bf0bf082ff0c30104ffffe0fe0f80fbe086fc2ffffc001f7df00042003ffc0fe4924f7d03dfc4000000fe0fc0fc0041fc100403f07f06104107f1861bf
  | 3 => 0x410fd014517ffc5145145fc5fe28a28bf8a20860bf02fbeffd043f7c07df000030f7df4083fc2008708243f4300050000410630414c100002247f47100402183ffe051453ffc4fc4fc040000043f87fc6104146103f42007f461
  | _ => 0
private def lookBlocks : Nat → Nat
  | 0 => 0x80015c001d00019800000000c83e000001e00000000000301780009059118000000008400124190000000026000000003f18807000380000000000000530000d000000005100c0000000000000000000000000650000f0d00000000000101a8000b8001a00002000000000b000000000006102c2a0000012800000000dc121080514000000000000000000000310284b0240000000004000d43a00000
  | 1 => 0x3d17c000000000055000001744f10400000710000016000170001cc33000201b4000000007000000700880006c001f40000000000001801a16c230b45a0600004400000000bc1303000000001901d00000000690005603800000001480000000000001e84013800000000004d0a400000140947200036058751146b1b81f1b0760ac670007b18c6f0004c0e417110040000001800000001f0000f04700000
  | 2 => 0x3b1dc7915000000000a01e10c1509c48
  | _ => 0
private def shiftBlocks : Nat → Nat
  | 0 => 0x1110010411201300300211132a01014004343120001
  | _ => 0
private def nibbleBlock : Nat → Nat
  | 0 => 0x1501501501500002a1500002a1500000000000000000000000055555555000001501501501500002a1500002a1500000000000000000000000000000000000001401401401400002814000028140000000000000000000000005555555500000140140140140000281400002814000000000000000000000000000000000000011011011011000022110000221100000000000000000000000055555555000001101101101100002211000022110000000000000000000000000000000000000100100100100000201000002010000000000000000000000000555555550000010010010010000020100000201000000000000000000000000000000000000000500500500500000a0500000a0500000000000000000000000055555555000000500500500500000a0500000a0500000000000000000000000000000000000000400400400400000804000008040000000000000000000000005555555500000040040040040000080400000804000000000000000000000000000000000000001001001001000002010000020100000000000000000000000055555555000000100100100100000201000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x420420420420000814200008142000000000000000055555555aaaaaaaa00000020020020020000010200000102000000000000000055555555aaaaaaaa00000420420420420000814200008142000000000000000000000000aaaaaaaa00000020020020020000010200000102000000000000000000000000aaaaaaaa000004204204204200008142000081420000000000000000555555550000000000000020020020020000010200000102000000000000000055555555000000000000042042042042000081420000814200000000000000000000000000000000000000200200200200000102000001020000000000000000000000000000000000000400400400400000804000008040000000000000000055555555aaaaaaaa00000000000000000000000000000000000000000000000055555555aaaaaaaa00000400400400400000804000008040000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaaa0000040040040040000080400000804000000000000000005555555500000000000000000000000000000000000000000000000000000000555555550000000000000400400400400000804000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xa80a80a80a8000054a8000054a80000000000000000aaaaaaaa0000000000000a00a00a00a0000050a0000050a00000000000000000aaaaaaaa00000000000008808808808800004488000044880000000000000000aaaaaaaa00000000000008008008008000004080000040800000000000000000aaaaaaaa0000000000000a80a80a80a8000054a8000054a80000000000000000000000000000000000000a00a00a00a0000050a0000050a00000000000000000000000000000000000000880880880880000448800004488000000000000000000000000000000000000080080080080000040800000408000000000000000000000000000000000000002802802802800001428000014280000000000000000aaaaaaaa00000000000002002002002000001020000010200000000000000000aaaaaaaa00000000000000800800800800000408000004080000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000028028028028000014280000142800000000000000000000000000000000000002002002002000001020000010200000000000000000000000000000000000000080080080080000040800000408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x3333000000000000000f0000000f000000ff000000ffffff00000000000000002222000000000000000c0000000c000000ff000000ffffff00000000000000003333000000000000000f0000000f000000f0000000fff00000000000000000002222000000000000000c0000000c000000f0000000fff00000000000000000003333000000000000000f0000000f0000000f000000000fff00000000000000002222000000000000000c0000000c0000000f000000000fff00000000000000003333000000000000000f0000000f0000000000000000000000000000000000002222000000000000000c0000000c0000000000000000000000000000000000001111000000000000000300000003000000ff000000ffffff00000000000000000000000000000000000000000000000000ff000000ffffff00000000000000001111000000000000000300000003000000f0000000fff00000000000000000000000000000000000000000000000000000f0000000fff000000000000000000011110000000000000003000000030000000f000000000fff000000000000000000000000000000000000000000000000000f000000000fff000000000000000011110000000000000003000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x30030030030000f0000000f00000ff00ffffff000000000000000000000000002002002002000060000000600000ff00ffffff000000000000000000000000001001001001000090000000900000ff00ffffff000000000000000000000000000000000000000000000000000000ff00ffffff0000000000000000000000000030030030030000f0000000f00000f000fff000000000000000000000000000002002002002000060000000600000f000fff000000000000000000000000000001001001001000090000000900000f000fff000000000000000000000000000000000000000000000000000000000f000fff0000000000000000000000000000030030030030000f0000000f000000f00000fff0000000000000000000000000020020020020000600000006000000f00000fff0000000000000000000000000010010010010000900000009000000f00000fff0000000000000000000000000000000000000000000000000000000f00000fff0000000000000000000000000030030030030000f0000000f0000000000000000000000000000000000000000020020020020000600000006000000000000000000000000000000000000000001001001001000090000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xccccc00c00c00c00ff000000ff000000000000000000000000000000000000008888c00c00c00c00fc000000fc000000000000000000000000000000000000004444c00c00c00c00f3000000f3000000000000000000000000000000000000000000c00c00c00c00f0000000f000000000000000000000000000000000000000cccc8008008008006f0000006f0000000000000000000000000000000000000088888008008008006c0000006c0000000000000000000000000000000000000044448008008008006300000063000000000000000000000000000000000000000000800800800800600000006000000000000000000000000000000000000000cccc4004004004009f0000009f0000000000000000000000000000000000000088884004004004009c0000009c0000000000000000000000000000000000000044444004004004009300000093000000000000000000000000000000000000000000400400400400900000009000000000000000000000000000000000000000cccc0000000000000f0000000f0000000000000000000000000000000000000088880000000000000c0000000c0000000000000000000000000000000000000044440000000000000300000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0
private def part (n width i : Nat) := (n >>> (width*i)) % (2^width)
private def wordIndex (w : Nat) : Nat :=
  let b := w % 43
  let v := part (shiftBlocks (b/128)) 4 (b%128)
  let p := (w % 269 + v) % 269
  part (lookBlocks (p/128)) 10 (p%128)
private def word (i : Nat) : Nat :=
  let u := part (wordBlocks (i/32)) 24 (i%32)
  (List.range 6).foldl (fun n g => n ||| part (nibbleBlock g) 256 (part u 4 g)) 0
private def rawKey (ws : List Nat) : Nat :=
  let pair := ws.foldl (fun (a : Nat × List Nat) w =>
    let i := wordIndex w
    if i < 10 then (a.1 ||| (1 <<< i),a.2) else (a.1,ins (i - 10) a.2)) (0,[])
  let head := pair.2.foldr (fun i n => (n <<< 10) + i) 1
  (head <<< 10) + pair.1
private def highWords : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then [] else word (10 + n % 1024) :: highWords fuel (n >>> 10)
private def unpack (n : Nat) : List Nat :=
  let hot := ((List.range 10).filter (fun i => n.testBit i)).map word
  (hot ++ highWords 12 (n >>> 10)).foldr ins []
private def codec : Codec := ⟨rawKey,unpack⟩
private def s4_0 : Table :=
  (.page ⟨0x45601c28,3,1,0x0⟩)
private def layer4 : Table := s4_0
private def s5_0 : Table :=
  (.page ⟨0x115878,3,17,0x283fd9bfebfefed17ffc08fc45ffefff0a86082c08ea403f9bfc9dc0780b7c813f0ffc8b80f80b6a713ffffffe11ff7c0809020d3d8ffcff803fff9f03fffff0fc0b69507ffff840493bad298⟩)
private def layer5 : Table := s5_0
private def s6_0 : Table :=
  (.node 0x43801e0e (.page ⟨0x10a19a,2,35,0x37782421fa455ff621a7ffa7f65fca6ba1ff3cbee196c0efa17fd7eddffe87f8e6a87bdba3be87ff62b90f841bfa8fff21a1df47fef19b12f8b0ffbe7f219e222e43e3bc8a48c3d7a5b02e6e83ffcfb9f43e1ff14⟩)
    (.node 0x1024020050a (.page ⟨0x44100878,3,30,0x6fa4080ec030bfe80809001bfff814080ef18040203ffbfffef0c80bfff9060100f2083ccbff7e07ff29e3fe5ee01c089cf3ff6c1048089af06809ecf048086f73fc1f110901ffd7fdf8b2fe63fc9fc27b1⟩)
    (.page ⟨0x10300200114,2,40,0x3a11df307ffffffd783ffbfffe223fe7ff8ca428421180ff6ffe92d2210fffc28437bd0a03fffff81ffeffff4e1ffbfff918affffffffc96109fac3f7bfe9c341837780c2189d1b085f990ffff9e50ffc3ff86227fe43ff7f121c218e58d086e9824213bc903fd3fec7fa184217c1a119c70fc0efa1ffffff430842df3ffdfffe315ff1ffffd41c2108dc9084215⟩)))
private def s6_1 : Table :=
  (.node 0x119c0500051 (.page ⟨0x10900100121,3,32,0xbfcffe8c82483c086c703febff9992bfdffe080048080a0802c82c08ea013fdfff8f503ffbff8eb03c087a303fec080f80bffbfeeed0280908d13fdfff0d103fbc08fad07c08e8203fdfffb89028086f74080ef03fdbff89a03fdbfeff201bff79617fec088d202c08cae03ffffebc001808ffd0ffdffefe5408cd53ff3bb01808ffd0481808dc44080ef⟩)
    (.page ⟨0x4060100100041,3,28,0x7fdffec080de06a0a081bfffa204bfeffebff8fd01dfffffffffe85ffffffffff9209081c0889a0c81808fba7fcbfeffefc207fefff0c22081808fbe081ffc808080873ff7fdfff0e20280908d07ffffffb41fffffbff0dd0880c098803ff7fffff7c1208480c0809a1f3fffffffffff07ffc08fb91ff7ffffefcf0c818088c02080808080bc0782208080c080c3⟩))
private def layer6 : Table := (.node 0x108c0f01c29 s6_0 s6_1)
private def s7_0 : Table :=
  (.node 0x4030091e (.page ⟨0x10499b,3,39,0x40879060100f06bb2017010601013fffef403008060203fff998f001fe9a3ffd09e70f8809b6449b22a11e2f9428dc08b517bd0fa220dd020e06f4409c208003⟩)
    (.node 0x40a0151d (.page ⟨0x40400996,2,37,0x1788861084244b7063bc8a37fb12b1fd825f0ffcf5025f8bc45ffa5e63c6097c0f11163e1c40901403012883ae838208307fe17e1fd93e32480a0ffdf3f⟩)
    (.page ⟨0x40c00135,2,37,0x25f0bc507dc1eb00c1701e1f0ab203b8477bbf03be83ff5efc0f84e7f3e1f1fd90ffb0845c1be36189dffa532bd403037c301ffabfc0f6d1ee8⟩)))
private def s7_1 : Table :=
  (.node 0x41e03c78 (.page ⟨0x4120064b,3,40,0x3fce10b02006e808f8109006fa7fcfd51ffd0fe97fcfa21ffd08ef3fa7fd3fd9f5569c3ffeff28ec06fa3f8f9527c52b84770ec13f89e91e810e07f20e2fa37801bff4fd09f41011af05030eb906cf⟩)
    (.node 0x42901a4b (.page ⟨0x41f01076,2,34,0x4fa868e45fdda577fe4e6420bdf833ac1c883ff694893e0fb44fa868e4308439225be3be9fcacf01ff3cbee196c0efa0fffbf4877d3fd8869ffe9fd97f7f3d927c1f681827b4⟩)
    (.page ⟨0x42a00427,3,40,0x381fb87fc49a08bc1bb8408db93fe2831ffd08ef06fa3fc08a10901ffd08ef3f9b9808f8438808f80c907db3c401a7f11c9048801ab10e0180a7fe3fb9f00fd210802fe6103fd4be04800fe01010038108ef0480⟩)))
private def s7_2 : Table :=
  (.node 0x4480fc2b (.page ⟨0x4370312c,2,30,0x13fe83fb3d59908e837f59f6c66c6deec18534fff7116ef028437acbfdaf485fe6a5027f967f6fb81fb24460fff5ffc4be4be03a8bfda94c93e0fb47ffa2ffe9488ed825f088c03fece11⟩)
    (.node 0x10140400856 (.page ⟨0x44b00465,3,37,0x108140808003ffffefff408790700781014080ef048080808004808080812083cabfdf817fdd98408c9e06be888002a8803fe6ca4088ea02bde8d21001a7e27dcfc902d08668813fd8c83cefb102e0830fff7feff120ca40a08003a13ff3bb7cf7ef02c8f0389f1ff0⟩)
    (.page ⟨0x10180100061,3,39,0x60181c8803f23fe7ee0781100c0308e07ffc99408be903fdbfd4d64097fd13c9303feecf300808e707823fed970380601f408481078803febfe4b320823fe7fe0781088f70080180808106fa3ffd8d03e2⟩)))
private def s7_3 : Table :=
  (.node 0x102c0a00c39 (.page ⟨0x10200600c4b,3,37,0x7fffd0408080300c0202103fffc001c087e11f0fe803fcffd8d5034086f618fa7fe7964088f64087874088e907f803fdffe887037ff7d02087033feeff4080f8408490408be60303fcffd8d606e8099816ea3fdfde08f8⟩)
    (.node 0x10380d01617 (.page ⟨0x10300400075,3,39,0x13f11003807ffca510101810103ffff43fec8a408af80180809014d0383febf4408f8108ef03fcbfefbf0709073ff0b5073ffbd303f001c086ff01808ffd03fdbfd5ac1bb83fff907f408cd53ff2bc770801808ffd0fe1⟩)
    (.page ⟨0x103c0200254,3,40,0x4c0938615887ffaf00803fdbff09f4080900180809001808ffc0103fafff8f0103ffff0107fffae102f107fefff1ff006fa028080dc3f01ffffb13f03faffc3fc3ff88023f40c997ff3b9020bf94080bc1e3ff39d1e0201808fdd1e01808c82⟩)))
private def s7_4 : Table :=
  (.node 0x10601400031 (.page ⟨0x104c0500051,2,39,0x90c7ff3de45ffef360c214dd1ffdd78ac607fbfffc9707ffda121c219ff83014219de9ffbfec81ffbfff2331fe5ffda901c211f65ff80efa0ffdccf4ff822101fffffe9ff843effc077d07fee6aa19db428421580f83ffffba0f83fcbfee464fff7b10fe0384213c91ffef661fc0908d211⟩)
    (.node 0x10ac0100045 (.page ⟨0x10680600643,3,40,0xffdbfff840bffbfe99601c086d907fcbff99901bff7960180809015887ffaf503fcbff8bd01bff7964089b403fdffffa602bff7a601808ffd0bfcbff98d101001bff6f6018080901588408bf63feeff01c090f103fcbfdfc2408cd53ff3bb01808ffd03fcffe8b917817fe8d14097bd4088c34087f601bfff814080ef03faffe7f4028080ca03a14088c3⟩)
    (.page ⟨0x10ac0500045,3,40,0x38808080a01023feffffd37ffffd0880bff0bc0881c092ff01c083b80ffabfd9ad27b10881fff897100380988001fffff003f9bfe8da01bfffbe04858097e803fbbfd8d41081c08fe010838098880ffdbff7dc03fdffe0bc3fffc30be9fffffe0495c080b702c0a88001fffff003f9ffaf8128de01c080b902c0a7c807fbbfebaf03c0808801c083b80ffebff9c904818097bc07febfff900180808003fdffd9b402c0a7c8⟩)))
private def layer7 : Table := (.node 0x43601455 (.node 0x411034b7 s7_0 s7_1) (.node 0x102005010c3 s7_2 (.node 0x10480f01a58 s7_3 s7_4)))
private def s8_0 : Table :=
  (.node 0x1019bb (.page ⟨0x1001a7,1,39,0x323893862bbc321be432390c8644f3bf432190cb744f191d92a90c8f9577ea43748648e43239f67a1c9e⟩)
    (.node 0x10612f (.page ⟨0x1019cb,2,39,0xef10c074f9378369c7be94417325f5c783e20270f181fb0189c7ec9fe270ef213847f744168c7c80e0c24203ed030⟩)
    (.page ⟨0x10652f,2,40,0x3078ef90fa4fffb1d1403691e083087fffa77d6090f121015a04840908403e80bfc80a7280e9044201eea0f94058ec0307c241f0a7da323c1fe0185e0271ef80c07fe1bce⟩)))
private def s8_1 : Table :=
  (.node 0x405010d7 (.page ⟨0x40300057,3,40,0x601808801003f11003f0048f048003f81002f2601806023fe7de101006e11701070107ef70083ff491038060100f07f02006da78061010⟩)
    (.node 0x407010e7 (.page ⟨0x406002d3,2,39,0xe0816201c40901c0300da228060f087d015fe284038c07921c1067fb94e0ed80e0841ff0181601830301dea2b7c306103e80738⟩)
    (.page ⟨0x4070141f,2,40,0x1464bd46d1b465f7461e8c3de8c77b8dfed6a45af10420ff8140b06068c0e227f6c507fb13a07d41578280601cc09014030⟩)))
private def s8_2 : Table :=
  (.node 0x40b00c7d (.page ⟨0x4090164b,2,40,0x1384e117f01403e80efa7f793aa21f363c1807721403e10ed624f4180bc180601c443e90b1d140369120383877d3fd285c5080cd4e8da3⟩)
    (.node 0x40d03076 (.page ⟨0x40b010f3,2,39,0x7de8e3e4d14a1cd4c06270fb271da04c64e9386f9266070f7277f792d0f9335361c44ff2fa21fc076c1ee834729b68ff7fa7cd1ab00c03f80ed8⟩)
    (.page ⟨0x40d03256,3,40,0x1e020e13d4020bf91e0fe904803f93be111003e004f7138a24de10281003b83806e808c02018101002c9370108b720182003a83806fa3f9ccf10⟩)))
private def s8_3 : Table :=
  (.node 0x4130064b (.page ⟨0x40f01c2f,3,40,0x403dc0406f601bf8ccb1003e004901003e005881003e033f03f03b13f0fb1102f100bd13f03a13f06bb3f3fa4bc1010089c1003f00bd2021e089c0203fe⟩)
    (.node 0x4170046e (.page ⟨0x41300c57,2,40,0x77d3ff6cd9fbefb619538180f710c03e80a300c03e822795e6c7c3f980c1fbfea83b6a81fc0fba0602e0605ed07c0fa03be9fcc4243e4593e8f93452e435781fd0fee1184⟩)
    (.page ⟨0x4170066e,3,40,0x37f910bd03d303f00fcf7c03e40bf01ff006fa7c3ed4ce1027e91003e00c97100fe91003e0288f03e41c9c100c9003e006fa403fafb9148e10d01003f006e808f810100bf0⟩)))
private def s8_4 : Table :=
  (.node 0x41d0161f (.page ⟨0x41904e63,2,40,0xc0b5c12f80c039892df140b5d3fbea6893e0fb40c13da1a397fa3a88607e4893e0fb425f8182ef125be3be9fdc520a8791580601fc0fe806018071125befd5a5c5f302ae03e807b8⟩)
    (.node 0x427028ad (.page ⟨0x420000e5,3,38,0x100fd2108008fc208006ea1001bfd8fa06e808f8109006fa7fd5d2048006e808f81010038108ef048006fa3fc4a61bb808f8100c80048006fa3fb0a824de048006e808f820038113e9⟩)
    (.page ⟨0x42c000d5,3,36,0x5bff8bf0380dc8a01bff0a00e0ff20e02bfffe21e10803fbee5189f08fc01bfc7d327cf10d07fbef7038098b9188010d00e0ff20e7fdfa21e20a21e0fe21e3fb7a2101fd208fc208006ea10⟩)))
private def layer8 : Table := (.node 0x409010fb (.node 0x4020066e s8_0 s8_1) (.node 0x40f01a79 s8_2 (.node 0x41904c73 s8_3 s8_4)))
private def s9_0 : Table :=
  (.node 0x10167f (.page ⟨0x5af,3,22,0x1010100ad00804f80380107010100be010101006d8103ff9e8103010⟩)
    (.page ⟨0x101acf,3,39,0x39890289007f054a0108033e01054e010100ae010100cf01007f01017f01007b007c81020d8020e1017e010100fa01007b1101007ef200ff010⟩))
private def layer9 : Table := s9_0
private def tab : Nat → Table
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | _ => .empty
open SharedSigned734.StockSymmetry734
private def grid : TightRectangle734.Grid := ⟨[0x55555555,0x5555555500000000,0xaaaaaaaa,0xaaaaaaaa00000000,0xf000000000fff0000000000000000,0xf0000000fff0000000000000000000,0xf00000fff0000000000000000000000,0xf000fff0000000000000000000000000],[0x10010010010000020100000201,0x40040040040000080400000804,0x100100100100000201000002010,0x400400400400000804000008040,0x20020020020000010200000102,0x80080080080000040800000408,0x200200200200000102000001020,0x800800800800000408000004080,0x11110000000000000003000000030000,0x2222000000000000000c0000000c0000,0x1001001001000090000000900000,0x2002002002000060000000600000,0x44440000000000000300000003000000,0x88880000000000000c0000000c000000,0x4004004004009000000090000000,0x8008008008006000000060000000]⟩
private def scan := guardWalk (TightRectangle734.veto grid) (orient symmetryMask) (compactSkip tab codec)
private theorem nonOverlap : symmetryMask &&& (symmetryMask >>> 1) = 0 := by decide +kernel
private theorem fixesGoal : cross symmetryMask M60 = M60 := by decide +kernel
private theorem fixesFull : cross symmetryMask M2 = M2 := by decide +kernel
private theorem rootCoverage : roots.all (fun s => reps.contains (orient symmetryMask s)) = true := by decide +kernel
private theorem ps4_0 : s4_0.proven codec (scan 3) = true := by decide +kernel
private theorem ps5_0 : s5_0.proven codec (scan 4) = true := by decide +kernel
private theorem ps6_0 : s6_0.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_1 : s6_1.proven codec (scan 5) = true := by decide +kernel
private theorem ps7_0 : s7_0.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_1 : s7_1.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_2 : s7_2.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_3 : s7_3.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_4 : s7_4.proven codec (scan 6) = true := by decide +kernel
private theorem ps8_0 : s8_0.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_1 : s8_1.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_2 : s8_2.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_3 : s8_3.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_4 : s8_4.proven codec (scan 7) = true := by decide +kernel
private theorem ps9_0 : s9_0.proven codec (scan 8) = true := by decide +kernel
private theorem ready4 : (tab 4).proven codec (scan 3) = true := ps4_0
private theorem ready5 : (tab 5).proven codec (scan 4) = true := ps5_0
private theorem ready6 : (tab 6).proven codec (scan 5) = true := (atNode ps6_0 ps6_1)
private theorem ready7 : (tab 7).proven codec (scan 6) = true := (atNode (atNode ps7_0 ps7_1) (atNode ps7_2 (atNode ps7_3 ps7_4)))
private theorem ready8 : (tab 8).proven codec (scan 7) = true := (atNode (atNode ps8_0 ps8_1) (atNode ps8_2 (atNode ps8_3 ps8_4)))
private theorem ready9 : (tab 9).proven codec (scan 8) = true := ps9_0
private theorem valid (k : Nat) : (tab (k+1)).proven codec (scan k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => exact ready4
        | succ k =>
          cases k with
          | zero => exact ready5
          | succ k =>
            cases k with
            | zero => exact ready6
            | succ k =>
              cases k with
              | zero => exact ready7
              | succ k =>
                cases k with
                | zero => exact ready8
                | succ k =>
                  cases k with
                  | zero => exact ready9
                  | succ k => rfl
private theorem work : reps.all (fun x => !scan 9 x) = true := by decide +kernel
theorem floor (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents truth C) : 11 ≤ C.size := by
  have h := rootsByRectOrbit grid symmetryMask nonOverlap fixesGoal fixesFull tab codec valid 9 roots reps rootCoverage work
  by_contra! b
  apply refuteMaskedSamplesLive 10 10 truth ZeroColumn734.masked rows pins (by decide +kernel) _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h C _ (by omega) (ZeroColumn734.masked812129 (ZeroColumn734.floor104753 TwinMinor12889.lower QuickFloor13849.lower) C hf hr (by omega))
  · intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    simp [ZeroColumn734.masked]
  · intro g hg
    exact ⟨(hf g hg).1,(hf g hg).2,by simp [NT]⟩
end JointOrbit812129

namespace JointOrbit3672369
open SharedSigned734
local instance : Geometry where
  width := 136
  goal := 0xffffffffffffffffffffffffffffffffff
  pivot := 0x10000000000000000000000000000000000
  full := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  negative := 0xffffffffffffffffffffffffffffffffff0000000000000000000000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth (i : Fin 5) (j : Fin 5) := Nat.testBit 3672369 (5*i.val+j.val)
def rows : List (Fin 5 × Fin 5) := [(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,0),(4,0),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(0,4),(4,1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(2,1),(3,4),(1,0),(1,3),(0,1),(4,4),(0,2),(4,2),(0,3),(4,3),(1,1),(1,4),(1,2),(1,2),(1,4),(1,1),(2,0),(3,0),(2,2),(3,2),(2,3),(3,3),(2,4),(3,1),(3,0),(2,0),(3,1),(2,4),(3,2),(2,2),(3,3),(2,3),(4,2),(0,2),(4,3),(0,3),(4,4),(0,1),(0,1),(4,4),(0,2),(4,2),(0,3),(4,3),(1,1),(1,4),(1,2),(1,2),(1,4),(1,1),(2,0),(3,0),(2,2),(3,2),(2,3),(3,3),(2,4),(3,1),(3,0),(2,0),(3,1),(2,4),(3,2),(2,2),(3,3),(2,3),(4,2),(0,2),(4,3),(0,3),(4,4),(0,1),(0,1),(4,4),(0,2),(4,2),(0,3),(4,3),(1,1),(1,4),(2,0),(3,0),(2,2),(3,2),(2,3),(3,3),(2,4),(3,1),(0,1),(4,4),(0,2),(4,2),(0,3),(4,3),(1,1),(1,4),(2,0),(3,0),(2,2),(3,2),(2,3),(3,3),(2,4),(3,1),(0,1),(4,4),(0,2),(4,2),(0,3),(4,3),(1,1),(1,4),(1,2),(1,2),(1,4),(1,1),(2,0),(3,0),(2,2),(3,2),(2,3),(3,3),(2,4),(3,1),(3,0),(2,0),(3,1),(2,4),(3,2),(2,2),(3,3),(2,3),(4,2),(0,2),(4,3),(0,3),(4,4),(0,1),(1,2),(1,2)]
def pins : List Nat := [0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000]
def roots := pins.sublists.filter (okRoot 10)
def symmetryMask : Nat := 0x15555555555555555555555555555555551555555555555555555555555555555555
def reps : List (List Nat) := [[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000]]

open CompactSearch734
private def wordBlocks : Nat → Nat
  | 0 => 0x8c6318ffe0fffe8fa11f0001f07fe0003e007d4a52940003ff4a52948c6318fe0f8002f8842087e10a3e8423e8421084211f423e844210fc03f0843f842101085f1084217e10fc20007c00421084084210800003f0842100001f07c000002108420f8000
  | 1 => 0x8ffc00400000241f1084284250823e847def7bdf8c7f18f8421084214844010009fa529084610fc0200318c6302f885ff801f003e0f82f7bdee94fd29fffe0ffe1f8400002000ffffff7bdef7fe0000001001def7bdfffff0001ff825294a4007c1f
  | 2 => 0x1fc631fbdff7a31fc62afa94a423e8fa94a57e3084201003e01086210c4210820003ff4a529ef7a0ef7bde80210042000001087e90fe12841085210318fe318c63f8020003de07bd7b82f708421ffd0847ff8c630007d000843f083e04011ffa11ffa108
  | 3 => 0xfa94a57e529485f17c41f852147d284741def528423e8425084a10844610fc000060029085ffc21f87c1fffc1f0800f781ef05ef7b81ef7bfe85210217c42
  | _ => 0
private def lookBlocks : Nat → Nat
  | 0 => 0x1bc4f000000700c00000000000006b198360e80011c000b8001a000000001b0001a41f1700000000040000fc000000005c72000000006100062000000000000000000000d400100001c4000000006c00000000b4001b4000c400000000000002c2608c000c0390440000065034250000000000000000000000000000030280000000104381502700042000140000000000038001cc00124000c8000680016000
  | 1 => 0x60240f0a000088001441e1182f0cc501284b1a8000b000174000005e0007019c5f020560f4001900212024000000002a00045130130ec5a15c0000000000000006e000011342916c180f0000582b148150dc00048000000010c601380000000000000000018c050000400000084530000000000000000004401c1d064000f80015400000000005908034
  | _ => 0
private def shiftBlocks : Nat → Nat
  | 0 => 0x21240a02031028501102300020007500031140002
  | _ => 0
private def nibbleBlock : Nat → Nat
  | 0 => 0x2a000001500150015a80000056a000001500000000000000000000000001555555552a000001500150015a80000056a000001500000000000000000000000000000000000a000001400140014280000050a000001400000000000000000000000001555555550a000001400140014280000050a0000014000000000000000000000000000000000028000001100110011a0000004680000011000000000000000000000000015555555528000001100110011a0000004680000011000000000000000000000000000000000008000001000100010200000040800000100000000000000000000000000155555555080000010001000102000000408000001000000000000000000000000000000000002200000050005000588000001620000005000000000000000000000000015555555522000000500050005880000016200000050000000000000000000000000000000000020000004000400040800000102000000400000000000000000000000001555555550200000040004000408000001020000004000000000000000000000000000000000020000000100010001800000006000000010000000000000000000000000155555555200000001000100018000000060000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015555555500000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xc00000b4000400040000002d0000000b404000000000000ffff55555555400000000c00000b4000400040000002d0000000b404000000000000ffff00000000000000000c00000b4000400040000002d0000000b400000000000000000055555555400000000c00000b4000400040000002d0000000b400000000000000000000000000000000000c0000030000000000000000c00000003004000000000000ffff55555555400000000c0000030000000000000000c00000003004000000000000ffff00000000000000000c0000030000000000000000c00000003000000000000000000055555555400000000c0000030000000000000000c0000000300000000000000000000000000000000000000000084000400040000002100000008404000000000000ffff5555555540000000000000084000400040000002100000008404000000000000ffff00000000000000000000000840004000400000021000000084000000000000000000555555554000000000000008400040004000000210000000840000000000000000000000000000000000000000000000000000000000000000000004000000000000ffff5555555540000000000000000000000000000000000000000004000000000000ffff000000000000000000000000000000000000000000000000000000000000000000005555555540000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x2014800180018000080520000201480955555555ffff000000000000000000000000201480018001800008052000020148015555555500000000000000000000000000002010000100010000080400000201000955555555ffff000000000000000000000000201000010001000008040000020100015555555500000000000000000000000000000004800080008000000120000000480955555555ffff000000000000000000000000000480008000800000012000000048015555555500000000000000000000000000000000000000000000000000000000000955555555ffff000000000000000000000000000000000000000000000000000000015555555500000000000000000000000000002014800180018000080520000201480800000000ffff000000000000000000000000201480018001800008052000020148000000000000000000000000000000000000002010000100010000080400000201000800000000ffff000000000000000000000000201000010001000008040000020100000000000000000000000000000000000000000004800080008000000120000000480800000000ffff000000000000000000000000000480008000800000012000000048000000000000000000000000000000000000000000000000000000000000000000000800000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xa9560005600560002a5580000a9560000000000000000000000000000000000000008952000520052000225480000895200000000000000000000000000000000000000029460004600460000a5180000294600000000000000000000000000000000000000009420004200420000250800000942000000000000000000000000000000000000000a116000160016000284580000a116000000000000000000000000000000000000000811200012001200020448000081120000000000000000000000000000000000000002106000060006000084180000210600000000000000000000000000000000000000001020000200020000040800000102000000000000000000000000000000000000000a8540005400540002a1500000a8540000000000000000000000000000000000000008850000500050000221400000885000000000000000000000000000000000000000028440004400440000a1100000284400000000000000000000000000000000000000008400004000400000210000000840000000000000000000000000000000000000000a014000140014000280500000a0140000000000000000000000000000000000000008010000100010000200400000801000000000000000000000000000000000000000020040000400040000801000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x54a8000a800a8000152a0000054a80002aaaaaaaa0000000000000000000000000005028000280028000140a0000050280002aaaaaaaa00000000000000000000000000044a0000a000a000011280000044a00002aaaaaaaa000000000000000000000000000402000020002000010080000040200002aaaaaaaa000000000000000000000000000148800088008800005220000014880002aaaaaaaa000000000000000000000000000100800008000800004020000010080002aaaaaaaa000000000000000000000000000048000080008000001200000004800002aaaaaaaa000000000000000000000000000000000000000000000000000000000002aaaaaaaa00000000000000000000000000054a8000a800a8000152a0000054a80000000000000000000000000000000000000005028000280028000140a00000502800000000000000000000000000000000000000044a0000a000a000011280000044a000000000000000000000000000000000000000040200002000200001008000004020000000000000000000000000000000000000000148800088008800005220000014880000000000000000000000000000000000000001008000080008000040200000100800000000000000000000000000000000000000004800008000800000120000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x50000028002800281400000a05000002800000000000000000aaaaaaaaaaaaaaaaa050000028002800281400000a05000002800000000000000000aaaaaaaa800000000050000028002800281400000a05000002800000000000000000000000002aaaaaaaa050000028002800281400000a0500000280000000000000000000000000000000000040000020002000201000000804000002000000000000000000aaaaaaaaaaaaaaaaa040000020002000201000000804000002000000000000000000aaaaaaaa800000000040000020002000201000000804000002000000000000000000000000002aaaaaaaa04000002000200020100000080400000200000000000000000000000000000000000010000008000800080400000201000000800000000000000000aaaaaaaaaaaaaaaaa010000008000800080400000201000000800000000000000000aaaaaaaa800000000010000008000800080400000201000000800000000000000000000000002aaaaaaaa01000000800080008040000020100000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000aaaaaaaa800000000000000000000000000000000000000000000000000000000000000000002aaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x10000000200020002400000009000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020002000240000000900000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000200024000000090000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000200020002400000009000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020002000240000000900000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002000200024000000090000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000200020002400000009000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020002000240000000900000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0
private def part (n width i : Nat) := (n >>> (width*i)) % (2^width)
private def wordIndex (w : Nat) : Nat :=
  let b := w % 41
  let v := part (shiftBlocks (b/128)) 4 (b%128)
  let p := (w % 239 + v) % 239
  part (lookBlocks (p/128)) 10 (p%128)
private def word (i : Nat) : Nat :=
  let u := part (wordBlocks (i/32)) 25 (i%32)
  (List.range 7).foldl (fun n g => n ||| part (nibbleBlock g) 272 (part u 4 g)) 0
private def rawKey (ws : List Nat) : Nat :=
  let pair := ws.foldl (fun (a : Nat × List Nat) w =>
    let i := wordIndex w
    if i < 10 then (a.1 ||| (1 <<< i),a.2) else (a.1,ins (i - 10) a.2)) (0,[])
  let head := pair.2.foldr (fun i n => (n <<< 10) + i) 1
  (head <<< 10) + pair.1
private def highWords : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then [] else word (10 + n % 1024) :: highWords fuel (n >>> 10)
private def unpack (n : Nat) : List Nat :=
  let hot := ((List.range 10).filter (fun i => n.testBit i)).map word
  (hot ++ highWords 12 (n >>> 10)).foldr ins []
private def codec : Codec := ⟨rawKey,unpack⟩
private def s6_0 : Table :=
  (.node 0x104c0300868 (.page ⟨0x117a8e,3,20,0x4088c523fdffe49d088180a0807ffffc0480c080872097d4fffbd008fffffe08983fe6b518dd05fffcfd01bfb08040d0833fafe5509f03bfafdb509f02ffcfff0492babf80⟩)
    (.page ⟨0x1080070000b,3,40,0x208880c08fd601bff7ffbff0e21fffffffffe002fff080c090bf018087ffbff7d940808f08980fffffff817ffbffbff8e408818088a10280fda7fdffe79b63fec098cc0482bfefb41080c090dd07fcbfffef0ffffff7eb0898048080808403bffe9207fbffd1f50180b0801482fffe8503fcffe1e30180809f018086e34087fc07fdbff0c420c83ff7eb3fe7ec02809fbc03fbffd0ef01808fb820c87fdfd7018086e31880c088f808b407fe8088a9⟩))
private def layer6 : Table := s6_0
private def s7_0 : Table :=
  (.node 0x4070024b (.page ⟨0x104e4b,3,40,0x201c083fdfc00ffc10bc083ff7e02007f8083fe6a318dd3fef9f10e33ffffa40808403fff9d48b088203cc0cd316f834f813f073ec1c92079214e44899189f07e4088437fa082fb70817080198bc⟩)
    (.node 0x41202a86 (.page ⟨0x4070028b,3,40,0x18c308807feffd07fb37bd01bfafe27e4fa17e7ff6ed1f3fc8d50807f803050798700ef807fa189e3fc8c52fa42007f83fe0a707fa0807fa0fdc700f083ff5e42001a0300807a0⟩)
    (.page ⟨0x41300417,3,40,0x89107b67e079a3fabf718c337dc3fcc9c08108023d80803f4083facd9085097083ffefc3fafdf18c337dc3eecb353f83fdc037fc8d83fe79d18c302ffabf108806fde08912006982001dc011f⟩)))
private def s7_1 : Table :=
  (.node 0x42c01065 (.page ⟨0x4230020f,2,39,0xffe0e74247087fa1db921324787be07ed92317f396fb2100feb83f8f7f3fd8b70909923c3df07ff093a12387f6fe9a290447e7be07eda29524701ff6d0ea0bec8771920dfaa05fee2b81623f⟩)
    (.node 0x43a0001f (.page ⟨0x42d00283,3,40,0x7fb7a328960ffc3dbff2709e48807ffe10c53d87bd01e880088008807ec73fc1b6289607eb08913fc7d23ec608983fb9a646de7fb0e910c00883089c16e318dd3ea0b50190bc2fd720a97defd10fea689844a5509f3f9ee6609e⟩)
    (.page ⟨0x43a00437,3,40,0x1f9707eb3ccf8702e8b858863fc0de0f8211fc3fdf9a36923fd293109f0ef8028080fa07eb089108b43d9da60280fc308211fc3dbd8601c08c0198827fd28737c708983fe8a1089108b43d9af60298bb3ef4ac488078933e9fe468984187e008b4⟩)))
private def s7_2 : Table :=
  (.node 0x101003000a4 (.page ⟨0x44c010a3,3,40,0x3ffea103fffff9db069f0801d92087cfffe0c54080807fcecd01c0cd883fd4b40ef83fe8f737dc3ff6dc3fe1c801bdd8af428fc4109f0ef83db0fc029bc1509f3d84e72fe242c8863d889802fc973fc39d109f16e33fd8f6109f16e33fd9b6109f0ef83fe0e9109f0ef8⟩)
    (.node 0x10180501047 (.page ⟨0x10140100017,2,39,0x32707fedd910fd3403e09e7e24201841ffbcfe68229c0c2108c47fefff395cf0422957ff73f9e0c10423fd078304507fffb90e0820a03bf0901403084234⟩)
    (.page ⟨0x101c0100113,3,40,0x7b87c02079a7c3fdfd607eb18bf3fdfbc108008ac0898083ff6f03ffff108983ff7eb0c088c0c023ffff603fdfff8df4088907ffe9b0803fdffe1c007eb0ec53fe9b018b03feed37c408eb32040808e07f8083ffff0⟩)))
private def s7_3 : Table :=
  (.node 0x10340c01025 (.page ⟨0x1024080001d,3,36,0x1bfffc00ffc08b4089803bffd947e03fcffe1a73e7fffe13e07eb7ffef803fcffe0ea08089401808fb820c83fe7a610c50898083fdfcc40a0b43fe6af4087fc4088c52007f803fcffe0e50180809f07eb4087f13ff78703fe8090ef0898⟩)
    (.node 0x10480601043 (.page ⟨0x10380200083,3,38,0x7eb7ffef81c03fcc090b201bfe8b0108008cc08803fe7be10c53fe7d007eb7ffef840888008cc088040809103fcbff7ee7fff827ff9c808b440879103fbbfe0e10ffc02bff0830ffc7ff0a307eb08917ff6e74087fc03ffffffc81808b408803ff8910880⟩)
    (.page ⟨0x10480700c58,3,39,0x4089cb089103fe8087967fff827ff1b7089108b40bf9bfff8503c080803fd8fc01808fb44098b03fe7ef108008ad3fe7d3108007fdbfe0a501808fb80420c43ff7eb3fe7ec04018086df4087fc4090dd03fdbff8d8011f7fef9b10c52003fcffff8101bfe8b01c40808307eb⟩)))
private def s7_4 : Table :=
  (.node 0x10840900095 (.page ⟨0x106c020008b,3,38,0x1ffe8a1089101c08de003ffbff199024090dd0803fcbff8ce089802bfe7b94087fc408edd0803fcbff8d2089801ffe8a110c503fefffe82207ff9a808b42001c0858c03f8bff9f70380808001bfe8b00180809f4098b003fdbfd7f51ef47ff0c420c83ff7eb3fe7ec018086e34087fc4090dd⟩)
    (.page ⟨0x10880500415,3,40,0x4087fc0bfdbff1820480ffffe304808080bc27fec096f37fff82018081fc17fefffe84018081fc0fffbfe7d303ffc096c002c0888007eabfd9b20892c087ef04808080800ffdffe0aa109f0ef8028080bf0180809f07fefffffd03ffc097a1089801ffe8a110c504808080a003fcbfdfee03c0a0860bfebfe7af028088804087fc1bfd8088b3089803bffe9203fcbff9d6089801ffefb408b420⟩))
private def layer7 : Table := (.node 0x44b0205a (.node 0x42200c7c s7_0 s7_1) (.node 0x10240700869 s7_2 (.node 0x10680601107 s7_3 s7_4)))
private def s8_0 : Table :=
  (.node 0x101eeb (.page ⟨0x100287,2,37,0x783083cf085e11841fb8280ed820fd7704841ff481cf8c80e0820e3c42f080e08442108⟩)
    (.node 0x104c7f (.page ⟨0x10226b,2,39,0x39e0787fe084247841f083c50381f7c421ec420efe20f441f281c121d41c841ef4420703efc86e1164⟩)
    (.page ⟨0x1056e5,2,40,0x3cc075a0b1ae1070b709ddc0d580f3025b81cf156c12101c781a4208bd0f00ea3427306df097a20b6d1fc1ce0bfc0b1020f1040ff64121244e83f4103f503c5f7c4⟩)))
private def s8_1 : Table :=
  (.node 0x40400de5 (.page ⟨0x40100197,2,31,0x23ba83042484475e3a038c10ffdf5643b2c104239cdf91c7effefda63f838c1044378fffe34⟩)
    (.node 0x40600597 (.page ⟨0x4050003b,2,39,0x480a01c11fc1c2047fe13a10dc21081e0eb33f82118783bc8f06103c1e70280a0280704207081df0480a04⟩)
    (.page ⟨0x4060084f,2,40,0x501df078205f90a0689f820921e16f0281201c1081c108dc0b503403c751fedf7841c28981a0182102f6890926068060c⟩)))
private def s8_2 : Table :=
  (.node 0x409018dd (.page ⟨0x4080003e,2,39,0xd00f87e90a03b61063fbcc10ff61e0c21f702807c27fa929923c24202fdc87e9e083847ed0e31444f060c73a3f238fdd1⟩)
    (.node 0x40b0207e (.page ⟨0x40901c7b,2,40,0x501fa6280e107f02484c77a0fdb246280e071c0a0de043f17f887d0277f77dd12ff1c26283a038f08fe0fd020787b4c918bfd897878a1f82⟩)
    (.page ⟨0x40b0289e,2,39,0x23f0be40908b2130f077c1fc3f6c7999fc2dd8502f8501df483d90ff433b1f8729aa43f0e505f87e1eac1e0a41e0e7a24b23ecc7e7f7feea038⟩)))
private def s8_3 : Table :=
  (.node 0x410038d6 (.page ⟨0x40e00097,2,39,0x613c0f9125fe484c7fe8fff20f343ff839d09fcbf9bb5481c0fd42070e806f2923741eb64812313d68ff43510e07ed8707f60383dae1c0ff90e073c3f83851fc⟩)
    (.node 0x41501479 (.page ⟨0x41100097,2,37,0x1ce73b7a70ff273fb8e65089e09098a03ff0f7c0fdb2462824b810fc7fc203fe5f945ff2765721e0676b078fe72160cffc0c2ff2420bb4c91aa29c⟩)
    (.page ⟨0x4150184f,2,40,0x78e80717f2f120c27f1c0729ae0380e50670701ee81e0681e0ef81ef6381e757ef9ba0ffd242088406c84091ea27c0df377f6f5b3a0184e2e1c6ae8387193f8e⟩)))
private def s8_4 : Table :=
  (.node 0x41a024bd (.page ⟨0x4180009e,2,35,0x25fe384c91e11fc1fa02ce03080fdb2462ff4f9e25fe384d1fe0f381fb648c473a3f5ce44619ffac8406c84093aa2540f070dbf03ff467be03c0c259⟩)
    (.node 0x41f0247d (.page ⟨0x41b0009f,2,39,0x1c4227a54501ff0fef25625fe88fc7e80a03be07ed9e951407fc21fe8c6e78fc3080fd01e70b9c091c21fc86f61a4201a5f83242019730fee3b54520484c91e1ef81fb648c493a1238⟩)
    (.page ⟨0x42100197,2,37,0x65724447641ff841de83f6c848c5fac43a1e4204841108061282ed374091a9c7ea078bbd092ebfd09e4348d87ed92311ce848e101ff79292f3e27a07c4c9189e9c⟩)))
private def s8_5 : Table :=
  (.page ⟨0x425038d3,3,33,0x2ffefe4109f0ef80affe78911fc01c0808301fdbd8a0280fc41e203bfc7ba3fd607eb01bfd08b20fe201dc807f87f9ff602ffaaea40803fc4109c0ee370089105e4700790707ec0c430802080⟩)
private def layer8 : Table := (.node 0x40d03139 (.node 0x11a47b s8_0 (.node 0x4070147b s8_1 s8_2)) (.node 0x417055a9 s8_3 (.node 0x42502cd3 s8_4 s8_5)))
private def s9_0 : Table :=
  (.node 0x1044f7 (.page ⟨0x6e7,2,32,0x1c70824a0c8409bc2073c209bc0877f207fc2079c2204b411016303fe9089d903ee050407087ff59c0608⟩)
    (.page ⟨0x1049d7,2,12,0x2e2d01c2f81d2081f7089607e83a038489fb1e58⟩))
private def layer9 : Table := s9_0
private def tab : Nat → Table
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | _ => .empty
open SharedSigned734.StockSymmetry734
private def grid : TightRectangle734.Grid := ⟨[0x155555555,0x55555555400000000,0x4000000000000ffff00000000000000000,0x800000000ffff000000000000000000000,0x1555555550000000000000000000000000,0x2aaaaaaaa0000000000000000000000000,0x2aaaaaaaa,0xaaaaaaaa800000000],[0x2000000010001000180000000600000001,0x200000040004000408000001020000004,0x800000100010001020000004080000010,0x8400040004000000210000000840,0xc0000030000000000000000c0000000300,0x4800080008000000120000000480,0x2010000100010000080400000201000,0x20040000400040000801000002004000,0x80100001000100002004000008010000,0x8400004000400000210000000840000,0x1020000200020000040800000102000,0x4800008000800000120000000480000,0x10080000800080000402000001008000,0x40200002000200001008000004020000,0x100000080008000804000002010000008,0x400000200020002010000008040000020,0x1000000020002000240000000900000002]⟩
private def scan := guardWalk (TightRectangle734.veto grid) (orient symmetryMask) (compactSkip tab codec)
private theorem nonOverlap : symmetryMask &&& (symmetryMask >>> 1) = 0 := by decide +kernel
private theorem fixesGoal : cross symmetryMask M60 = M60 := by decide +kernel
private theorem fixesFull : cross symmetryMask M2 = M2 := by decide +kernel
private theorem rootCoverage : roots.all (fun s => reps.contains (orient symmetryMask s)) = true := by decide +kernel
private theorem ps6_0 : s6_0.proven codec (scan 5) = true := by decide +kernel
private theorem ps7_0 : s7_0.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_1 : s7_1.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_2 : s7_2.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_3 : s7_3.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_4 : s7_4.proven codec (scan 6) = true := by decide +kernel
private theorem ps8_0 : s8_0.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_1 : s8_1.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_2 : s8_2.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_3 : s8_3.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_4 : s8_4.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_5 : s8_5.proven codec (scan 7) = true := by decide +kernel
private theorem ps9_0 : s9_0.proven codec (scan 8) = true := by decide +kernel
private theorem ready6 : (tab 6).proven codec (scan 5) = true := ps6_0
private theorem ready7 : (tab 7).proven codec (scan 6) = true := (atNode (atNode ps7_0 ps7_1) (atNode ps7_2 (atNode ps7_3 ps7_4)))
private theorem ready8 : (tab 8).proven codec (scan 7) = true := (atNode (atNode ps8_0 (atNode ps8_1 ps8_2)) (atNode ps8_3 (atNode ps8_4 ps8_5)))
private theorem ready9 : (tab 9).proven codec (scan 8) = true := ps9_0
private theorem valid (k : Nat) : (tab (k+1)).proven codec (scan k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k =>
            cases k with
            | zero => exact ready6
            | succ k =>
              cases k with
              | zero => exact ready7
              | succ k =>
                cases k with
                | zero => exact ready8
                | succ k =>
                  cases k with
                  | zero => exact ready9
                  | succ k => rfl
private theorem work : reps.all (fun x => !scan 9 x) = true := by decide +kernel
theorem floor (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents truth C) : 11 ≤ C.size := by
  have h := rootsByRectOrbit grid symmetryMask nonOverlap fixesGoal fixesFull tab codec valid 9 roots reps rootCoverage work
  by_contra! b
  apply refuteMaskedSamplesLive 10 10 truth ZeroColumn734.masked rows pins (by decide +kernel) _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h C _ (by omega) (ZeroColumn734.masked3672369 (QuickRow734.floor229977 TwinMinor12889.lower) C hf hr (by omega))
  · intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    simp [ZeroColumn734.masked]
  · intro g hg
    exact ⟨(hf g hg).1,(hf g hg).2,by simp [NT]⟩
end JointOrbit3672369

end PEqualNP.Outside.V_meta_124734__k13

theorem PEqualNP.Outside.V_meta_124734__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3759739297 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3759739297 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124734__k13.PNP124734Witness13.upper, fun C fan _ _ rep =>
    PEqualNP.Outside.V_meta_124734__k13.Masked734.lowerFromFourAndResidual PEqualNP.Outside.V_meta_124734__k13.SecondaryRows734.closed3679529 PEqualNP.Outside.V_meta_124734__k13.SecondaryRows734.closed3694953 PEqualNP.Outside.V_meta_124734__k13.JointOrbit812129.floor PEqualNP.Outside.V_meta_124734__k13.JointOrbit3672369.floor
      (PEqualNP.Outside.V_meta_124734__k13.Masked734.maskedResidualFromFace PEqualNP.Outside.V_meta_124734__k13.PairResidual734.floor) C fan rep⟩
