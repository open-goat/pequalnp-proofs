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


namespace PairResidual734
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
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
def target (i j : Fin 6) : Bool := Nat.testBit 3759739297 (6*i.val+j.val)
def masked (i j : Fin 6) : List Bool := List.ofFn (fun p : Fin 12 =>
  if p.val=1 ∨ p.val=3 ∨ p.val=9 then false else (PEqualNP.Represents.oneEach i j).getD p.val false)
private def sample (p : Fin 6 × Fin 6) := masked p.1 p.2
def rootAllowed (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
private theorem refuteFace (rows : List (Fin 6 × Fin 6)) (pins : List ℕ)
    (hX2P_len : (rows.map sample).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map sample, w.length = 12)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range 12).all (fun i => let x := beh (rows.map sample) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => target p.1 p.2)) = M60)
    (roots_ok : (pins.sublists.filter rootAllowed).all (fun l => !nopt 10 l) = true) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : ∀ p ∈ rows, C.eval (sample p) = target p.1 p.2) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map sample) i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map sample)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p hp; exact hrep p hp
  have hb := build_mono (to_buildP C.gates hF 12 (rows.map sample) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : rootAllowed l = true := by
    unfold rootAllowed
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter rootAllowed) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have yes := nopt_complete 10 l hl_nd hlive'
  have no := List.all_eq_true.mp roots_ok l hl_root
  rw [yes] at no
  exact Bool.noConfusion no

private def rows : List (Fin 6 × Fin 6) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(5,1),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5),(0,1),(0,2),(0,3),(1,0),(1,3),(1,5),(4,0),(4,1),(4,2),(4,3),(5,2),(5,3),(5,5)]
private def pins : List Nat := [0xe007003801c00e00700380000000000000003ffffff,0x9004802401200900480240003ffe0000000000001fff,0x1020810408204102081040fffc0000000007ffc000000,0x7803c01e00f007803c01e00000001fff0000000000000,0xa045022811408a045022810000000000fff8000000000,0x204102081040820410208100000001fff0000003ffe000,0x3801c00e007003801c00e007fffffe0000000000000000]
private def roots := pins.sublists.filter rootAllowed
private def rOne := expand 9 roots
private theorem shape : (rows.map sample).length = 2*P := by decide +kernel
private theorem widths : ∀ w ∈ rows.map sample, w.length=12 := by
  intro w hw
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
  simp [sample, masked]
private theorem distinctPins : pins.Nodup := by decide +kernel
private theorem pinCoverage : (List.range 12).all (fun i =>
    let x := beh (rows.map sample) i
    Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true := by decide +kernel
private theorem outcome : enc (rows.map (fun p => target p.1 p.2)) = M60 := by decide +kernel
private theorem face : ∀ p ∈ rows, p.1.val ≠ 2 ∧ p.1.val ≠ 3 ∧ p.2.val ≠ 4 := by decide +kernel
private def sig0 : ℕ := 0x1fff
private def sig1 : ℕ := 0xe007003801c00e00700380000000000000003ffffff
private def sig2 : ℕ := 0x9004802401200900480240003ffe0000000000001fff
private def sig3 : ℕ := 0x1020810408204102081040fffc0000000007ffc000000
private def sig4 : ℕ := 0x7803c01e00f007803c01e00000001fff0000000000000
private def sig5 : ℕ := 0xa045022811408a045022810000000000fff8000000000
private def sig6 : ℕ := 0x204102081040820410208100000001fff0000003ffe000
private def sig7 : ℕ := 0x3801c00e007003801c00e007fffffe0000000000000000
private def sig8 : ℕ := 0x9e04f027813c09e04f0278003ffe0000000003ffffff
private def sig9 : ℕ := 0x2001000800400200100080000000000000000000000
private def sig10 : ℕ := 0x10e087043821c10e087043fffc0000000007fffffffff
private def sig11 : ℕ := 0x78e3c71e38f1c78e3c71e38000001fff0000003ffffff
private def sig12 : ℕ := 0x4002001000800400200100000000000000000000000
private def sig13 : ℕ := 0xa0e507283941ca0e5072838000000000fff8003ffffff
private def sig14 : ℕ := 0x3ffe000
private def sig15 : ℕ := 0x204f027813c09e04f0278138000001fff0000003ffffff
private def sig16 : ℕ := 0x380fc07e03f01f80fc07e03ffffffe0000000003ffffff
private def sig17 : ℕ := 0x1920c906483241920c9064ffffffe0000007ffc001fff
private def sig18 : ℕ := 0x80040020010008004002000000000000000000000000
private def sig19 : ℕ := 0x7903c81e40f207903c81e40003ffffff0000000001fff
private def sig20 : ℕ := 0xa9454a2a51528a9454a2a50003ffe000fff8000001fff
private def sig21 : ℕ := 0x20d106883441a20d10688340003ffffff0000003ffffff
private def sig22 : ℕ := 0x3ffe0000000000000000
private def sig23 : ℕ := 0x3891c48e247123891c48e247fffffe0000000000001fff
private def sig24 : ℕ := 0x100080040020010008004000000000000000000000000
private def sig25 : ℕ := 0x7823c11e08f047823c11e0fffc001fff0007ffc000000
private def sig26 : ℕ := 0xb065832c1960cb065832c1fffc000000ffffffc000000
private def sig27 : ℕ := 0x21430a1850c2861430a1850fffc001fff0007fffffe000
private def sig28 : ℕ := 0x7ffc0000000000000000000
private def sig29 : ℕ := 0x3903c81e40f207903c81e40ffffffe0000007ffc000000
private def sig30 : ℕ := 0x200100080040020010008000000000000000000000000
private def sig31 : ℕ := 0xf847c23e11f08f847c23e10000001ffffff8000000000
private def sig32 : ℕ := 0x1fff0000000000000
private def sig33 : ℕ := 0x27c13e09f04f827c13e09f00000001fff0000003ffe000
private def sig34 : ℕ := 0x3f81fc0fe07f03f81fc0fe07fffffffff0000000000000
private def sig35 : ℕ := 0x2a45522a91548aa45522a910000001ffffff8003ffe000
private def sig36 : ℕ := 0x800400200100080040020000000000000000000000000
private def sig37 : ℕ := 0x3a05d02e81740ba05d02e817fffffe000fff8000000000
private def sig38 : ℕ := 0x2001000800400200100080000000000000000000000000
private def sig39 : ℕ := 0x3841c20e107083841c20e107fffffffff0000003ffe000
private def sig40 : ℕ := 0x3ff1ff8ffc7fe3ff1ff8ffc7fffffffffffffffc000000
private def sig41 : ℕ := 0x3f6ffb7fdbfedff6ffb7fdbfffc001ffffffffffffe000
private def sig42 : ℕ := 0x3efdf7efbf7dfbefdf7efbf0003fffffffff8003ffffff
private def sig43 : ℕ := 0x387fc3fe1ff0ff87fc3fe1fffffffe000fffffffffffff
private def sig44 : ℕ := 0x35fbafdd7eebf75fbafdd7effffffffff0007fffffffff
private def sig45 : ℕ := 0x1fbefdf7efbf7dfbefdf7efffffffe000ffffffc001fff
private def sig46 : ℕ := 0x7fe3ff1ff8ffc7fe3ff1ff8000001ffffffffffffffff
private def p0 : List (List ℕ) := [[sig0,sig1,sig2,sig3,sig4,sig5,sig6,sig7],[sig1,sig2,sig8,sig3,sig4,sig5,sig6,sig7],[sig9,sig1,sig2,sig3,sig4,sig5,sig6,sig7],[sig1,sig2,sig10,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig10,sig4,sig5,sig6,sig7]]
private def p1 : List (List ℕ) := [[sig1,sig2,sig3,sig11,sig5,sig6,sig7]]
private def p2 : List (List ℕ) := [[sig2,sig3,sig4,sig11,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig11,sig5,sig6,sig7],[sig12,sig1,sig2,sig3,sig4,sig5,sig6,sig7]]
private def p3 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig13,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig13,sig6,sig7],[sig14,sig1,sig2,sig3,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig15,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig16]]
private def p4 : List (List ℕ) := [[sig2,sig3,sig4,sig5,sig6,sig7,sig16],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig16],[sig1,sig2,sig17,sig4,sig5,sig6,sig7]]
private def p5 : List (List ℕ) := [[sig1,sig3,sig17,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig17,sig4,sig5,sig6,sig7],[sig1,sig18,sig2,sig3,sig4,sig5,sig6,sig7]]
private def p6 : List (List ℕ) := [[sig1,sig3,sig19,sig5,sig6,sig7]]
private def p7 : List (List ℕ) := [[sig1,sig2,sig3,sig19,sig5,sig6,sig7],[sig1,sig3,sig4,sig19,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig19,sig5,sig6,sig7]]
private def p8 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig20,sig6,sig7],[sig1,sig3,sig4,sig5,sig20,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig20,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig21,sig7],[sig1,sig3,sig4,sig5,sig6,sig21,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig21,sig7],[sig22,sig1,sig2,sig3,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig23],[sig1,sig2,sig24,sig3,sig4,sig5,sig6,sig7]]
private def p9 : List (List ℕ) := [[sig1,sig2,sig4,sig25,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig25,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig26,sig6,sig7]]
private def p10 : List (List ℕ) := [[sig1,sig2,sig4,sig5,sig26,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig26,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig27,sig7],[sig1,sig2,sig4,sig5,sig6,sig27,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig27,sig7],[sig28,sig1,sig2,sig3,sig4,sig5,sig6,sig7]]
private def p11 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig5,sig6,sig29],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig29],[sig1,sig2,sig3,sig30,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig31,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig31,sig6,sig7],[sig32,sig1,sig2,sig3,sig4,sig5,sig6,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig33,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig34]]
private def p12 : List (List ℕ) := [[sig1,sig2,sig3,sig5,sig6,sig7,sig34],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig34],[sig1,sig2,sig3,sig4,sig5,sig35,sig7],[sig1,sig2,sig3,sig4,sig6,sig35,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig35,sig7],[sig1,sig2,sig3,sig4,sig36,sig5,sig6,sig7]]
private def p13 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig6,sig7,sig37],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig37],[sig1,sig2,sig3,sig4,sig5,sig38,sig6,sig7]]
private def p14 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig5,sig39]]
private def p15 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig5,sig6,sig39],[sig1,sig2,sig3,sig4,sig5,sig7,sig39],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig39],[sig2,sig3,sig4,sig5,sig6,sig7,sig40],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig40],[sig1,sig3,sig4,sig5,sig6,sig7,sig41],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig41],[sig1,sig2,sig4,sig5,sig6,sig7,sig42]]
private def p16 : List (List ℕ) := [[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig42],[sig1,sig2,sig3,sig5,sig6,sig7,sig43],[sig1,sig2,sig3,sig4,sig5,sig6,sig7,sig43],[sig1,sig2,sig3,sig4,sig6,sig44,sig7],[sig1,sig2,sig3,sig4,sig5,sig6,sig44,sig7],[sig1,sig2,sig3,sig4,sig5,sig45,sig7],[sig1,sig2,sig3,sig4,sig5,sig45,sig6,sig7],[sig1,sig2,sig3,sig4,sig46,sig5,sig6],[sig1,sig2,sig3,sig4,sig46,sig5,sig6,sig7]]
private def listed := (List.append (List.append (List.append (List.append p0 p1) (List.append p2 p3)) (List.append (List.append p4 p5) (List.append p6 p7))) (List.append (List.append (List.append p8 p9) (List.append p10 p11)) (List.append (List.append p12 p13) (List.append p14 (List.append p15 p16)))))
private theorem cover : rOne = listed := by decide +kernel
private theorem good0 : p0.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good1 : p1.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good2 : p2.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good3 : p3.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good4 : p4.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good5 : p5.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good6 : p6.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good7 : p7.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good8 : p8.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good9 : p9.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good10 : p10.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good11 : p11.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good12 : p12.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good13 : p13.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good14 : p14.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good15 : p15.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem good16 : p16.all (fun s => !nopt 9 s) = true := by decide +kernel
private theorem join {a b : List (List ℕ)} (x : a.all (fun s => !nopt 9 s) = true)
    (y : b.all (fun s => !nopt 9 s) = true) : (a++b).all (fun s => !nopt 9 s) = true := by
  simp only [List.all_append, x, y, Bool.and_self]
private theorem allGood : listed.all (fun s => !nopt 9 s) = true := (join (join (join (join good0 good1) (join good2 good3)) (join (join good4 good5) (join good6 good7))) (join (join (join good8 good9) (join good10 good11)) (join (join good12 good13) (join good14 (join good15 good16)))))
private theorem rejected : roots.all (fun l => !nopt 10 l) = true := by
  apply expand_refute 8 roots
  · decide +kernel
  · change rOne.all (fun s => !nopt 9 s) = true
    rw [cover]; exact allGood
theorem floor (C : Circuit) (fan : FanInTwo C)
    (rep : ∀ (i j : Fin 6), i.val ≠ 2 → i.val ≠ 3 → j.val ≠ 4 → C.eval (masked i j) = target i j) :
    11 ≤ C.size := by
  by_contra! hs
  apply refuteFace rows pins shape widths distinctPins pinCoverage outcome rejected C
    (fun g hg => ⟨(fan g hg).1,(fan g hg).2,by simp [NT]⟩) (by omega)
  intro p hp
  have hc := face p hp
  exact rep p.1 p.2 hc.1 hc.2.1 hc.2.2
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


namespace SecondaryFloor229977
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 96
  goal := 0xffffffffffffffffffffffff
  pivot := 0x1000000000000000000000000
  full := 0xffffffffffffffffffffffffffffffffffffffffffffffff
  negative := 0xffffffffffffffffffffffff000000000000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth := (fun (i : Fin 5) (j : Fin 4) => Nat.testBit 229977 (4*i.val+j.val))
private def rows : List (Fin 5 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,0),(4,0),(4,0),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(1,2),(4,1),(1,0),(0,3),(0,0),(0,0),(3,3),(4,0),(1,2),(3,3),(4,1),(4,1),(1,0),(0,3),(0,0),(0,3),(1,0),(1,0),(2,1),(4,1),(4,1),(1,2),(4,0),(2,1),(1,0),(0,3),(2,1),(3,3),(2,1),(4,0),(3,3),(3,3),(1,0),(4,0),(0,3),(1,0),(4,0),(0,0),(1,2),(4,0),(0,0),(4,1),(0,0),(0,3),(1,2),(4,0),(2,1),(1,2),(2,1),(0,0),(1,0),(0,0),(4,0),(4,1),(3,3),(0,3),(0,1),(0,2),(2,0),(3,0),(0,1),(0,2),(1,3),(2,3),(4,3),(1,1),(1,3),(2,0),(3,0),(0,2),(1,1),(1,3),(2,2),(3,2),(4,2),(0,1),(1,1),(2,0),(2,2),(2,3),(3,1),(1,3),(2,3),(3,0),(3,1),(3,2),(4,3),(2,0),(3,0),(4,2),(4,3),(0,1),(1,1),(3,1),(4,2),(4,3),(2,3),(3,2),(4,3),(2,0),(2,2),(3,2),(2,0),(2,2),(0,1),(2,2),(2,3),(3,0),(2,3),(2,2),(2,3),(3,0),(3,1),(0,1),(4,3),(0,2),(1,3),(3,0),(1,1),(4,2),(4,2),(3,1),(0,2),(0,1),(3,2),(2,3),(1,1),(4,2),(3,2),(0,2),(4,2),(2,2),(3,1),(1,1),(3,1),(1,3),(1,3),(2,2),(4,2),(3,2),(2,0),(0,1),(1,3),(4,3),(3,0),(4,3),(0,2),(3,1),(3,2),(2,0),(0,2),(1,1)]
private def x0 : Nat := 0x2840481840004c64004010030229220580c82ff80000000
private def x1 : Nat := 0x2c1802014540584468085c0c00804ca00a248007e0001f0
private def x2 : Nat := 0x190851122188222139021008400000c8000240007e000000
private def x3 : Nat := 0x201208200076d90084e10884014000148400000001f80000
private def x4 : Nat := 0x21100000208848018820180c1e25bb214350b40780001e0f
private def x5 : Nat := 0x4420020c0a010008000820338a0d240200e03800000001ff
private def x6 : Nat := 0x540e0f958822b2422047202200904000200101000007e000
private def x7 : Nat := 0x8041a040500000100210c64004904901231105000007fe00
private def x8 : Nat := 0x8820704a4301003811184211214200149c0c02f801f80000
private def pins : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8]
private def roots := pins.sublists.filter (okRoot 9)
private theorem fromKids {s : List Nat} (hng : (s == [M60]) = false)
    (hc : (kidsL 8 s).all (fun c => !nopt 8 c) = true) : (!nopt 9 s) = true := by
  have hn : (kidsL 8 s).any (nopt 8) = false := by
    cases e : (kidsL 8 s).any (nopt 8) with
    | false => rfl
    | true =>
      obtain ⟨c,hm,hp⟩ := List.any_eq_true.mp e
      have no := List.all_eq_true.mp hc c hm
      simp [hp] at no
  change (!stepF 8 (nopt 8) s) = true
  rw [stepF_eq,hng,hn]
  rfl
private def s0 : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private theorem proof0 : (!nopt 9 s0) = true := by decide +kernel
private def s1 : List Nat := [x0,x1,x2,x3,x4,x5,x8]
private theorem proof1 : (!nopt 9 s1) = true := by decide +kernel
private def s2 : List Nat := [x0,x1,x2,x3,x4,x6,x7]
private theorem proof2 : (!nopt 9 s2) = true := by decide +kernel
private def s3 : List Nat := [x0,x1,x2,x3,x4,x7,x8]
private theorem proof3 : (!nopt 9 s3) = true := by decide +kernel
private def s4 : List Nat := [x0,x1,x2,x3,x5,x6,x8]
private theorem proof4 : (!nopt 9 s4) = true := by decide +kernel
private def s5 : List Nat := [x0,x1,x2,x3,x6,x7,x8]
private theorem proof5 : (!nopt 9 s5) = true := by decide +kernel
private def s6 : List Nat := [x0,x1,x2,x4,x5,x6,x7]
private theorem proof6 : (!nopt 9 s6) = true := by decide +kernel
private def s7 : List Nat := [x0,x1,x2,x4,x5,x7,x8]
private theorem proof7 : (!nopt 9 s7) = true := by decide +kernel
private def s8 : List Nat := [x0,x1,x2,x5,x6,x7,x8]
private theorem proof8 : (!nopt 9 s8) = true := by decide +kernel
private def s9 : List Nat := [x0,x1,x3,x4,x5,x6,x7]
private theorem proof9 : (!nopt 9 s9) = true := by decide +kernel
private def s10 : List Nat := [x0,x1,x3,x4,x5,x7,x8]
private theorem proof10 : (!nopt 9 s10) = true := by decide +kernel
private def s11 : List Nat := [x0,x1,x3,x5,x6,x7,x8]
private theorem proof11 : (!nopt 9 s11) = true := by decide +kernel
private def s12 : List Nat := [x0,x2,x3,x4,x5,x6,x8]
private theorem proof12 : (!nopt 9 s12) = true := by decide +kernel
private def s13 : List Nat := [x0,x2,x3,x4,x6,x7,x8]
private theorem proof13 : (!nopt 9 s13) = true := by decide +kernel
private def s14 : List Nat := [x0,x2,x4,x5,x6,x7,x8]
private theorem proof14 : (!nopt 9 s14) = true := by decide +kernel
private def s15 : List Nat := [x0,x3,x4,x5,x6,x7,x8]
private theorem proof15 : (!nopt 9 s15) = true := by decide +kernel
private def s16 : List Nat := [x1,x2,x3,x4,x5,x6,x7]
private theorem proof16 : (!nopt 9 s16) = true := by decide +kernel
private def s17 : List Nat := [x1,x2,x3,x4,x5,x7,x8]
private theorem proof17 : (!nopt 9 s17) = true := by decide +kernel
private def s18 : List Nat := [x1,x2,x3,x5,x6,x7,x8]
private theorem proof18 : (!nopt 9 s18) = true := by decide +kernel
private def s19 : List Nat := [x2,x3,x4,x5,x6,x7,x8]
private theorem proof19 : (!nopt 9 s19) = true := by decide +kernel
private def s20 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
private theorem proof20 : (!nopt 9 s20) = true := by decide +kernel
private def s21 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x8]
private theorem proof21 : (!nopt 9 s21) = true := by decide +kernel
private def s22 : List Nat := [x0,x1,x2,x3,x4,x5,x7,x8]
private theorem proof22 : (!nopt 9 s22) = true := by decide +kernel
private def s23 : List Nat := [x0,x1,x2,x3,x4,x6,x7,x8]
private theorem proof23 : (!nopt 9 s23) = true := by decide +kernel
private def s24 : List Nat := [x0,x1,x2,x3,x5,x6,x7,x8]
private theorem proof24 : (!nopt 9 s24) = true := by decide +kernel
private def s25 : List Nat := [x0,x1,x2,x4,x5,x6,x7,x8]
private theorem proof25 : (!nopt 9 s25) = true := by decide +kernel
private def s26 : List Nat := [x0,x1,x3,x4,x5,x6,x7,x8]
private theorem proof26 : (!nopt 9 s26) = true := by decide +kernel
private def s27 : List Nat := [x0,x2,x3,x4,x5,x6,x7,x8]
private theorem proof27 : (!nopt 9 s27) = true := by decide +kernel
private def s28 : List Nat := [x1,x2,x3,x4,x5,x6,x7,x8]
private theorem proof28 : (!nopt 9 s28) = true := by decide +kernel
private def s29 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8]
private def children29 := kidsL 8 s29
private theorem page29_0 : ((children29.drop 0).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_1 : ((children29.drop 13).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_2 : ((children29.drop 26).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_3 : ((children29.drop 39).take 11).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail29_4 : (children29.drop 50).all (fun s => !nopt 8 s) = true := by
  have empty : children29.drop 50 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail29_3 : (children29.drop 39).all (fun s => !nopt 8 s) = true := all_next children29 _ 39 11 page29_3 tail29_4
private theorem tail29_2 : (children29.drop 26).all (fun s => !nopt 8 s) = true := all_next children29 _ 26 13 page29_2 tail29_3
private theorem tail29_1 : (children29.drop 13).all (fun s => !nopt 8 s) = true := all_next children29 _ 13 13 page29_1 tail29_2
private theorem tail29_0 : (children29.drop 0).all (fun s => !nopt 8 s) = true := all_next children29 _ 0 13 page29_0 tail29_1
private theorem proof29 : (!nopt 9 s29) = true := fromKids (by decide +kernel) tail29_0
private def literalRoots : List (List Nat) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29]
private theorem addRoot {s : List Nat} {tail : List (List Nat)} (one : (!nopt 9 s) = true)
    (rest : tail.all (fun x => !nopt 9 x) = true) : (s :: tail).all (fun x => !nopt 9 x) = true := by
  change ((!nopt 9 s) && tail.all (fun x => !nopt 9 x)) = true
  rw [one,rest]
  rfl
private theorem coverage : roots.all (fun s => literalRoots.contains s) = true := by decide +kernel
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  have checked : literalRoots.all (fun s => !nopt 9 s) = true := (addRoot proof0 (addRoot proof1 (addRoot proof2 (addRoot proof3 (addRoot proof4 (addRoot proof5 (addRoot proof6 (addRoot proof7 (addRoot proof8 (addRoot proof9 (addRoot proof10 (addRoot proof11 (addRoot proof12 (addRoot proof13 (addRoot proof14 (addRoot proof15 (addRoot proof16 (addRoot proof17 (addRoot proof18 (addRoot proof19 (addRoot proof20 (addRoot proof21 (addRoot proof22 (addRoot proof23 (addRoot proof24 (addRoot proof25 (addRoot proof26 (addRoot proof27 (addRoot proof28 (addRoot proof29 rfl))))))))))))))))))))))))))))))
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp (List.all_eq_true.mp coverage s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 4) => Nat.testBit 229977 (4*i.val+j.val)) C) : 10 ≤ C.size := by
  by_contra! bad
  apply refuteSamples 9 9 truth rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [oneRow,PEqualNP.Represents.oneEach]
end SecondaryFloor229977

namespace SecondaryFloor230937
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SharedSigned734
local instance : Geometry where
  width := 96
  goal := 0xffffffffffffffffffffffff
  pivot := 0x1000000000000000000000000
  full := 0xffffffffffffffffffffffffffffffffffffffffffffffff
  negative := 0xffffffffffffffffffffffff000000000000000000000000
  goalLaw := by decide +kernel
  pivotLaw := by decide +kernel
  fullLaw := by decide +kernel
  negativeLaw := by decide +kernel
  proper := by decide +kernel
def truth := (fun (i : Fin 5) (j : Fin 4) => Nat.testBit 230937 (4*i.val+j.val))
private def rows : List (Fin 5 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,0),(1,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,0),(4,0),(4,0),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(2,1),(4,1),(2,1),(0,3),(0,0),(0,0),(3,3),(4,0),(2,1),(3,3),(4,1),(4,1),(1,0),(0,3),(0,0),(0,3),(1,0),(1,0),(2,2),(4,1),(4,1),(2,1),(4,0),(2,2),(1,0),(0,3),(2,2),(3,3),(2,2),(4,0),(3,3),(3,3),(1,0),(4,0),(0,3),(1,0),(4,0),(0,0),(2,1),(4,0),(0,0),(4,1),(0,0),(0,3),(2,1),(4,0),(2,2),(2,1),(2,2),(0,0),(1,0),(0,0),(4,0),(4,1),(3,3),(0,3),(0,1),(0,2),(2,0),(3,0),(0,1),(0,2),(1,3),(2,3),(4,3),(1,1),(1,2),(1,3),(2,0),(3,0),(0,1),(1,1),(2,0),(2,3),(3,1),(0,2),(1,2),(2,0),(2,3),(3,2),(4,2),(1,3),(2,3),(3,0),(3,1),(3,2),(4,3),(2,0),(3,0),(4,2),(4,3),(0,1),(1,1),(3,1),(4,2),(4,3),(3,0),(3,2),(0,2),(1,2),(1,3),(3,2),(1,2),(1,3),(1,2),(2,0),(2,3),(3,0),(3,1),(2,0),(2,3),(3,0),(3,2),(0,1),(4,3),(0,2),(1,2),(3,2),(1,1),(3,1),(4,3),(3,1),(0,1),(0,1),(3,0),(2,3),(1,1),(4,2),(4,2),(0,2),(4,2),(2,3),(3,1),(1,1),(4,2),(1,2),(1,2),(2,0),(4,2),(3,2),(1,3),(0,1),(1,1),(4,3),(1,3),(4,3),(0,2),(3,1),(3,2),(1,3),(0,2),(1,1)]
private def x0 : Nat := 0x2001000aa01018821300c1e25bb214350b00780003e0f
private def x1 : Nat := 0x20820006600008463108401d04014a401050001ffc000
private def x2 : Nat := 0x2844581040000c64100010030229220580c82ff80000000
private def x3 : Nat := 0x18081012a198232138842008400000c8000240007e000000
private def x4 : Nat := 0x2390082104449084464209c0c00804ca00a248007e0001f0
private def x5 : Nat := 0x4420020c0a000408000840338a0d240200e03800000001ff
private def x6 : Nat := 0x540dc78039016e4221980422014000148400000001f80000
private def x7 : Nat := 0x8860304ec21000381004c21120924000380d07f80007c000
private def x8 : Nat := 0xa151a0405001d81002108e40040009010310000000003e00
private def pins : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8]
private def roots := pins.sublists.filter (okRoot 9)
private theorem fromKids {s : List Nat} (hng : (s == [M60]) = false)
    (hc : (kidsL 8 s).all (fun c => !nopt 8 c) = true) : (!nopt 9 s) = true := by
  have hn : (kidsL 8 s).any (nopt 8) = false := by
    cases e : (kidsL 8 s).any (nopt 8) with
    | false => rfl
    | true =>
      obtain ⟨c,hm,hp⟩ := List.any_eq_true.mp e
      have no := List.all_eq_true.mp hc c hm
      simp [hp] at no
  change (!stepF 8 (nopt 8) s) = true
  rw [stepF_eq,hng,hn]
  rfl
private def s0 : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private theorem proof0 : (!nopt 9 s0) = true := by decide +kernel
private def s1 : List Nat := [x0,x1,x2,x3,x4,x5,x7]
private theorem proof1 : (!nopt 9 s1) = true := by decide +kernel
private def s2 : List Nat := [x0,x1,x2,x3,x4,x6,x8]
private theorem proof2 : (!nopt 9 s2) = true := by decide +kernel
private def s3 : List Nat := [x0,x1,x2,x3,x4,x7,x8]
private theorem proof3 : (!nopt 9 s3) = true := by decide +kernel
private def s4 : List Nat := [x0,x1,x2,x3,x5,x6,x7]
private theorem proof4 : (!nopt 9 s4) = true := by decide +kernel
private def s5 : List Nat := [x0,x1,x2,x3,x6,x7,x8]
private theorem proof5 : (!nopt 9 s5) = true := by decide +kernel
private def s6 : List Nat := [x0,x1,x2,x4,x5,x6,x8]
private theorem proof6 : (!nopt 9 s6) = true := by decide +kernel
private def s7 : List Nat := [x0,x1,x2,x4,x5,x7,x8]
private theorem proof7 : (!nopt 9 s7) = true := by decide +kernel
private def s8 : List Nat := [x0,x1,x2,x5,x6,x7,x8]
private theorem proof8 : (!nopt 9 s8) = true := by decide +kernel
private def s9 : List Nat := [x0,x1,x3,x4,x5,x6,x8]
private theorem proof9 : (!nopt 9 s9) = true := by decide +kernel
private def s10 : List Nat := [x0,x1,x3,x4,x5,x7,x8]
private theorem proof10 : (!nopt 9 s10) = true := by decide +kernel
private def s11 : List Nat := [x0,x1,x3,x5,x6,x7,x8]
private theorem proof11 : (!nopt 9 s11) = true := by decide +kernel
private def s12 : List Nat := [x0,x2,x3,x4,x5,x6,x8]
private theorem proof12 : (!nopt 9 s12) = true := by decide +kernel
private def s13 : List Nat := [x0,x2,x3,x4,x5,x7,x8]
private theorem proof13 : (!nopt 9 s13) = true := by decide +kernel
private def s14 : List Nat := [x0,x2,x3,x5,x6,x7,x8]
private theorem proof14 : (!nopt 9 s14) = true := by decide +kernel
private def s15 : List Nat := [x1,x2,x3,x4,x5,x6,x7]
private theorem proof15 : (!nopt 9 s15) = true := by decide +kernel
private def s16 : List Nat := [x1,x2,x3,x4,x6,x7,x8]
private theorem proof16 : (!nopt 9 s16) = true := by decide +kernel
private def s17 : List Nat := [x1,x2,x4,x5,x6,x7,x8]
private theorem proof17 : (!nopt 9 s17) = true := by decide +kernel
private def s18 : List Nat := [x1,x3,x4,x5,x6,x7,x8]
private theorem proof18 : (!nopt 9 s18) = true := by decide +kernel
private def s19 : List Nat := [x2,x3,x4,x5,x6,x7,x8]
private theorem proof19 : (!nopt 9 s19) = true := by decide +kernel
private def s20 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
private theorem proof20 : (!nopt 9 s20) = true := by decide +kernel
private def s21 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x8]
private theorem proof21 : (!nopt 9 s21) = true := by decide +kernel
private def s22 : List Nat := [x0,x1,x2,x3,x4,x5,x7,x8]
private theorem proof22 : (!nopt 9 s22) = true := by decide +kernel
private def s23 : List Nat := [x0,x1,x2,x3,x4,x6,x7,x8]
private theorem proof23 : (!nopt 9 s23) = true := by decide +kernel
private def s24 : List Nat := [x0,x1,x2,x3,x5,x6,x7,x8]
private theorem proof24 : (!nopt 9 s24) = true := by decide +kernel
private def s25 : List Nat := [x0,x1,x2,x4,x5,x6,x7,x8]
private theorem proof25 : (!nopt 9 s25) = true := by decide +kernel
private def s26 : List Nat := [x0,x1,x3,x4,x5,x6,x7,x8]
private theorem proof26 : (!nopt 9 s26) = true := by decide +kernel
private def s27 : List Nat := [x0,x2,x3,x4,x5,x6,x7,x8]
private theorem proof27 : (!nopt 9 s27) = true := by decide +kernel
private def s28 : List Nat := [x1,x2,x3,x4,x5,x6,x7,x8]
private theorem proof28 : (!nopt 9 s28) = true := by decide +kernel
private def s29 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8]
private def children29 := kidsL 8 s29
private theorem page29_0 : ((children29.drop 0).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_1 : ((children29.drop 6).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_2 : ((children29.drop 12).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_3 : ((children29.drop 18).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_4 : ((children29.drop 24).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_5 : ((children29.drop 30).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_6 : ((children29.drop 36).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_7 : ((children29.drop 42).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page29_8 : ((children29.drop 48).take 3).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail29_9 : (children29.drop 51).all (fun s => !nopt 8 s) = true := by
  have empty : children29.drop 51 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail29_8 : (children29.drop 48).all (fun s => !nopt 8 s) = true := all_next children29 _ 48 3 page29_8 tail29_9
private theorem tail29_7 : (children29.drop 42).all (fun s => !nopt 8 s) = true := all_next children29 _ 42 6 page29_7 tail29_8
private theorem tail29_6 : (children29.drop 36).all (fun s => !nopt 8 s) = true := all_next children29 _ 36 6 page29_6 tail29_7
private theorem tail29_5 : (children29.drop 30).all (fun s => !nopt 8 s) = true := all_next children29 _ 30 6 page29_5 tail29_6
private theorem tail29_4 : (children29.drop 24).all (fun s => !nopt 8 s) = true := all_next children29 _ 24 6 page29_4 tail29_5
private theorem tail29_3 : (children29.drop 18).all (fun s => !nopt 8 s) = true := all_next children29 _ 18 6 page29_3 tail29_4
private theorem tail29_2 : (children29.drop 12).all (fun s => !nopt 8 s) = true := all_next children29 _ 12 6 page29_2 tail29_3
private theorem tail29_1 : (children29.drop 6).all (fun s => !nopt 8 s) = true := all_next children29 _ 6 6 page29_1 tail29_2
private theorem tail29_0 : (children29.drop 0).all (fun s => !nopt 8 s) = true := all_next children29 _ 0 6 page29_0 tail29_1
private theorem proof29 : (!nopt 9 s29) = true := fromKids (by decide +kernel) tail29_0
private def literalRoots : List (List Nat) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29]
private theorem addRoot {s : List Nat} {tail : List (List Nat)} (one : (!nopt 9 s) = true)
    (rest : tail.all (fun x => !nopt 9 x) = true) : (s :: tail).all (fun x => !nopt 9 x) = true := by
  change ((!nopt 9 s) && tail.all (fun x => !nopt 9 x)) = true
  rw [one,rest]
  rfl
private theorem coverage : roots.all (fun s => literalRoots.contains s) = true := by decide +kernel
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  have checked : literalRoots.all (fun s => !nopt 9 s) = true := (addRoot proof0 (addRoot proof1 (addRoot proof2 (addRoot proof3 (addRoot proof4 (addRoot proof5 (addRoot proof6 (addRoot proof7 (addRoot proof8 (addRoot proof9 (addRoot proof10 (addRoot proof11 (addRoot proof12 (addRoot proof13 (addRoot proof14 (addRoot proof15 (addRoot proof16 (addRoot proof17 (addRoot proof18 (addRoot proof19 (addRoot proof20 (addRoot proof21 (addRoot proof22 (addRoot proof23 (addRoot proof24 (addRoot proof25 (addRoot proof26 (addRoot proof27 (addRoot proof28 (addRoot proof29 rfl))))))))))))))))))))))))))))))
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp (List.all_eq_true.mp coverage s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 4) => Nat.testBit 230937 (4*i.val+j.val)) C) : 10 ≤ C.size := by
  by_contra! bad
  apply refuteSamples 9 9 truth rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [oneRow,PEqualNP.Represents.oneEach]
end SecondaryFloor230937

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

namespace TwinMinor14441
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
def truth := (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 14441 (4*i.val+j.val))
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(0,0),(1,2),(1,1),(3,1),(3,0),(2,3),(0,3),(1,2),(0,3),(0,0),(0,3),(2,3),(1,2),(1,1),(3,1),(3,0),(2,3),(1,1),(3,0),(0,0),(3,0),(3,1),(0,3),(1,1),(2,3),(3,1),(1,1),(3,0),(1,2),(0,0),(3,1),(0,0),(0,3),(0,1),(0,2),(1,0),(2,0),(0,1),(0,2),(1,3),(3,3),(0,1),(1,0),(1,3),(2,1),(0,2),(1,0),(1,3),(2,2),(3,2),(1,3),(2,0),(2,1),(2,2),(3,3),(1,0),(2,0),(3,2),(3,3),(0,1),(2,1),(3,2),(3,3),(2,2),(2,1),(0,2),(1,3),(2,2),(3,2),(2,1),(2,0),(1,0),(2,1),(3,2),(1,0),(3,3),(2,0),(2,0),(2,1),(0,1),(3,2),(0,1),(1,3),(1,3),(1,0),(2,0),(2,2),(0,2),(0,2),(3,3),(0,2),(0,1),(3,2),(2,2),(3,3),(2,2)]
private def x0 : Nat := 0x701210021332205208c218001ff00
private def x1 : Nat := 0xc0d30006211062a07208443c0000f
private def x2 : Nat := 0x200b0484604048891a898033c000f00
private def x3 : Nat := 0x360a00082000899e81201d0400000ff
private def x4 : Nat := 0x108302011111226040504358003e00f0
private def x5 : Nat := 0x1480428419908040128d30063fc00000
private def x6 : Nat := 0x28181c5a644e440400404208003e0000
private def x7 : Nat := 0x2d704086a888c811040004208001f000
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
private def s2 : List Nat := [x0,x1,x2,x3,x5,x7]
private theorem proof2 : (!nopt 8 s2) = true := by decide +kernel
private def s3 : List Nat := [x0,x1,x2,x3,x6,x7]
private theorem proof3 : (!nopt 8 s3) = true := by decide +kernel
private def s4 : List Nat := [x0,x1,x2,x4,x5,x6]
private theorem proof4 : (!nopt 8 s4) = true := by decide +kernel
private def s5 : List Nat := [x0,x1,x2,x5,x6,x7]
private theorem proof5 : (!nopt 8 s5) = true := by decide +kernel
private def s6 : List Nat := [x0,x1,x3,x4,x5,x7]
private theorem proof6 : (!nopt 8 s6) = true := by decide +kernel
private def s7 : List Nat := [x0,x1,x3,x4,x6,x7]
private theorem proof7 : (!nopt 8 s7) = true := by decide +kernel
private def s8 : List Nat := [x0,x1,x4,x5,x6,x7]
private theorem proof8 : (!nopt 8 s8) = true := by decide +kernel
private def s9 : List Nat := [x0,x2,x3,x4,x5,x7]
private theorem proof9 : (!nopt 8 s9) = true := by decide +kernel
private def s10 : List Nat := [x0,x2,x3,x4,x6,x7]
private theorem proof10 : (!nopt 8 s10) = true := by decide +kernel
private def s11 : List Nat := [x0,x2,x4,x5,x6,x7]
private theorem proof11 : (!nopt 8 s11) = true := by decide +kernel
private def s12 : List Nat := [x1,x2,x3,x4,x5,x6]
private theorem proof12 : (!nopt 8 s12) = true := by decide +kernel
private def s13 : List Nat := [x1,x2,x3,x5,x6,x7]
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
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 14441 (4*i.val+j.val)) C) : 9 ≤ C.size := by
  by_contra! bad
  apply refuteSamples 8 8 truth rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [oneRow,PEqualNP.Represents.oneEach]
end TwinMinor14441

namespace TwinResidual206121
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
def lift : Fin 4 → Fin 5 := ![0,2,3,4]
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 9 =>
  if p.val = 1 ∨ p.val = 3 then false else (PEqualNP.Represents.oneEach (lift z.1) z.2).getD p.val false
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(0,3),(1,0),(1,0),(1,0),(1,2),(1,2),(1,2),(1,2),(1,2),(2,1),(2,1),(2,1),(2,1),(2,1),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(2,1),(0,0),(3,0),(1,2),(3,0),(2,1),(1,2),(3,1),(1,0),(1,0),(1,2),(0,0),(0,0),(0,3),(3,1),(3,1),(3,0),(2,1),(1,0),(3,0),(0,0),(3,0),(0,0),(0,3),(1,0),(2,1),(3,1),(1,0),(3,0),(1,0),(0,3),(1,2),(0,0),(0,3),(0,1),(0,2),(2,0),(0,1),(0,2),(1,3),(2,3),(3,3),(1,1),(1,3),(2,0),(0,2),(1,1),(1,3),(2,2),(3,2),(0,1),(1,1),(2,0),(2,2),(2,3),(2,0),(3,2),(3,3),(0,1),(1,1),(3,2),(3,3),(2,2),(3,2),(2,2),(2,3),(3,3),(1,1),(3,3),(2,0),(2,0),(0,1),(0,2),(2,3),(3,3),(1,3),(3,2),(1,3),(2,3),(2,2),(1,3),(2,3),(0,2),(1,1),(1,3),(2,3),(1,1),(2,2),(0,2),(0,2),(3,2),(0,1),(3,3),(2,0),(0,1),(3,2),(2,2)]
private def x0 : Nat := 0xb250101011990152080e90000ff00
private def x1 : Nat := 0x2066dc2c448117048100400000000f8
private def x2 : Nat := 0x400000c00120202272fa362c0e00707
private def x3 : Nat := 0x90900110181888480c058143f1f0000
private def x4 : Nat := 0x96080300080840de81a0700400000ff
private def x5 : Nat := 0x1280028296604040028538129fe00000
private def x6 : Nat := 0x30f092203a246409100000890000f800
private def pins : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private def roots := pins.sublists.filter (okRoot 9)
private theorem fromKids {s : List Nat} (hng : (s == [M60]) = false)
    (hc : (kidsL 8 s).all (fun c => !nopt 8 c) = true) : (!nopt 9 s) = true := by
  have hn : (kidsL 8 s).any (nopt 8) = false := by
    cases e : (kidsL 8 s).any (nopt 8) with
    | false => rfl
    | true =>
      obtain ⟨c,hm,hp⟩ := List.any_eq_true.mp e
      have no := List.all_eq_true.mp hc c hm
      simp [hp] at no
  change (!stepF 8 (nopt 8) s) = true
  rw [stepF_eq,hng,hn]
  rfl
private def s0 : List Nat := [x0,x1,x2,x3,x4,x5]
private def children0 := kidsL 8 s0
private theorem page0_0 : ((children0.drop 0).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_1 : ((children0.drop 13).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_2 : ((children0.drop 26).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_3 : ((children0.drop 39).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_4 : ((children0.drop 52).take 4).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail0_5 : (children0.drop 56).all (fun s => !nopt 8 s) = true := by
  have empty : children0.drop 56 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail0_4 : (children0.drop 52).all (fun s => !nopt 8 s) = true := all_next children0 _ 52 4 page0_4 tail0_5
private theorem tail0_3 : (children0.drop 39).all (fun s => !nopt 8 s) = true := all_next children0 _ 39 13 page0_3 tail0_4
private theorem tail0_2 : (children0.drop 26).all (fun s => !nopt 8 s) = true := all_next children0 _ 26 13 page0_2 tail0_3
private theorem tail0_1 : (children0.drop 13).all (fun s => !nopt 8 s) = true := all_next children0 _ 13 13 page0_1 tail0_2
private theorem tail0_0 : (children0.drop 0).all (fun s => !nopt 8 s) = true := all_next children0 _ 0 13 page0_0 tail0_1
private theorem proof0 : (!nopt 9 s0) = true := fromKids (by decide +kernel) tail0_0
private def s1 : List Nat := [x0,x1,x2,x4,x5,x6]
private def children1 := kidsL 8 s1
private theorem page1_0 : ((children1.drop 0).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_1 : ((children1.drop 6).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_2 : ((children1.drop 12).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_3 : ((children1.drop 18).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_4 : ((children1.drop 24).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_5 : ((children1.drop 30).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_6 : ((children1.drop 36).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_7 : ((children1.drop 42).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_8 : ((children1.drop 48).take 6).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_9 : ((children1.drop 54).take 4).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail1_10 : (children1.drop 58).all (fun s => !nopt 8 s) = true := by
  have empty : children1.drop 58 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail1_9 : (children1.drop 54).all (fun s => !nopt 8 s) = true := all_next children1 _ 54 4 page1_9 tail1_10
private theorem tail1_8 : (children1.drop 48).all (fun s => !nopt 8 s) = true := all_next children1 _ 48 6 page1_8 tail1_9
private theorem tail1_7 : (children1.drop 42).all (fun s => !nopt 8 s) = true := all_next children1 _ 42 6 page1_7 tail1_8
private theorem tail1_6 : (children1.drop 36).all (fun s => !nopt 8 s) = true := all_next children1 _ 36 6 page1_6 tail1_7
private theorem tail1_5 : (children1.drop 30).all (fun s => !nopt 8 s) = true := all_next children1 _ 30 6 page1_5 tail1_6
private theorem tail1_4 : (children1.drop 24).all (fun s => !nopt 8 s) = true := all_next children1 _ 24 6 page1_4 tail1_5
private theorem tail1_3 : (children1.drop 18).all (fun s => !nopt 8 s) = true := all_next children1 _ 18 6 page1_3 tail1_4
private theorem tail1_2 : (children1.drop 12).all (fun s => !nopt 8 s) = true := all_next children1 _ 12 6 page1_2 tail1_3
private theorem tail1_1 : (children1.drop 6).all (fun s => !nopt 8 s) = true := all_next children1 _ 6 6 page1_1 tail1_2
private theorem tail1_0 : (children1.drop 0).all (fun s => !nopt 8 s) = true := all_next children1 _ 0 6 page1_0 tail1_1
private theorem proof1 : (!nopt 9 s1) = true := fromKids (by decide +kernel) tail1_0
private def s2 : List Nat := [x0,x1,x3,x4,x5,x6]
private def children2 := kidsL 8 s2
private theorem page2_0 : ((children2.drop 0).take 12).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_1 : ((children2.drop 12).take 12).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_2 : ((children2.drop 24).take 12).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_3 : ((children2.drop 36).take 12).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_4 : ((children2.drop 48).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail2_5 : (children2.drop 57).all (fun s => !nopt 8 s) = true := by
  have empty : children2.drop 57 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail2_4 : (children2.drop 48).all (fun s => !nopt 8 s) = true := all_next children2 _ 48 9 page2_4 tail2_5
private theorem tail2_3 : (children2.drop 36).all (fun s => !nopt 8 s) = true := all_next children2 _ 36 12 page2_3 tail2_4
private theorem tail2_2 : (children2.drop 24).all (fun s => !nopt 8 s) = true := all_next children2 _ 24 12 page2_2 tail2_3
private theorem tail2_1 : (children2.drop 12).all (fun s => !nopt 8 s) = true := all_next children2 _ 12 12 page2_1 tail2_2
private theorem tail2_0 : (children2.drop 0).all (fun s => !nopt 8 s) = true := all_next children2 _ 0 12 page2_0 tail2_1
private theorem proof2 : (!nopt 9 s2) = true := fromKids (by decide +kernel) tail2_0
private def s3 : List Nat := [x0,x2,x3,x4,x5,x6]
private def children3 := kidsL 8 s3
private theorem page3_0 : ((children3.drop 0).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_1 : ((children3.drop 13).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_2 : ((children3.drop 26).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_3 : ((children3.drop 39).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_4 : ((children3.drop 52).take 4).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail3_5 : (children3.drop 56).all (fun s => !nopt 8 s) = true := by
  have empty : children3.drop 56 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail3_4 : (children3.drop 52).all (fun s => !nopt 8 s) = true := all_next children3 _ 52 4 page3_4 tail3_5
private theorem tail3_3 : (children3.drop 39).all (fun s => !nopt 8 s) = true := all_next children3 _ 39 13 page3_3 tail3_4
private theorem tail3_2 : (children3.drop 26).all (fun s => !nopt 8 s) = true := all_next children3 _ 26 13 page3_2 tail3_3
private theorem tail3_1 : (children3.drop 13).all (fun s => !nopt 8 s) = true := all_next children3 _ 13 13 page3_1 tail3_2
private theorem tail3_0 : (children3.drop 0).all (fun s => !nopt 8 s) = true := all_next children3 _ 0 13 page3_0 tail3_1
private theorem proof3 : (!nopt 9 s3) = true := fromKids (by decide +kernel) tail3_0
private def s4 : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private def children4 := kidsL 8 s4
private theorem page4_0 : ((children4.drop 0).take 21).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page4_1 : ((children4.drop 21).take 21).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page4_2 : ((children4.drop 42).take 20).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail4_3 : (children4.drop 62).all (fun s => !nopt 8 s) = true := by
  have empty : children4.drop 62 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail4_2 : (children4.drop 42).all (fun s => !nopt 8 s) = true := all_next children4 _ 42 20 page4_2 tail4_3
private theorem tail4_1 : (children4.drop 21).all (fun s => !nopt 8 s) = true := all_next children4 _ 21 21 page4_1 tail4_2
private theorem tail4_0 : (children4.drop 0).all (fun s => !nopt 8 s) = true := all_next children4 _ 0 21 page4_0 tail4_1
private theorem proof4 : (!nopt 9 s4) = true := fromKids (by decide +kernel) tail4_0
private def literalRoots : List (List Nat) := [s0,s1,s2,s3,s4]
private theorem addRoot {s : List Nat} {tail : List (List Nat)} (one : (!nopt 9 s) = true)
    (rest : tail.all (fun x => !nopt 9 x) = true) : (s :: tail).all (fun x => !nopt 9 x) = true := by
  change ((!nopt 9 s) && tail.all (fun x => !nopt 9 x)) = true
  rw [one,rest]
  rfl
private theorem coverage : roots.all (fun s => literalRoots.contains s) = true := by decide +kernel
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  have checked : literalRoots.all (fun s => !nopt 9 s) = true := (addRoot proof0 (addRoot proof1 (addRoot proof2 (addRoot proof3 (addRoot proof4 rfl)))))
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp (List.all_eq_true.mp coverage s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 10 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 9 9 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [sampleIn]
end TwinResidual206121

namespace TwinResidual231017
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
def truth := (fun (i : Fin 4) (j : Fin 4) => Nat.testBit 14441 (4*i.val+j.val))
def lift : Fin 4 → Fin 5 := ![0,2,3,4]
def sampleIn (z : Fin 4 × Fin 4) : List Bool := List.ofFn fun p : Fin 9 =>
  if p.val = 1 ∨ p.val = 2 then false else (PEqualNP.Represents.oneEach (lift z.1) z.2).getD p.val false
private def rows : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(0,0),(1,2),(1,1),(3,1),(3,0),(2,3),(0,3),(1,2),(0,3),(0,0),(0,3),(2,3),(1,2),(1,1),(3,1),(3,0),(2,3),(1,1),(3,0),(0,0),(3,0),(3,1),(0,3),(1,1),(2,3),(3,1),(1,1),(3,0),(1,2),(0,0),(3,1),(0,0),(0,3),(0,1),(0,2),(1,0),(2,0),(0,1),(0,2),(1,3),(3,3),(0,1),(1,0),(1,3),(2,1),(0,2),(1,0),(1,3),(2,2),(3,2),(1,3),(2,0),(2,1),(2,2),(3,3),(1,0),(2,0),(3,2),(3,3),(0,1),(2,1),(3,2),(3,3),(2,2),(2,1),(0,2),(1,3),(2,2),(3,2),(2,1),(2,0),(1,0),(2,1),(3,2),(1,0),(3,3),(2,0),(2,0),(2,1),(0,1),(3,2),(0,1),(1,3),(1,3),(1,0),(2,0),(2,2),(0,2),(0,2),(3,3),(0,2),(0,1),(3,2),(2,2),(3,3),(2,2)]
private def x0 : Nat := 0xc0d30006211062a07208443c0000f
private def x1 : Nat := 0x200b0484604048891a898033c000f00
private def x2 : Nat := 0x360a00082000899e81201d0400000ff
private def x3 : Nat := 0x108302011111226040504358003e00f0
private def x4 : Nat := 0x1480428419908040128d30063fc00000
private def x5 : Nat := 0x28181c5a644e440400404208003e0000
private def x6 : Nat := 0x2d704086a888c811040004208001f000
private def pins : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private def roots := pins.sublists.filter (okRoot 9)
private theorem fromKids {s : List Nat} (hng : (s == [M60]) = false)
    (hc : (kidsL 8 s).all (fun c => !nopt 8 c) = true) : (!nopt 9 s) = true := by
  have hn : (kidsL 8 s).any (nopt 8) = false := by
    cases e : (kidsL 8 s).any (nopt 8) with
    | false => rfl
    | true =>
      obtain ⟨c,hm,hp⟩ := List.any_eq_true.mp e
      have no := List.all_eq_true.mp hc c hm
      simp [hp] at no
  change (!stepF 8 (nopt 8) s) = true
  rw [stepF_eq,hng,hn]
  rfl
private def s0 : List Nat := [x0,x1,x2,x3,x4,x5]
private def children0 := kidsL 8 s0
private theorem page0_0 : ((children0.drop 0).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_1 : ((children0.drop 7).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_2 : ((children0.drop 14).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_3 : ((children0.drop 21).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_4 : ((children0.drop 28).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_5 : ((children0.drop 35).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_6 : ((children0.drop 42).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_7 : ((children0.drop 49).take 7).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page0_8 : ((children0.drop 56).take 2).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail0_9 : (children0.drop 58).all (fun s => !nopt 8 s) = true := by
  have empty : children0.drop 58 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail0_8 : (children0.drop 56).all (fun s => !nopt 8 s) = true := all_next children0 _ 56 2 page0_8 tail0_9
private theorem tail0_7 : (children0.drop 49).all (fun s => !nopt 8 s) = true := all_next children0 _ 49 7 page0_7 tail0_8
private theorem tail0_6 : (children0.drop 42).all (fun s => !nopt 8 s) = true := all_next children0 _ 42 7 page0_6 tail0_7
private theorem tail0_5 : (children0.drop 35).all (fun s => !nopt 8 s) = true := all_next children0 _ 35 7 page0_5 tail0_6
private theorem tail0_4 : (children0.drop 28).all (fun s => !nopt 8 s) = true := all_next children0 _ 28 7 page0_4 tail0_5
private theorem tail0_3 : (children0.drop 21).all (fun s => !nopt 8 s) = true := all_next children0 _ 21 7 page0_3 tail0_4
private theorem tail0_2 : (children0.drop 14).all (fun s => !nopt 8 s) = true := all_next children0 _ 14 7 page0_2 tail0_3
private theorem tail0_1 : (children0.drop 7).all (fun s => !nopt 8 s) = true := all_next children0 _ 7 7 page0_1 tail0_2
private theorem tail0_0 : (children0.drop 0).all (fun s => !nopt 8 s) = true := all_next children0 _ 0 7 page0_0 tail0_1
private theorem proof0 : (!nopt 9 s0) = true := fromKids (by decide +kernel) tail0_0
private def s1 : List Nat := [x0,x1,x2,x4,x5,x6]
private def children1 := kidsL 8 s1
private theorem page1_0 : ((children1.drop 0).take 24).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_1 : ((children1.drop 24).take 24).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page1_2 : ((children1.drop 48).take 4).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail1_3 : (children1.drop 52).all (fun s => !nopt 8 s) = true := by
  have empty : children1.drop 52 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail1_2 : (children1.drop 48).all (fun s => !nopt 8 s) = true := all_next children1 _ 48 4 page1_2 tail1_3
private theorem tail1_1 : (children1.drop 24).all (fun s => !nopt 8 s) = true := all_next children1 _ 24 24 page1_1 tail1_2
private theorem tail1_0 : (children1.drop 0).all (fun s => !nopt 8 s) = true := all_next children1 _ 0 24 page1_0 tail1_1
private theorem proof1 : (!nopt 9 s1) = true := fromKids (by decide +kernel) tail1_0
private def s2 : List Nat := [x0,x2,x3,x4,x5,x6]
private def children2 := kidsL 8 s2
private theorem page2_0 : ((children2.drop 0).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_1 : ((children2.drop 9).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_2 : ((children2.drop 18).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_3 : ((children2.drop 27).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_4 : ((children2.drop 36).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_5 : ((children2.drop 45).take 9).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page2_6 : ((children2.drop 54).take 2).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail2_7 : (children2.drop 56).all (fun s => !nopt 8 s) = true := by
  have empty : children2.drop 56 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail2_6 : (children2.drop 54).all (fun s => !nopt 8 s) = true := all_next children2 _ 54 2 page2_6 tail2_7
private theorem tail2_5 : (children2.drop 45).all (fun s => !nopt 8 s) = true := all_next children2 _ 45 9 page2_5 tail2_6
private theorem tail2_4 : (children2.drop 36).all (fun s => !nopt 8 s) = true := all_next children2 _ 36 9 page2_4 tail2_5
private theorem tail2_3 : (children2.drop 27).all (fun s => !nopt 8 s) = true := all_next children2 _ 27 9 page2_3 tail2_4
private theorem tail2_2 : (children2.drop 18).all (fun s => !nopt 8 s) = true := all_next children2 _ 18 9 page2_2 tail2_3
private theorem tail2_1 : (children2.drop 9).all (fun s => !nopt 8 s) = true := all_next children2 _ 9 9 page2_1 tail2_2
private theorem tail2_0 : (children2.drop 0).all (fun s => !nopt 8 s) = true := all_next children2 _ 0 9 page2_0 tail2_1
private theorem proof2 : (!nopt 9 s2) = true := fromKids (by decide +kernel) tail2_0
private def s3 : List Nat := [x1,x2,x3,x4,x5,x6]
private def children3 := kidsL 8 s3
private theorem page3_0 : ((children3.drop 0).take 14).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_1 : ((children3.drop 14).take 14).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_2 : ((children3.drop 28).take 14).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem page3_3 : ((children3.drop 42).take 13).all (fun s => !nopt 8 s) = true := by decide +kernel
private theorem tail3_4 : (children3.drop 55).all (fun s => !nopt 8 s) = true := by
  have empty : children3.drop 55 = [] := by decide +kernel
  rw [empty]
  rfl
private theorem tail3_3 : (children3.drop 42).all (fun s => !nopt 8 s) = true := all_next children3 _ 42 13 page3_3 tail3_4
private theorem tail3_2 : (children3.drop 28).all (fun s => !nopt 8 s) = true := all_next children3 _ 28 14 page3_2 tail3_3
private theorem tail3_1 : (children3.drop 14).all (fun s => !nopt 8 s) = true := all_next children3 _ 14 14 page3_1 tail3_2
private theorem tail3_0 : (children3.drop 0).all (fun s => !nopt 8 s) = true := all_next children3 _ 0 14 page3_0 tail3_1
private theorem proof3 : (!nopt 9 s3) = true := fromKids (by decide +kernel) tail3_0
private def s4 : List Nat := [x0,x1,x2,x3,x4,x5,x6]
private theorem proof4 : (!nopt 9 s4) = true := by decide +kernel
private def literalRoots : List (List Nat) := [s0,s1,s2,s3,s4]
private theorem addRoot {s : List Nat} {tail : List (List Nat)} (one : (!nopt 9 s) = true)
    (rest : tail.all (fun x => !nopt 9 x) = true) : (s :: tail).all (fun x => !nopt 9 x) = true := by
  change ((!nopt 9 s) && tail.all (fun x => !nopt 9 x)) = true
  rw [one,rest]
  rfl
private theorem coverage : roots.all (fun s => literalRoots.contains s) = true := by decide +kernel
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  have checked : literalRoots.all (fun s => !nopt 9 s) = true := (addRoot proof0 (addRoot proof1 (addRoot proof2 (addRoot proof3 (addRoot proof4 rfl)))))
  apply List.all_eq_true.mpr
  intro s hs
  exact List.all_eq_true.mp checked s (List.contains_iff_mem.mp (List.all_eq_true.mp coverage s hs))
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : ∀ i j, C.eval (sampleIn (i,j)) = truth i j) : 10 ≤ C.size := by
  by_contra! bad
  apply SecondaryTwin734.refuteMappedSamples 9 9 truth sampleIn rows pins (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rootsClosed C (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
  intro w hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  simp [sampleIn]
end TwinResidual231017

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
  have h := TwinResidual206121.lower C fan good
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
  have h := TwinResidual231017.lower C fan good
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
theorem closed3679529 : Masked734.smallFloor 6 4 3679529 := floor3679529 SecondaryFloor229977.lower SecondaryTwin734.floor206121
theorem closed3694953 : Masked734.smallFloor 6 4 3694953 := floor3694953 SecondaryFloor230937.lower SecondaryTwin734.floor231017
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

namespace CompactOrbit812129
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
def pins : List Nat := [0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000]
def roots := pins.sublists.filter (okRoot 10)
def symmetryMask : Nat := 0x555555555555555555555555555500005555555555555555555555555555
def reps : List (List Nat) := [[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x30030030030000030300000303f00ffff000000fff0000000000000000,0x550550550550000aa550000aa5500000000000000005555555555555555,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000],[0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x550550550550000aa550000aa5500000000000000005555555555555555,0xaa0aa0aa0aa000055aa000055aa0000000000000000aaaaaaaaaaaaaaaa,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000],[0x550550550550000aa550000aa5500000000000000005555555555555555,0x54054054054090908040909080400000000000000000aaaaaaaa00000000,0xa80a80a80a80606040806060408000000000000000005555555500000000,0x111100000000000000030000000300000f00000fff00000000000000ffffffff,0x333330030030030000ff000000ff000000ff000000ffffff0000000000000000,0x444400c00c00c00c03000c0c03000c0c00f0000000fff0000000000000000000,0xaaaa0300300300300c0c30300c0c303000000000000000000000000000000000,0xccccc00c00c00c00ff000000ff000000ff00ffffff0000000000000000000000]]

open CompactSearch734
private def wordBlocks : Nat → Nat
  | 0 => 0x47f451186fc60c30c323f208fc820886186110413f208fc818618645145141043f000020fd041083f820fc410443f410820fe00820bffe0820208208082fc207f041104fc4000fc082082010410403f000fc000008208241041004104100003f
  | 1 => 0xfc1041fff000fc0fff000fe007f06103f400006000004fc003f020000fff041fc19249240860828a28a20bf082a28a28618618c30c3020823f04107f514514041441fc002028a28a30c30c24924949249214514500002187f861041061004000
  | 2 => 0x45041000001fff8200000081861bf104fffa28fe8df7df71041240820a3befbef03ffc003ffff08000000043f082fff410430efbefbf7df7dfff03ffc20820820a2fbefbe086fc203f03ffc0400fc0fc07df7df00403ffc003ffc400007f441
  | 3 => 0x82083f0bf000000420fc4fffa3fa288a2fe2145fc5040000fe1861ffffc0082fe2104fe430cfccfe0fe0824820104544fc4fc4fe8a28008000000002100000000004924fe4047041004021000010414410002000410fd00c104113f104861fe1
  | 4 => 0x400fc2000efb03bfff4100860bf0c0000049041080fc008003f00047f416410fc6186004020fc0021bc0bef63f61800003708200204304143f430fe49242000000c30ff000410400000010000082083040041fc413f820c2008208a28afca
  | 5 => 0x8228201061040c2082820c60fe4820410431080020fff208249fc9fcc30c08208627f2498288208a0820824fe0fc0001fc412400002ffc6000fd0430041461006020208fffc3fc30490410104504006fc0082000ff0c3000100000003d00003b
  | 6 => 0x10430440041001f00041040004003ffc044003f44082682003f021fc8fc8fd8618100fc0800000a20820920820037000820a20000fc80ff0c30040044124104104111041054004000c3fc345041000603f83ffe000007f418410ec0000010410
  | 7 => 0xfc20bf23ffc80200000bffc2008fc0c20820830820820860fc0040dc000005104110410c000fc1fd043f0104008608200820af45147f186fff03f42028a2bf4924bf2bf28a082092200fc04bf4924104184104508218207c0000000fc4040fc0
  | 8 => 0xbc4fef14517f8bf8a2fc823f086086fc92497df01f01f7df411410fc8000800fc017f145fc514507f00003f00103e000002fc030410418410410400410400082082107ffc107f07f80002000203f144104fe0c20fff0411041257c07df83fc20
  | 9 => 0xfd4514ffffe08208a0504104104114fc00080000bf610410c1041043041003f008820920104fccfc0200bc0000820020020820000fc21041841041060041040824bf13ffc4800820020020106fc4144fc405f041fd441045147147f47107f461
  | 10 => 0xfca28afc0010fc000403befb00023ffe28a2510410fe0000fd000041041223f00083f00043f000828fe003f20003f040104fc01047c4004fc410414410410087ffe10ff041104fc5061061fc0820040061104fe500400187fc6100044043f43f
  | 11 => 0x904fc4104fc6184fc4fc0800fc0100104f44104dc4020fc04d0410082fc30824fffff8610c2fc20514414bf410fe2820826fe0000421410ffffc2fc2fc6fc6bc0feffc04207c47df047441bc4bef0bf0bf51453f61863ff80fbe0610410820bb
  | 12 => 0xfc6104861c6104544143f400044fc00c0020044000002020082fe343f431000fe10c14410bf4000ff4410860a300447f006400004440492fd2514fd4f7d03df7df40fd14510820b708618610003f00803f410414920fe003f01002f000304fc4
  | 13 => 0xfc4125fc4001fc4440006021414431fc402100046124927f23f23ffc8fff082fca082fc6fd2492082fc0037df701003f00013fefb43b8a0fe0820fe1077041800fe043f418fe8820fe0a20fe0020be0820ee0820fc4004fc410583f020fc4504
  | 14 => 0x47f41043f45043f411904104104904ff0820fe0920fe0860fe0821de082041f41003f41043e410437410fd04110c20bf0ff0fffd2410fff451fc240006f0410c6082fe0c6083fc60ee0020fc4544fc4020fe6820086000fd6410c30ffffd0431
  | 15 => 0x86fe304044130c33f308208fccfccfffa28fe8fe8fe083f53f51483fa20f400001400000822bf0fffc3fff10440003ffd0450ed0410a20fe0860fe0822fe003f800fc4114fc410c7c4104dc4104820f60820ee08e0820020fe063f410c3f410
  | 16 => 0xfc4304fc4144fc4100bc41041c4104820de0004fe00000220020010860ff17ffc5414450043061fc2020fc404004403f0c6fc2086fc3043441fc0410fc440000412f002021086083004fc10c10610bf0200ff061824c600c6000fc61bf040461
  | 17 => 0x4bffd2960fe08bffe2f48f7df482083482080b7df70b7082087082086fc6f7d43dfd8410ff0410fd0418fd0414fd04007d0410dd041000500041043d41043b41043704106320003f40043f01043f41443f10453f0414c1fffc3043ffd0fc4904
  | 18 => 0x140fc0fd0fd002fbeff60820960820c30c3f27f27fffffc8fbe03efff23f27ffc9041dc1c30ff0a3f820c3f8208bf82087f82083f86083f82182f82003f82083e820837820000030f40f7d4bf4bf14003f0821bf0820fff7df6008203f550410
  | 19 => 0x4800008a28bf0bffff2bffca
  | _ => 0
private def lookBlocks : Nat → Nat
  | 0 => 0x97d480023d000008152a5b4f3968000003d000005f14500000001ba66138044f48940000000000000022a54553860fb3a800000000014c694000000000000001930019502c0051a127f9442b81e40c00918002bc00460630000047c007691763000000000000000000000007706506c000000079000001c40025c001cc801891887574637000006800000000670000002e00000374000000074a38001c37b070
  | 1 => 0x203000008820e67c00124c04ec000011c00000000000000000102000000007f8e40000000784000019200000000005ac0010c0068413001b826800365ff23c000580e000004c000002160000018000610000000000095001430000000000002210002f2d92496d9b618ac5d24d0719a061121cc004891b0950a001a7538002107e000006f83600064000000005b19c005992b00081000e698c6c0ac9e604b3
  | 2 => 0xa6000a70000000020001b700000000a97500000059000c5001c173a5572800049d875400000004fc003780001c000000000136000410023a000002709300000001af1ac000023e0004e000b426400001ac001f900000001350208589800001490000098409805c5001d6000000004d54152000006f110000d50011972e2842400000e8160c93c84500000724004003c1e8828100071c561d15482e53
  | 3 => 0x77d1e030000000003d71088000006956c005742100df0000bf0000081cad2747c001f50000000111000aa130003b4004dc000000000000000003c406000000000000000000ee0002a0010f6084a00000001264b97b000002284835c448880063c008ad015fa3000000000000014215c003bc00000000000089c0000000000ab00000690000000000000001f16b800001b00000031800000003880000000000a2
  | 4 => 0x1de8643e8bc0074d910012756037000008a4000000000000000007e132000000000076cbe0009600000000000025e8340058d29000004b1e07ecfc001b4989a60003a001230000062a5d960000000026d3900000950c80b24900000620db00000000008ec000000000097001d778d6c218a01dc004c4ec002423940000000000016e400000000000031000001e71a80000090000000e4006a0e455c47568e9
  | 5 => 0x5050700061000008b4f687c00000000000000000001b1000006000039c001740010000002310000d38c00708da0000080965000001e0009640062c7190000000520b4000000000000000ca0000000241000a842c004752000000000c3000000015c86cff000002361c0e244308000020800000980d1000052e400000003f4ba0000000000000007f5a97ac000008361c874100000000000003523500213
  | 6 => 0x3e47200000342458500000000000b100000069795c23371800000000000022c5c000c10cc00000d8615a30000000108291f30c04f00000000000005a0000000000000000000000000000327f13a7758338400000a50022c674000000a000003dc534d1ea0021d1b800000000d0005a0d30000000000000006797a00000000000000095c009497300000658003483b8f000000000000092c0000000000000012f
  | 7 => 0x8fd250000006410260b50c62e1b57d1406653c3f945f6794b091d72090280009108ccf3e800001cd0000059c8e1440015000578c70019028d16001752304b09d78001e80024800000000008d89200000000000540005c00878000000000076001d000000001ed000a10000084000000006d400000007888989088000b8000d600000000005a8000016e4500017d2800160000004fa0a79800438008316433002
  | 8 => 0x11363800825a200000000000000000000000000021595800485b66f4dc155f2721ee25177118df2ed3c7a515000bc7dc7d5557f0017600000001bf000006640000000000000000000000000003d61a4f4eb2dd1a502321ec0093d69000006a80073c003c0000000094197001ef000002ca431a000000003f800001f46355f0994a32c000005e6adbb108005580000000930007e8e0074000016f
  | 9 => 0x2344300000159000356cd0600079001ad2f4000000000000001c0000008194d7664e001610012d92804000f80010585d6200211050000022300000000000000000000434ce000004cd4b07c6f334006c800650000020f00147000000009f20029
  | _ => 0
private def shiftBlocks : Nat → Nat
  | 0 => 0x1100141800824220044608c2001c22084a098016588060904008121000040040008000000021000008001400a00016621028020203042748401004200244308924081001940400c09080210000001e46
  | 1 => 0x21000400902008800100000008300060020020040120821020001002108001100000046000801000e108500000001006110021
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
  let b := w % 211
  let v := part (shiftBlocks (b/128)) 5 (b%128)
  let p := (w % 1229 + v) % 1229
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
  (.node 0x5fc3d624 (.page ⟨0x145a19,3,39,0x40809e4f87f27ffc8d22bcf6fe42e6ff41f401bfcfec37d212a9f7b740809e3ff7c214f0b03e96fd3fd8fc12f1f8c04d87f630f0c9539b89098722f7dff145a3c0388002a6cf01e12fd737f8b719c180800290804fc8048cc020b993da0290804fc8048cc021fcf29813c1b68f049aa2cb910dfcdf⟩)
    (.node 0x11e87301c28 (.page ⟨0x10801f01220,3,29,0x1c80c0b8901180808004ffffc820fffcc003e6ffb3f82f88098702fedff133fd81978809871ffd80968105bff9f433fdbfb7fc02ff988027f9fecfd601afe20380e89002ff988027ffbed88802d88718898080800abfe4b10380888013f7bff88003fb80808e03fffff20bfbc080803480bffff0⟩)
    (.page ⟨0x12802001110,3,27,0x8ebbffe9408a98081f004a9bfc7ec0282c280b7a007ffbffef8048080808c01a1bffff9830be0bfb8ef16c0c88004808087fa0193f6bfffd015c080870385bfe0af04f0ffff82098701938ebff7b90184e2fffcc0088cfff3f87fe0807fb380cc944cbdffcbfa03c080800283fcbfffe203c0808003f88096a60dfffff2⟩)))
private def s4_1 : Table :=
  (.page ⟨0x4150500400c02,3,32,0xe808080808080806bfedffc8080808010f597bdb3fffffff020808080808c0b82cbfebffff409bfa7fdffe08040abff809880099ff081c0888825de9ffefff88602888080808003fefffeffe080079ff08280a7fa1c808080801ff081bfe8863fffffffe2039fc08080809e3fffffffe207df8ffd8097e073faffd0be1ffffffff202df84888097d001a08bfcffe0b803809fc81bfcffe0b8748080aff85efbf9bfd088419c8880b0871ef3f7ffcff920cc8780b08604809082c0848202c083ffffebfe⟩)
private def layer4 : Table := (.node 0x17e58600018 s4_0 s4_1)
private def s5_0 : Table :=
  (.node 0x43606558 (.page ⟨0x10c61d,3,40,0x6bf23801d8040801ee918060101098512ba02bd99b40c811a874e882ff12bff3c8430800fe51806188103c03ebcbb01a788098701bff7f506bed7de01a78809873ff883209903bed7f44187e5048ae9fffa02c7fe10a7a328fc⟩)
    (.node 0x45e0f895 (.page ⟨0x4360b899,3,32,0x3cc8109873ef1f35ff0189029e4069a06bcd1830280a6c501cea00187a218ec02bce78e4083c745bb6ff03ff23eb09b02c080847faaf2609018fc66e6098a2ff110810fa27df48a02c0aafc3ff9b41fc0⟩)
    (.page ⟨0x4660d899,3,39,0x3df9060907fe20381e09c09877d8ff401c1e3800dbcecef01b89f7fe201fed09008c2ff8718ec0abceadd438cb7098777d7fd03dff804c0800ebbbfe406c0f3ab3d98a47dcecd08c08b25f51bff06fc97840380bfbb3fc0c501bf8ced03a7fa019886209902fcf7f404ffd88006c0abc44080b801ffd784⟩)))
private def s5_1 : Table :=
  (.node 0x5940da19 (.page ⟨0x5380da19,3,40,0x42f0801ee909873ff797098730d2fe4abee704e68001fbc1d40396b80180aae940809e0ef49fb1089001e8e0098f8201c1dcc009873efb960185883fe8800fe534cc8803808302e7fe45b5f331b8069a35f9e01389e4c440808e20993fb9a5189029e433a0d601e7e409c7fe7e84a3⟩)
    (.node 0x10541001230 (.page ⟨0x5b513126,3,36,0x1804808086028087f01816fa03feffe3fe09877fffe5288080949220a1fbffff8001bfe0e040808e01c0a39140808001bff7f21dbfecfd179202f0ba8f46ea9b06e08139a08f02b0bf458ff46c9c33bb800af7e241f982069a3a908003a88642a1f036cf8c3fd09345a6964080bc⟩)
    (.page ⟨0x10541300e09,3,40,0x1bff4990fe5209903ffdbeb209902ffdfe71820817fffe5180601c0808117f4bed7ed40f8807fb08007c0e88e018097f603f7bee3fb7c8106021bbf04bfe4a10380809e01809ffe03f7ffd3fb0fe503fffc8401c0988f03c001bfe4b1180180a08407f7feeb8318f85f8709873ff2fb0987⟩)))
private def s5_2 : Table :=
  (.node 0x10b8190242a (.page ⟨0x10800300209,3,38,0x18902ffe3ed88340dff018907fb08003f680b6960580a5fd03fffff201c083fe03fffc8401c0988f03c001bfe4b101809ffe03f2c080880bffffd2892ffe02ffb7e318902ffe3ed88348804097f0189023fefff7e931b802bfe7c0098701fff3f904808080028088880601011790408187⟩)
    (.node 0x10c42d01214 (.page ⟨0x10b81f0000d,3,39,0x7809bcf02ffceb931b87fe4c0409bff3fce8c31b84080bc03c080803fce8c31b87fe4bd3fea8b31c6018080ae083fffbc7ffffd03eafff0c906fff2fb098703bfe1ff31b802bfe7c0098701fff3f90480808002808888070116f203f6bfbb8741f409bfec8f03ebbfd3fb06c0afe23fe89e2ffe⟩)
    (.page ⟨0x10c82001c29,2,40,0x5ffffd12fff29fc508c7f96ffddf64f087a7e1c741c4210c5c7cd7fd49e17bca21684393f0e1085f8cffff6b061086347fffff91fd6ffffb88e1085f8cffff6b1e1085f638e9fae42618561ea0fd6ffe39a92108f20bfffd48131744219de03ffff9034210a41ffff2028421080bfebe3028471bc3fffe41038423fcbffe9fd7edffda9e47eb7ffe875fffffd2⟩)))
private def s5_3 : Table :=
  (.node 0x111c3c00288 (.page ⟨0x10f80300015,3,38,0x2fffbb801ffd1a637d27fe4ce07ffffe203f2809ae702ffdff104bf81ba06fffff003fffff206c19ca003ecbffbc301ffe4bf06fffff0209903ffdfd913f2ffaa9c0980f68f07f5bfebfe02bfcf840bc0c8ee01bfff8402bfa0e0188e18902ffe02ffb7f218902ffe3fe7f217920e01bfdff108ff087fffe5409891⟩)
    (.node 0x11741805518 (.page ⟨0x11300600d42,3,38,0x4880188e01c0c7f204c080804080807fc08e3ff20e01bffff20180808401c081e01e010113e8ffd7ff0dbff78418ec06fffc9c07fdc097f10bf0ffba950bfcc0a8f1098707fff6db09870bf7c09094048bffd4832ffe3ed9c401a6bc3fb9b410bc07d47fb08002c09ea0309e2ffe04ffe9d2⟩)
    (.page ⟨0x1178070140d,3,37,0x180988f1087bff6f909877fffe503e9c093d301ffe4bf2091bfeffa07e1c0b08005bfdff6209902fffbb802ffe4bf07ffffe21086808ca923e7c097b60bffb88e0780c7fe03ffb7e403e980a8af20990bffe08306fffff0209903ffdfd90ffbbfe09b1ee9098703fef09048801ff7c0b8840e900abff8f1098704bfefb501809f977fe1b4⟩)))
private def s5_4 : Table :=
  (.node 0x12884003d22 (.page ⟨0x1220190020c,3,39,0x9c0f1df0affffe20487ffe0b803ff80869f02c099f406820bf7ffe9f103ef808f9203d5bff18616bfcf8230fc2c8080821bfffff38907ec808cf703f7ffd7f527f01a8096920ffaffd18218ec06fffc9c03f2ffdbb207b020c00cbff0be0180a7d203d3bfd8bf0e9010f824ffe7ff098703cffff0840dffffe204aa80a69101c081ff03dabfcdd32ffe19bfceba2ffe⟩)
    (.node 0x134001000c1 (.page ⟨0x128c0b0142a,3,38,0x3babfc8b720c012fff7b8098703d5c08ff52ec080810488ffbdd310bc21c0b1c33c82bfeca10880808080179240818703d2bfdbed1f882abffff240818c1880ffe4840881c0a08d03bbbfcbdb37d212ffe0a6209922ffdfa907e9ffe6ce37d219bffeb803e3ffb9f626c0c68e27b0fffbf1069a04cdffe5ff03d3fff3fd1f881abfe0fe018080800dffffdd⟩)
    (.page ⟨0x134020010e0,3,40,0x7c868091a80bf7ffd8c72ffe07f1bff7cb68998084bd048080808003feffe38209877fffe50480808080179240818707a8fff7ea069a04bfffc88031b80cffe4a103f2ffeaa731b80895bff0c657f8bff2fb03fec080fc048a80a08013dc808280088afff9c302ffe4bf3c968087f0179207feffeace07eafff9b007ffffe2408e8085aa03ffffffe40480c098960399ffe2ca21bfe0f83f8235ffc0ff1ee9⟩)))
private def s5_5 : Table :=
  (.node 0x17141801214 (.page ⟨0x15801500c49,3,40,0x488809bd1088080808003c0878203fbfff88004838087bc1fe9fff98203ddffd0d904ad80afc804808086d60487c0808004c0818773fbfff8c20387c080a004e9bfe09c0dffffdd03eac09fd90affe4a10c8bc0a3a7038080fc03ffbffdc90385bff9bf04f9bfe4f301809ffe03f5bfbbb218902ffe03fffff88204898088c50481fff7ac048080809e0ffcc080b004808087fa6882fffc8503fdc082d307fdffe7be058091c007e9ffb0a907de809ff00caf809fe1⟩)
    (.node 0x4160541000411 (.page ⟨0x17f40a0001c,3,40,0x20848680878103fbbfe78f058091c00bffc084b120808080801080c080800e1fc3fbbfebe10380809e01c097fe0bfbbfdfd50380809e01809ffe0fffffe7f2179240818707febfdff701809ffe1880c0808e1fdfffbfe3e6188080809e0880c097fe7fe7fcfffbe20480888e408ffebfe4921ff0808097f21880c080883ff7ffbffff801808880bff88e02818fe3f6ffe6f20488c0a0800c8080808c0481c083f00bfcbff8c30483c0879007fbffbfb70482c0bdf603fd80828004808081f8⟩)
    (.page ⟨0x4170180400450,3,40,0x2c087fe088080808027febffc810ffffffbc20881c087fe01bfaff5ffc6bc31b80485fffff001c0809003fec080ae01c0809002c087fe03f8bff7c41883c080ae0480888e0ffcfffe8c07fffff9e6069a038081b808808080bc1fc3f5fff88304848080800380808801bfffb904c004808083fc03fdbff7d317fec080b00483ffffc104c018808080801fbffdbffbef01c0809007febffff01c808080801082bfffc101c0889f07febff89d03ffffffd4⟩)))
private def s5_6 : Table :=
  (.node 0x4370600100005 (.page ⟨0x42001c0300421,3,36,0xbffffff8414808080fc17febffe8101c081ff5f83faffd7f320a481c087c2028087f07080c094dc3fb3fcfffbc31fffc080ad1f8c82ffefd2019480c090bf1ef7fbffdff108808080804c83c0908c23febfeffc03ff80a0870480c080801fe3ffc087fa108380808007ffbffff50480c0808b1fc7fcfff7c804808080be08808080801c808080801082bfffc108808080bc1f9bffffefa620cffffffcc0408080c09a9f0bfdbff9fe02c08682029feffdbff9f01882bffff0⟩)
    (.node 0x44a0180400e02 (.page ⟨0x4380100300204,3,40,0x3edbfcbff3f06c82c0908f1ee082c096c301c7fcffffb81eb881c080c82fffffe8fe3fffffffe22ffcffd0be488e1ecffdbffe840184878081cf53febffcb1019ef3fabfba8e388080c7fe1fffffb7e43fb883808a9d01c0a88040c482c097c207ffffffc018808080c003ffffffc007fcbff8fe03c0878214808080c01edffcffdfbf3fffffffe220f082809d9c1fb0818083f00bffffff8413fbfff8ee0480888e17fbfff7f20480888e03fcbff88a02bfffe8018087920e18808080ee1ffbfefffc90⟩)
    (.page ⟨0x44b0180400e02,3,40,0x1c080903e8c82c088802c8080808f7febfaffd7ff01d0808080b00882808088019ffc81c08bea20a080c0989c3ff7ffbfe8821fdbfcffd3e0488e2094838080807fd3ffffff8413fbffe0e0108280809e028087f0179240818701fef3fbffd7f101809f970188808080801fd4848088ed248080808060a3febfe4923e93fcbff3a201d0808080b002c08eaf07ffbff1d91482809fe701dfeffd80809f0480888e03fcbff8911ffbffbfffe10480888e5ef3fbfff89157ffffffe21ff88180869d048080808020c881bfe682⟩)))
private def s5_7 : Table :=
  (.node 0x4f50100300204 (.page ⟨0x47e03c0100090,3,39,0x3dfec818083c34087fe8080b80880bfffb91febfdbff8ae0480888e04c083fffffed45ee7fbfff9bd0188808080801fcfffffffc1048094808087c13f93fffff7ff01e09ffeffe0f07881c0a08f5ec883c087fe20f7fcfffdfd038081b802dfe8808080cb3fbffaffd7fb20c08580a7c93ffbbff89f209081bfdffa019ccc8380a89701efffffff904197faffd8ef01bfbbffffffd020cc82c090bf1ff881c090800180a3fcffc880209c8380b7c15df7fbffe0a021e48180a08001c0809002c087fe1fd7fdbff7d202c087fe01a0bffcbff88301809482c084bd1fd4818082f4⟩)
    (.page ⟨0x4f70800801050,3,40,0x2a8680848380a7f21a81a08c8080808c15fedff3fbfff8821c808080848087fe0bffe083ffffffc40281e088808080bf408bfffffffd01fdffe7fbfff7e401ffe0848480889f01e098808080805ffbfefff7ff01fddfe8818087f20282a097fefff88e07fe9fec818088810180888080808001ff9ff3fffffff140848080808e0bfffffff204818087fefff88e0280c084818087c203fedfeffebffec0408c81c081fc109190fff3ffffff830b9eac8080808001e1cc808080807fbffd8080f514c0bc82fffff83febfbbffffc1481c0808f01bfffb906808fffffe4ce01bebc81c09b8107a1b7fcbff8bf208083c087c11eb4808080c0418bfbfff89f01c0809002c087fe1fe3fcbfdfc4⟩))
private def layer5 : Table := (.node 0x121c1701a18 (.node 0x107c1701224 (.node 0x5201e232 s5_0 s5_1) (.node 0x10f039004a2 s5_2 s5_3)) (.node 0x41f0580600403 (.node 0x15701500d09 s5_4 s5_5) (.node 0x47a0280900460 s5_6 s5_7)))
private def s6_0 : Table :=
  (.node 0x15b6ab (.page ⟨0x10029d,2,40,0xf3480a5ba9791ca2d0243c4dccdae5938c5cb3be5b5dba2c9536486ec184475c8f56c8711db2dc0df341f2d04ef151e7ff0f7be1f0819df8881202887ec812f2f06ff8a2113ea43e4207f5498baf32⟩)
    (.node 0x40b0147a (.page ⟨0x15fab6,3,40,0x3ff4df40aab87fe1b4408de402c098f603ffdcac9f088010805bff658b0183ed02ab89288b58fc0f94088008800880088018ec0880088008800880079408800880088037fe428601bdfa108208ec0880088008800880189001c6e9⟩)
    (.page ⟨0x4140009d,2,40,0xffd3c66fe22100c2028d1102407c1082bf9b552407f092173ff01e4055c07fb8e24a8c09390f820e2101e6088411780f171e32c8120c81b780f20ffd23d0c239⟩)))
private def s6_1 : Table :=
  (.node 0x4190323a (.page ⟨0x41703e3c,2,40,0x2e307f1943cf8184051a3202807830b2019ca81e4035d220480a01f09907eb5c992028078213201bcf6be543080674d0ff43e2e3f0613cbf5ce51f2e1ff1⟩)
    (.node 0x42001639 (.page ⟨0x4190462e,2,39,0xf201c647c18490b9203830f7e3f58c511e90a72806f28220883206d54901c1e15ffe1e4035d220480e0e13202feb5ba07ffa5f8bc51ffc57a8f48b1e2a30⟩)
    (.page ⟨0x42001a99,3,36,0xfa25ff0189018ec17923d9cff688f3ff23fff2e9311fc028014f9403f0108873e9fe13ff2408fa37feb8207e2769e02800d840cdc0c9002801592028002fec6d901c0e8830fe007b00890⟩)))
private def s6_2 : Table :=
  (.node 0x43107d4d (.page ⟨0x42f00497,2,39,0x7f3823940e27c7f28884110e0a0180603dd110a1e782d30880a787ea9ca3a23957abcc11780e991403c18490b92028060c3df8fc67140dff144224c7fc68c030822f8⟩)
    (.node 0x43a0621d (.page ⟨0x4320005d,2,35,0x184ffff9f1465b89be051d3e9cbf8b7f49f9b43a6dc243dc7c7c50d5e07196ffe28e83083e74dd03c84117c41d15f3eaee1d1262e1ec0bca105fa7b732dfd27e73dfa27e0dfd8462180efb2⟩)
    (.page ⟨0x43b0d8d9,2,40,0xfff226f17262ebcc89f9f6947cfc3bfe01ffe449ea4cb7179907f1ef7e887d91827fea2fb01c104212dc3da8280784b40788bfd114038307f3c4b819ca05bfa44977c4b4078ab213246cf96774⟩)))
private def s6_3 : Table :=
  (.node 0x458106a5 (.page ⟨0x4450c559,3,40,0x1929001d9e07c8109877fb7f4188e18902ffe3c92e803ad980f840fe509877fe8920fe5209901bd838214fd6ae544fd01beb29f41c7c776f4098c07b037d23ed6bb01febbdf02bca008e003c00ccc0efc08963ca3b960907fe23dfdbe79da⟩)
    (.node 0x46f05699 (.page ⟨0x45b00299,3,40,0x180f8fe0fe5209979b3e601e8803fc401c09c6ff03ff26f92488e3bd99a28840198986ff03ff20187a20fe5098717927bc8a302b8813e90c203bc9c0fe520993edb8268fc0f840fe5098717923d80827fe204fe908603ad981ee909871792⟩)
    (.page ⟨0x472080b9,3,40,0x71f8068201908e3ff266be208119cf01fff5990987179201bfb0e31fa318ec17923fcffc0fe509877fe8920fe520993fcf8a18ec17923afbdf43ccfa3dafb502ebf07c8109873d839538800284c0228f02812fb7069a01e13cffdd7fe2⟩)))
private def s6_4 : Table :=
  (.node 0x491038b6 (.page ⟨0x4821351b,3,40,0x2f9f18e17f0e9017923d888e01d9e06c9c0fe520993fcff40fe509873da39641d7e101858817923daba442bfad38f7c401dfe244e8eb108f189029e4069a3fcfd229e4069a3ed5b401918e7fe6f118ec17923fd08918ec17923fdfe13bbb99⟩)
    (.node 0x4a70f837 (.page ⟨0x4940028d,3,40,0x27f9108f6ff801efbd20cb3fe4811fa30fe520993bdae2288471f826a001afe20191fe40a39336ac8d09cfe8069a3b98e204e0c802bee8b07c81098717927fbbee18902ffe3fcc8a18ec179201bfcffb18ec17923fd08218ec17927fdff62099⟩)
    (.page ⟨0x4a71543d,3,37,0x6c9c0fe520993fdfdb098717923fe0e320997fcf8a18ec3e9bae01c8ca3ade842ffe02b9fe26880297dc3ee69148805bc03b9ec404e68001ffefa318ec17923ec0f8178440f8fe0fe520993ee3e66c9c0fe520993aabe22ffe⟩)))
private def s6_5 : Table :=
  (.node 0x4d4012b2 (.page ⟨0x4b800299,3,40,0x98717923fe98a3ff6dd20993fcfff18ec3dc2c501808fd242908802c085f40fe520993fd0820fe520993fdf8709873fe7f40fe520997ec0801784018187e7098717923fdfe7098717927fdfe720997fe8ee4092f57fd49c18ec17923fdfea09871792⟩)
    (.node 0x4f001a1b (.page ⟨0x4d80028d,3,40,0xfe520993fd0820fe520993fd0820fe520993fcf920fe520993fd0820fe520993fcff40fe5098702bfe8920fe520993fb8bb098c3f823ec0fb0280a1a33ca9af44dbe0179201bfdfe3098717923fdfe7098717923fe0e320993fcf920fe52099⟩)
    (.page ⟨0x4f52bd66,3,37,0x108f098c0f840adc0e9017923ee6f1689a7fffff0fe53ffef4098717923fd08e0fe57ee18917840181888309873ff6f909873ff6f9098702ffe7f40fe520993ed7840180f8fe0fe53fef9c18ec17927fd2d17bd09535b1db0184b5f5⟩)))
private def s6_6 : Table :=
  (.node 0x52c012b2 (.page ⟨0x5150189b,3,38,0x98717923fe98a3fe7f40fe520993fd3820fe5098717923fcc920fe520993fd0820fe520993fd0f20fe520993fd0820fe5209903bfd0824080800fe540838020993fd08218ec3fdda212b01f883d98aa02e7c83ecdaa4081e0018189be⟩)
    (.node 0x54601296 (.page ⟨0x52d00299,2,40,0x4c5dffade87f5498baf327fa17f1f143faa4c5d7993fbbfc99181fd5262ebcc85fd6e942ce7c77f95c361380710c071bc3fbccddfa99fd5262ebcc9fe9de01c6f0ff6e5a1fff8fc9308577f65b8bcc9feffb44c5d7993fdff5c98baf32⟩)
    (.page ⟨0x54801c2f,3,40,0x19e01f883fb8ed079318902ffe7ffdb83cdab802f8923feefa19e07ef6ea038088b67fe7bc03819d893fffe03fea8e20c0179202bfceba18ec179201bfd0910fe53ff09b0fe53ffff4098717923fe08309873ff6f909873ff6f909873de48801df8d501ffb⟩)))
private def s6_7 : Table :=
  (.node 0x57d02117 (.page ⟨0x56f0009d,3,40,0x19e00e9017927fe6e77fc3b420cb409ca03ff6f909873feaf40fe5098717923fd0820fe5098717923fd0820fe5098717923fd0820fe5098717923fcc920fe520993fd0820fe520993fd3f20fe5098717923fd0820fe509871792⟩)
    (.node 0x5a8024e3 (.page ⟨0x57e001d4,3,38,0x488e7fccbb18ec3fe79418ec17923fdfea098717923f9ce20fbd20cb3fdfb520cb40aeda3fd1a637d23fe6923fe88040808040808029e43fd69c3fc8a437dc408a9c1f88069a3fb0df29ff25a27fdade02809edc03bfd8f805c094b5018081c01792⟩)
    (.page ⟨0x5aa000d5,3,40,0x18084a514bddaa102d0864080803fb0e920cb3fdfb520cb3fdfb520cb018090804080804080804080803ff0804080803fce8840b1f8409de440808040808040808040808001bfe8804080804080804080804080804098804080804080804080803fc7e1498701c080800cbfc080488e3fb7f2488e⟩)))
private def s6_8 : Table :=
  (.node 0x10140400215 (.page ⟨0x6110142f,3,40,0x480bfff8f320e120e0a06020d010480fffff12085e4bfdfdf028094af3b988044d08040808040808040808040808040808001c09ea44080804080804080804080804080804080807fe0e940808040808001c0808040808001bfe8b101c0989a408080408080408080408080408080⟩)
    (.node 0x10280100055 (.page ⟨0x1018030020b,3,40,0x3fdbfdbcb40a0ff3fe7e517923ff8f108967ffefc0e03fdbfdff1601808088717f27fe7f317f218060203ffffe7ee179240818703ffbfe6eb182818180808080c030116da1806024080f70e⟩)
    (.page ⟨0x10280400214,2,40,0x901c1820857590a01e08217fff8ba20480a01830421ff1feefbf4c2038c033f609ffd2100c2391ff7ff621e1421084037ff83083ff3848ffc07900fff6975719220480fe1⟩)))
private def s6_9 : Table :=
  (.node 0x10400f03238 (.page ⟨0x10300600e0b,3,40,0x609c01bfa7e4108f108008900ee9403e08890ff808983fb7ef18902ffe7fd09127e808967fd0822ffe3fdfdb18188707fa7fe7f317f218060201bfffff03fabfbffb018090802ffe0882ffff8803fdffc98917b92020993fff903fe8fe⟩)
    (.node 0x105006010b2 (.page ⟨0x1044030020d,3,40,0x18040301058703804020100c040ef807fa7fe4f30380403008070116f2204080f703f8ffcc9b3fffe90fe504ffffa201809ffe03feffe08209877fffe503f9ffb7fd309e2ffe02ffd08202808f81018088e41792408187⟩)
    (.page ⟨0x105006010d2,3,40,0xbc004020204b801bfea8e10f801bfd4fb2bc504ba3ffad6018084ba7ffcb604ba3ffec920180403013ff1850bc0018083ba03f6ff84dc4fa22ffe7fd08a0fe53ff18b2ffe03bfcf920fe518833fd9880fe520997fd882038903c0⟩)))
private def s6_10 : Table :=
  (.node 0x105c0c00471 (.page ⟨0x10541400099,2,38,0xff5e9846e2ffeabf7ff1d812501fa01a5b07830420ffdb8e05027f8ffe072c3ff3e5073816983e082107ffd47a38433df8fdbffe74d27ffc7622843f9bbff2c74508521b0c208be03ffdadd5e6438423ff8fdcfff9090ffa⟩)
    (.node 0x1060140001d (.page ⟨0x105c0d00435,3,40,0x1bf9dd47ff2ab0e8539fb24823fa3c340833fbebd5a823fcdce2011d00688088816b001bffbb6187fd6c02dfe02803ff9ba04ba3fe3c340988003c2402018070101bfffff03c003f6bff8a001bfd5ec7fe8a041f47fbe8c189029e4⟩)
    (.page ⟨0x10601500219,2,40,0x71c07fec4202813fc0c21016a4480a01f042ffdbf22730881a01c106117f4584210a2206807060847edff939ec3fec0700c17bc1e782d3068078210a78⟩)))
private def s6_11 : Table :=
  (.node 0x10700600e0b (.page ⟨0x10640900466,3,40,0x7fffe5179240818703f7bfbaea189018ec06fffc9c03f8c081c210f802bfe59d01ffe09b1ee9098701fff8930180888b7fffe5179240818703f5bfa1b5188e40909e0180b7d43ffaa201bfd5ec40aeae01bfb9f2189029e4069a3fc7f231b8069a3fc8ae7ff7e0108027e801807804⟩)
    (.node 0x107c1701949 (.page ⟨0x10700c00e29,3,40,0x29e40180869c3ffaa202c08080069a7fd08229e4069a3ff9aa069a3fd9df26a13fcebe40aba8069a7ffaa2069a3ff9aa180805fa7feea311e17ffeb84082c8601008060203f6bfcfb218ec06fff39509877fffe507f7c081dd7fe6b903c08ee00987⟩)
    (.page ⟨0x10800300469,2,39,0x17fec4243fc6108724ffd21f4421b9c19086ff35e64184218b9fdcffbbda0a10fe304ff777c869ffbf187fa95c3ed9262effe2707e302ffaf8c061156f0cffdfffe60ffc3181c301845ffe46ec1085084e793fc90c1ff82470ffcff90ee0184218b9790⟩)))
private def s6_12 : Table :=
  (.node 0x10a40c01433 (.page ⟨0x109c0400e26,3,40,0xe903fc7f1109f19a1380403010e8f3fd08018902ffe3fd9ee1f843fd79009fc0e9017f23fd9ee4080900dd420180810f03ff0ec169201fe7ff7f006a0018080f203fdbfdc8309877fffe503f7ffeb9318ec06fff39509877fffe5⟩)
    (.node 0x10b41f00447 (.page ⟨0x10a40e00c27,3,40,0x3ffceba31b803ffbeca41f47fbe8c0180908011b17feecf30c860100c047fd6b809fc1ff8068a01bfedf703f1ffc39e109f07b017b909870affccbf1890038097f4179203f7bffbc304bfeda801c097a001bfe8fe7fffe5179240818707f8bfdbf63ffff040a6927fc1fe27f0⟩)
    (.page ⟨0x10b80100095,3,33,0x98c0f8418ec17920cbfa0dc609c01ffe7f217923fb0df388f17923fb8ee18902ffe3fbfd2200fa008e01f883fd9882ffe7fd8820fd020200ef807fa4080fc3fe7f617924081867ffefa⟩)))
private def s6_13 : Table :=
  (.node 0x10bc2901417 (.page ⟨0x10bc0100095,3,40,0xe900aff97f259fe0e907ff1f83fc5f65a827fe78109877feff40e9010f83fb6f929e01c03010e8f3fd08027f519ff3fe0880e8410e81008040401bfeef810f83fe7fd7f08880ff83fee9010f14080ff08018086fa⟩)
    (.node 0x10c80b01c2b (.page ⟨0x10c0030044b,3,39,0x37d27fc08e08a037d27fd0ae2ffe100e023fe7c217f20180808403ebbfc6c80b80808031b806bfcec801c0b88002bff9b840888003eabfaffb17cf20c005ffeff206809fc602bfb6f949870180808001bfcf8801e115d819ff3fff907fe1b401809fbc3feff103d04081870bc0⟩)
    (.page ⟨0x10c80c00059,3,39,0xf809f8840888003febfe5ab179240818703eabfbb8230fc02bffe8811bff4f509877fffe5179203e9ffb4ba17cf17b9098707ffc7d317cf17b909870b8094cd01ffe8917fffe52016f203ebbfcd85078087c42ffe03ffc8a007d43fe8ae18902ffe3fffc4038080bc7fb7f240908037d2⟩)))
private def s6_14 : Table :=
  (.node 0x10e00a01a1a (.page ⟨0x10dc0100087,3,38,0x2ffe01ffe89103ebffdbfc0f842ffe02bfbf8619e025a20cbfa0dc5a82069a01ffd9e21f883fb6f929c03f0140a69d3ff8ea3fd79829e4069a7ff8ca203fe8fc1880069a01fe3ff6e906a13ffade069a018080c820100806⟩)
    (.node 0x10e81800455 (.page ⟨0x10e40100096,3,38,0x3ffe4a10480809e0180888b7fffe51792018003e6bfdbe61f8801c0809002ffc8f827f0179202bfd8e60cc0a0807fc89827f07feff41f883fe0f83fde90488e3ff8ba30103fe1841fe83fe088409efc3ff1840ff808987ff7e808018086da201806⟩)
    (.page ⟨0x10ec030020d,3,38,0x9bfb7f218902ffe06bfeff2088001bff890088007eaffe0c801ffd7e1109f1ee9209905ffd8e006809fc602bfb6f949870180808001bfe6c119ff069a7fe0864099a0018080c04085a23ffade018087920c0403e8bfdfef098707ffd7f207b017b909870dfffcc31792408187⟩)))
private def s6_15 : Table :=
  (.node 0x11080801216 (.page ⟨0x10f82e00095,3,40,0x180888b7fffe5179203feffe08209877fffe5179240818703e8bf8bd71fc4108f10bc07d42ffe02bfa68320cb06ffdfa5289f2ffe03ffa7d520cb07d403ffe7af098c3f8201ffc7f212b03ff4df2ffe3fc1d201809a9c408de403fffffeb8027fffe30203eaffd38118902ffe⟩)
    (.node 0x111c0a00158 (.page ⟨0x110c0400294,2,40,0x7ff97b07ff86b0c20a10fef048e07ffff161f29ff7ff2642108c1fffffd25ffd8de9fa9a610a4a2184671f161087feffca5f5e643e4ffeade21df64dffab2b077d913fe9d3ce8471ac0e3a3ffd494038de1b084ab817fddf78d08ceba1fb9fef25e64601bffcdffe58d07ffffaabcc87fefff4c6501ffffdeaf32⟩)
    (.page ⟨0x111c0d0143a,3,38,0x189004bfcfe2188e10bc37d203fdbff98304bfe4a1098702fff79709877fffe504178e0403feffe9857fffe5179203feffe9897fffe517921003e1bfffff08ffdcee0e900dbfe8f42ffe06ffe58a7fffe5179203e3ffdcaa3fefc020c0179205bfd8fe07ffffe2058080be04c08080⟩)))
private def s6_16 : Table :=
  (.node 0x11440e0201e (.page ⟨0x11340100095,2,36,0x38437ea0a10fe6effc3151c217fc07fcfff7fd1ffd4a01bffc1840b0843ff7fe3fbaf321fabfedaf2642108e090e423dffc3ffffd55e643dfbfff5a238e89fecfd7443ec8c037ff9bfef3da64601bffc4fff90b37fedc381a7a838e8fff5ff40d3d45ffdffec5087f3717ff7ce0b0872f6⟩)
    (.node 0x115c2901417 (.page ⟨0x11480400294,3,40,0x11c0838509877fffe503fc8093b501c0808e018086d63ff9ba02c087fe03e3ffd8991f887fc7a719e01f8804bfbffc098c0f8418ec02bfd69819e00e900efff1ad01809f977fe1b4408de410f803fdffd5b72ffe01ffe8917fffe5179203edbfeb8d118091e0069a3fe6827fffe501c09bd103fdbfe4ca7fffe51792⟩)
    (.page ⟨0x116007004a5,3,37,0x7fffe5179203feffe9897fffe51792048080808003feffe98907fcbff3ee0e9010f80bdbffc6fc19e00e9010f80dffffff7fc7a719e01f8804bfc98827f0179202bfbf8619e00e9010fff1f80380a6da03fdbfe5c67fffe5179203f1ffc4bb1ee909870487bff0e402808de0028090c4018080bc⟩)))
private def s6_17 : Table :=
  (.node 0x11b00400e26 (.page ⟨0x11940100095,3,40,0x179203e8ffbcb118902ffe13ffb7f218902ffe03ebffb8aa18902ffe13ffd0822ffe07f4ffe7b40bc09086069a048081f403d2fff8a2069a02fff9e40dffffff0180808f069a04bfb9e218902ffe02bffe880ffff9b201c0809002c087fe03f8bfa09c0280c88e03edffdfa007ffffe20bc0b08602bfecfd17924081870280018080f8⟩)
    (.node 0x11d80f0201e (.page ⟨0x11b00600e0a,3,40,0x180808702c09fc103feffecbc03fec09a93028090c4018080bc03ffffe0dc018087b903fcfff8b83fde9041f4069a3ff8f9028089867ffe90018080f807d8ffa8f32080988427f07fd89727f002bff7d1028087f003fbfffcbd0380809e7fffe5179240818703febfe8827fffe5179203fdbffcb1069a7ffaa2069a3ff9ba02c087fe03fdbfe4ca01⟩)
    (.page ⟨0x11dc0600d43,3,39,0x7fffe5179203fabfb9f2098c3f8201ffc7f212b025a23fb8ee10bc07d42ffe3fc09101809a9c25a23fe8c203fdbff1cb3feecc40b0cb7fe1b4408de403fdffd09f41f4069a3ff8f9038080fc069a018080f803fbfff8b20480888e03f8ffb5b3098c3f8201ffc7f212b07fe6af01809a9c408de4⟩)))
private def s6_18 : Table :=
  (.node 0x12240b0211a (.page ⟨0x11f40400294,3,39,0x180808f409ff507f9bfcfbe498705bfd5b70280988f07febfd9c138e87fe1b4408de402c098f603f8ffb6b2098c3f8201ffc7f212b07fe6af01809a9c408de403f7fff2a60e9010f805bfe09d01809f977fe1b403ecffeea211c0b1b80881ffecc87fffe51792048080808003fabfc2fa048099ef25a201bfe8a7179203ffffe7aa1792⟩)
    (.node 0x12482e0248b (.page ⟨0x12280100095,3,40,0x1380c0b83fffb03fed9802c09aba03e3ffd99b0495ffe6af19e025a27fda9b02c09fa702c087fe03ecffd9c00dffff8d5001809ec77fe1b4408de403fcbfd1a6189018ec1792038080883fe8c203fcbff09502809ed47fe1b41f88038087d207e8ffd9b90e9010f810ffef8810f803e2c0868e1ebfdacb01809f97038080fc069a018080f8⟩)
    (.page ⟨0x124c0400094,3,40,0x1bfef9802c098f603e8ffb88a30fc048cbffe8805bff195028080cb408de40880fffe9d179203fdbfc2ca38e87fe1b4408de402c098f603fbffbf8a38e87fe1b425a23fe8c202c098f603c3bfb0dc048080be1180808004ffffc81e80acc0209903f9ffdc8a1f8805bfe09d0580a7a503f6bfd0b22ffe06ffe58a04807ffbe5048013920480⟩)))
private def s6_19 : Table :=
  (.node 0x12a81800455 (.page ⟨0x12702001439,3,40,0x1bfff8408c084bd03fdbffcb10480888e03f9fffec001fff9b2018080bc069a3ff9ba02c087fe03e9bfb8aa18902ffe0bffa7e30485c0afd03ff6a029e4069a01fff98902c087fe03faffaf9b40d09d0480bfbfc338e87fe1b4409edc02c087fe03e8ffd9c51f880492c080a413febfc6d019e0038080881f88038087d203dcffd9971f880bbfe19707ffffe2⟩)
    (.node 0x12e42b024e8 (.page ⟨0x12ac0600d43,3,40,0x98c1180b6fa7fe1b40180a7d201ffff8803ecffd9d10fffffd80380a6da03f9ffbfca19e025a27fda9b02c09fa702c087fe03fcffd99a0380a6da03fbfff8ee0480888e03faffd89b01809f970480888e03e5ffbed0158099d3028080cb408de403fcffe29817b9209903faffcece03febff7e103e480a08424fff88001c0868019d20ffabfb7b2098c3f8202ffc0d101c0a880⟩)
    (.page ⟨0x12e84f02c0a,3,38,0x4088bc07fffc8103fcbfdcda7fe6af38e83fe78d0180888b10f87feeed179201c081ff03f5bff88207bfe0e80380a6da03fbbff8df01bfe0c70380a6da03faffd9973fde90189029e4069a3ff8f901bfef9810f802c087fe03fcffd8ea25a203f8fff9b83fa8a0309e2ffe0486bfd8ea0380a6da03e8ffd9b31f8803efffb18c⟩)))
private def s6_20 : Table :=
  (.node 0x1358350204d (.page ⟨0x130c1800455,3,39,0xf8415fff0fe01c0a88003fec08fa801bfef9802c098f603fcffd8ea25a203fdffdaaf01809f977fe1b403ffffffe40380a6da03e5fff7ed16ffe1b6409edc0bebc081bb1094bfefcc7fffe5179203feffe5c97fffe5179203fdbffcb10480888e07faffd7fb5001809ec77fe1b403ff809fac0480888e03fbffc08a01c0a8807fffe5179203f5ff97bf308831b8⟩)
    (.node 0x13a40a0246a (.page ⟨0x135c04000d4,3,40,0x10bc07d42ffe3fc0910180bfbe3fe8c203fdffdea10481c091ff25a20bd8bff2e129c08ddf03fcfff9a602bfecfd17920fefbfdd917ffffd03c080810488bfece312b0028080cb0480c08fdc7fffe5179203f7ffd0c10780958803ffbff3e00380a6da03eaffc0f8128098ae0180a7d201ffff8803fbfff8ee0480888e03faffd7eb0580a7a503fbffc0fa01c0a8807fffe51792⟩)
    (.page ⟨0x13a80100095,2,40,0x1ffe6f458427ff0fdbfff78a063084a7d1fb7ff5717246508e37a2c213ff87fcffdc95cd08ceba1febff733a2c21797d7ee7fd7f459180ff8fff1c8923884610b921484252e22108421082f321fbffef7f164601bffc4853fe85ee5ffffd992108477ec2210a43c3fdfffdfe4884290f0ff7fff7f92210a43c3ed7fe84302b42508407ffff181febff72bb54233d547fd7ff3bf07fd7ff987c5087f3717ff7ce0b0872f6⟩)))
private def s6_21 : Table :=
  (.node 0x14401302041 (.page ⟨0x14000900463,2,40,0x486210a46e485610f47e1ffffea9213843b5a9ffaffe98b07ffffaabcc87edfffcbfc5ffff140c61094fa7fe3fef4f42843f9b87ff86e83feffffeea2843f9b87ff86e83feffffeea2843f9b87ff86e83ff7ff9f283ffa10e4622843f9b8bffbe70584397b0ff5ffb95d8a10fe6e2ffef9c22f81c210b705084f321febff72bb1421fcdc5ffdf382c21cbd87faffdcaec5087f3717ff7ce0b0872f61feffff272⟩)
    (.node 0x14c80b0143a (.page ⟨0x14601700471,2,40,0x5087f37442148787faffdcaec5087f37442148787faffdc96d508cf551fefffefd3442148787fcffdcd64d08ceba242108421024210842101febff72f724210a6c3085a119d343febffe5e458427ff0ff7fff7f92210a43c3fdffe843438469080ffd842fac0bffbe70584397b0ff7fff7f90bffbe70584397b0ff5ffb95d8a10fe6e2ffef9c22f82c213ff87bcffdc94d13f423087d108521e1ff5fff2127fbfffff701fff084272⟩)
    (.page ⟨0x14cc0100055,3,39,0x480888e03fbbfd0bb0ffffffec00280a98710818083ff03fdbffbb307faffe1dc03fffffb03ffffffa00580a7a503faffd8db0580a7a503faffd99b0882c08c9f7fffe503febff3fb0380a6da0bfcffd9a603ff809ee8048080808004808080800880ffe1b403ff809ecc7fe1b40fff809eec01bfef984099ee01ffff8803fbfff7f201bfef9802c098f603fcffff88038081b81bfafffdbd03c0808401c081ff17fbfff8b20480888e⟩)))
private def s6_22 : Table :=
  (.node 0x18ec0500806 (.page ⟨0x15a80100055,3,40,0x148080808303f8bfdef02889c0afc21ffaffd9c71481ffffdc0be6fffff403f980808008a0c08caf048080808028818096f70193f7bffbc34088bc0886bfd8e7188080809f3880c08e84048080808030818094f70881c083c36ffaffd9c70481ffffdc5c8380a79903f5bfdeff3483c0a1820485bfe4ee179203febffbf1028080c0018087920bfcffd9a303f08080a80fffffd804808080830380a6da07faffd8f7028080cb048080808023feffe7c4108180bebe038081b8⟩)
    (.node 0x40801c060040b (.page ⟨0x40400c0100046,2,37,0xfffff54708523140ffcfff7bd8e10a4227ff7ffe43628427f93ff7ff7ffe4e238e850842f84121084217a0ffdfff7ef8e5114210b4430712108421688608309ffdffbffd7d30e0bac060820c2484a109fe2ffeffe84210d8610a421fffa72706108ee4e⟩)
    (.page ⟨0x40900c0100041,2,36,0x11094210de1fefff3fff25e1c74fff39614212fcc70843f079ffaffff4c07ffffea38421ff8fffffffca1ffefffd3ebfdffebffefe2ffffd00ffffff47084ff570ffbfff9280a10842038e8508429814030418488421084e0e1ffbffefd11ca2484a1086207820c2⟩)))
private def s6_23 : Table :=
  (.node 0x40d0180100091 (.page ⟨0x40b01c050000a,3,40,0x3febfe8eb0480c090800180879204808080ff0e1fe3fcfffdfe038081b807fcfffec87fe1b740988001c0888103fdffffc87ff8e6069a018080f80807febfe8a717927f40808803ffffeca70bc006a13ffdb104808081874083b8081fe3fbfff7e77fe0b826a0013ff9b7018086820bffc080c701bf220e0f01⟩)
    (.node 0x40f0140400016 (.page ⟨0x40d0180300403,3,40,0x4080887ffff903ffffff8104808080ff1fd7febfe7ef03fdfff7d4409fc901bfe8a7179240818720808080831fdffffff8a3069a018080f803fbffd8e701c080904087e8209803fdffddf801c09a8f02c087fe03fcbff7924020100804047fff804080e001808080069a018080f80e03fdbff8f001c0808c018087f207febfe692409280⟩)
    (.page ⟨0x40f0200600413,2,40,0x2c213c48d00c18211ffcfff91d8e10a46281fffffff7c3ffffffffd7f6ffa7fd09e910bc21ff60308e43fffe301ff1fffff12421ff421e0f2d82407060c238683ff621e0dffe7ff9bd0a109cfc3842108220480fe11ff1ffeff12c21084071d0a1085f0e1ff5fff2f0⟩)))
private def s6_24 : Table :=
  (.node 0x4140180500413 (.page ⟨0x4100300100051,3,40,0x3ff78140818707f807fffff7ed088004818088911fc7faffd88d0482c09fb70bfcffc6c019e00e903ff1ef0380a89d03febff7c40480bfe0a70180a7d210808080cb1fe7fcffd7f301809f971080c080c01feffebfe09901c0a0a31083c086c603febff8fb1fe3faffa88e02c0d8950480888e03fabfdfa504808098bf01c0808e01c0809002c087fe03fbfff7b4018080b806a03ff9b83fe7e140988001c0889f⟩)
    (.node 0x4160200600413 (.page ⟨0x4140200600413,2,39,0x7fe7fe921184227fefffe424284210c0a109df43ff3ffa5b638439188ffdfff7ef8a109e6448421085fefdefffffff8a3ffefff9480610a4203fffffff2019ff3ffff187ff9bc8a109c2038421ffaffdffff4c0a1085f0844210842781ffdfff7912423084a7f7f37fa7ffc940708421e1c2108c0b084ffe5ff5ff7f13262e1ffffeaaffe8431198fffffff98061085a028421080a109e64e1ff5fff2f0⟩)
    (.page ⟨0x4160240100091,3,39,0x2bff9b840888004808080bc1480808080088080808003fcfffe8c038081b803fcfffec808838081c607fdbffeba02c081f40803ffffffbc07ffbffcbd4083c01fe3fbbfc6ac048280b1d70481fffff00c808080901fcffbbfe0b703fffffff003ffc09ff90881ffe89b028087f007ffc0988d01ffff8803fbffd8e7018080804080904087e8209803fdfff7f701c0809003fefffff07fe0981f884080e002808792⟩)))
private def s6_25 : Table :=
  (.node 0x4270340b01432 (.page ⟨0x4190400100054,3,37,0x2c08eaf0fff8091c00c82c080807feffcffffe101c080901fe88080808113ffbfe0a70180a7d20881ffff9707fe8081b45ff3ffbff7ca02c087fe1fb7faffd8a524808080901882c08e8d0fff8091c00c82c080803fcffbffe0bb0881809fa71480ffe0b70180a7d20881ffff9707fe8081b41fe7ffbfe68a0fff8091c00c82c080801fd7fcffffe201c0809013ffbfe0a70180a7d20881ffff9707fe8081b41fdbfcbfc5e501c0b7e0018080bc038081b8⟩)
    (.node 0x4340580900483 (.page ⟨0x42902c0500832,3,40,0x38080fc2bfdffdfdd07ffc09fe70883c087be1feffcffd8db200180a7b203fdfff7f6069a018080bc038081b803ffffff9307fe8081b41fdffdbfb7e3488e0fffffc7f20481c0b89d01bfffb95fd7fdbff7d11bfeffe0e90480a09307fefff7ed0881c087971fcbfcbfc8f801c0a88020abfdffde81088480b1c71ff7fdbfe0990180a7d203fefffecc3ff9ba02c087fe0bfe8080c71febfeffd7e40c8380a6e807fe8081b43fc3fcffd7db02c08eaf2c80c089d1⟩)
    (.page ⟨0x43500c0100045,3,39,0x108380a7a503fefff8c21ff3fdc0808003c0878218808080fc1fcffbbfb6a3488e0fffffc7f20481c0b89d1ffbffffd9db0260a48380a6e71fe4808080801fe3fbfff8e01480ffe0b7108180a89d0480fff7ca1fbffcffffa101c0809002c087fe20affbfff8b2069a018080bc3ff9ba02c087fe03ffffff930bfefff8fe0c818087fe1fb3faffd89b02c09fa702c087fe408bfdbfed851fffbfebd60180a7d20881ffff9707fe8081b401ffff8810808080c0⟩)))
private def s6_26 : Table :=
  (.node 0x4540280900462 (.page ⟨0x44302c0701422,3,40,0x18086d63ff9ba02c087fe3febfbffbeca38e80480888e0ffcffd8ea1ff3ffc08894028087f00bffbff7f40480c09e9e07ffbfe1fe0c80c087f00480c090803ef3fbfff8a41fffffffe8807081ffffd82083ff80a08701c08090018085ff01c081ff7ffbfcffd7eb1fe7fe8080a80fffffffd002c08eaf07ffbff1d9108380a7a503fefff8c23feffebffff102c087fe1ffffcfffecb038081b81ff3faffd89f02c08eaf07ffbff1d9108380a7a51fd7faffd9831881ffffd808⟩)
    (.node 0x48002c070142a (.page ⟨0x45402c0700188,3,40,0x1e0848080a69e7ffffefff9aa01c080903ffbffbfe0a8019ed880c09ee901a7ffbfe19701dfd3ff80a08701c0809002c087fe7fbbfaffd8937081ffffd81feffeffe6a02090818099e01feffeffe6a038e80480888e018080808080800ffcffd8ea1fd48380a7991ffffaffd8f701809f972c80ffe0d940808180989a1fd3fcffe7f63481c09fd71f87f2fff8bf0b8080833fffff6c81ffe7d91fd7fdfffff101809f9701bfef9810f81fcfffffeec94bfebfd8be38e80480888e0ffcffd8ea25a2⟩)
    (.page ⟨0x4870280600452,3,40,0x33fde080808080802e84e0a482808fbf01ffdfe3ffbff89f1c80c0888e04809fe7ffbff8910480c08c808087f90a80e087fffff7c81088f1dfdffebff8c020808080808014a080808080802080808080805ffffeffe7d80fc087ffc09fe711bff880bfe09920888380a6e9029f87faffd9bf01e0f081ffffd8069ff08380a7960ac08ffcffd8ea01c08080808080108180a89d04808081ffff88049ff3fbfff8a37ffc80ffe0b801a080818098a85ff7ffbff5ff1c81c091c0069ffc818087be0bbecffbbfc8db37d21bffffc8ae37d2018881bffecf01e102ffffd75fcffbfff7ce3480c080c0029fe7ffbfc6b9409481c0b9b8⟩)))
private def layer6 : Table := (.node 0x10b829024a3 (.node 0x51102db2 (.node 0x44507e2b (.node 0x41703239 s6_0 (.node 0x42e05c3d s6_1 s6_2)) (.node 0x48210153 s6_3 (.node 0x4b7050a7 s6_4 s6_5))) (.node 0x10300400ea2 (.node 0x56d0214b s6_6 (.node 0x61001c2f s6_7 s6_8)) (.node 0x10640900462 (.node 0x10541000a19 s6_9 s6_10) (.node 0x108c100021c s6_11 s6_12)))) (.node 0x130c15004d1 (.node 0x11301902562 (.node 0x10d82001459 s6_13 (.node 0x10f82900095 s6_14 s6_15)) (.node 0x11f00600e0b (.node 0x118c0600e0b s6_16 s6_17) (.node 0x127009004a3 s6_18 s6_19))) (.node 0x40b01c0300109 (.node 0x1400070010d s6_20 (.node 0x158409004a3 s6_21 s6_22)) (.node 0x4180540700109 (.node 0x4100240600443 s6_23 s6_24) (.node 0x44202c070142a s6_25 s6_26)))))
private def s7_0 : Table :=
  (.node 0x10c87f (.page ⟨0x1001dd,2,40,0x5a91a01f085a907841ff85f403a83a028320396a421129a1c030640369c5103fc23ffc908082f5c0dc907842f782b6208f407b8071bc0e3a⟩)
    (.node 0x1302bb (.page ⟨0x10ca3f,3,40,0x1080108010fc28800f8829890eff018138ff05f130b307d013fc0c9017f1108f19f802811bf822ff1e910ef1108e37f210fe08890f17884ba815b81f905ff210fe7781088743f8080c8850f0⟩)
    (.page ⟨0x132e2e,2,37,0x2f181eb72272e7a5c9080bd982ed014eb00eb9025e048417982221a460f4f62f167f024205c409080bd23cf3e0f3d01eb54472a2bef8f3fb81bea03f507feb6bf3ce23bfd11⟩)))
private def s7_1 : Table :=
  (.node 0x193a2e (.page ⟨0x15f2be,2,39,0x634a9f1a242048409081210242048409081210242019de710d39f0c28bb6553a07b0f921024204840b3812104420b9e3048411080b990d75f16a45af873a163c1f286ff0308c0fb8177bc9e78⟩)
    (.node 0x40400395 (.page ⟨0x40100295,1,34,0x5a53a1c49d0e24dc49a497fff2df5472ccf1f33c8df93c9e3ffffcfb290e872⟩)
    (.page ⟨0x40400e26,2,39,0x6102b21e78140382107bd0f8213fdff4cff24307fe071d220480a01f09ff97ec488e0f08e083845f0a0e1⟩)))
private def s7_2 : Table :=
  (.node 0x40701acb (.page ⟨0x40600e2f,2,40,0x1403061095e0ef9412ff5da4280a0ff6ff2240500f0839643814083086e120c301d7018308480a01e10706103c⟩)
    (.node 0x4090224f (.page ⟨0x4080021d,2,39,0x140f6a0a0183084ac1843ff87a7078211fec56828060180f741f087a545024038384383847eba2381c05ed220480fc2⟩)
    (.page ⟨0x40a0015d,2,36,0x141fdbd7e4c711081230192bd1e303c6cfd3fcf7e12367f77793f8ca2ab064050087640c17034aafc21905cfe1e4035d3a01f0990⟩)))
private def s7_3 : Table :=
  (.node 0x40f0293e (.page ⟨0x40c006b3,2,39,0xb3025602807e11de048c067f5498baeb31403f0bfd88451179eb5262ebcc9fe85fc7c50fea93175e64fee2d24420c84078890611e2e881e0c21ef8⟩)
    (.node 0x41102eae (.page ⟨0x4100021d,3,40,0x8ff0fe0200ee420100c044120100c0407db108017a0633f9ef37c0420ac0ef202102e2020100ed540380701088716920180402020⟩)
    (.page ⟨0x4110322a,2,40,0x7838458ba1f87c0303df028e83c80a01f09fbd5e261fe4f7db81c47c1918fce93175e64fdf31f7e366ebc33f6110a9ed466be3b69fc9fbe8c6077d9fe2⟩)))
private def s7_4 : Table :=
  (.node 0x4160143f (.page ⟨0x414012b6,2,37,0x1fe8ea89a417cf0bf210606968dfa060c222b80e101fe8500f0427eebe91b310ff03f7c788b21345f87f40501e6028d1018075824095e0719⟩)
    (.node 0x41803179 (.page ⟨0x4170015d,2,40,0x7841ffc88711080ff427f878c11dc0701a49fe1320fd62507fa03fc19f80e901f2879f09ca38448707b8120383843dd0500c09ce1e3047e0610e38⟩)
    (.page ⟨0x4180351f,2,40,0x563a41cef0262ebcc9fa8d201fca02bea4fdf63f24fcff40f28161027207850908221078512e3c23ad0d0140fea12181ce04e61103fc22fe83f0bf589f47c922100e27e⟩)))
private def s7_5 : Table :=
  (.node 0x41f0146f (.page ⟨0x41c012b6,2,38,0x2a902d30782102ce8d00f84fc7e3978a36f2222849e3a436f3d6a18472fdcad717a370d0f78222f3d6a4c5d7993f51a40339e090cbcfd80702be34981eb5⟩)
    (.node 0x4230029d (.page ⟨0x41f0194b,2,40,0x1f8e5e21a73e1bc62887c3144201fe627f5498baf327fa17f1f143faa4c5d7993f99d51f8826105e207e1058c061134ee5e408213f57c5093f0a1c80e901f2879f11e81fd40c184⟩)
    (.page ⟨0x42300e2f,3,40,0xf17f10f4f8a18780ed520993ee3e65d981ee920993fd0820fe5098717923ea0f40196fe189018690ee4098717923de8f70197fd4f8e0fe5098717923e90f760980fe81f82308603150fd00987⟩)))
private def s7_6 : Table :=
  (.node 0x42c02a3e (.page ⟨0x42805036,2,40,0x3f533faa4c5d7993f9ff505084c98baf327ee56b9a5b17ef0444f6a13175e64fde6161fe04bc03884079812b01e10184057812302da0180606dc0704203081ef017a4483f70ef911⟩)
    (.node 0x42e024bb (.page ⟨0x42d0015d,2,39,0x3025383dc07da0f843fa84860f00c0f7c0fba1f84fc4e9e0fff224fc19f60cfc07480f943cf84dd030610fbe1e0180f7427f878c073816983403840bfa⟩)
    (.page ⟨0x42e0283f,3,40,0x7b0404006d47c0417ec0ff8079a7e023fae8040803db182028f8029fc058c0eb80ba81804043dbebc10800199f85f80079012b020200dd0202010b820203effe808f03080⟩)))
private def s7_7 : Table :=
  (.node 0x439004b7 (.page ⟨0x4320246b,3,40,0x106993fdde7098717923f82ee11801f802980701005881a8005da407fcdf218ec3dab90268801bf8947ef1ee909a83e9a9501adbb1fa30fe5098717923d9cbe6ff03ff2289e07f010b0108007c4188c04⟩)
    (.node 0x44002157 (.page ⟨0x439004be,2,40,0x7b80fb42d7878c17993f7bd6473bd8308e5f5efac9e420ff5b383e287f5498baf327fa34f33d07e28423e9486156a4196e2f327ea34807f280afa91fd5262ebcc9fdcd7e3ccc98e06115f7e1446079e078⟩)
    (.page ⟨0x44002a37,3,40,0x18900fe5098717927ee3e66c9c18ec3cc2b5038780109f07b011b17c03010e8f10f5069d3ee2a24ec12dc021e13c80e271f826a06ff03ff266be11e019e00e9010f87efdcd01bea1cf6ff03ff23fbf1fc407bb⟩)))
private def s7_8 : Table :=
  (.node 0x451004b7 (.page ⟨0x44b00e2f,3,40,0x69a3fb0df1da3049008cc0389049004f7028010f8049a02803dc2f607a048f007f01057d00880380ed11838c718381e9909873fe4e43c89d001c09c6ff03ff2789e19e00e9010f8069a7fce8218ec⟩)
    (.node 0x458004f5 (.page ⟨0x45100c66,2,40,0x1f5fd7c89df0fb64308e5f6d4e8fff47fd4c37ac03180fff7cf61c6f038e9fe84203dc1ff9dbefec63f0c3b42420897436dcc3282bf00c607f54305f7eff67bc445e1bdbcee47f70c6f6c223f664786db05c5d99⟩)
    (.page ⟨0x45800d6d,2,40,0x304eff01721014ff178676ca3373efac86cbca222f0e205ed43c80b970f209ec85ff62123faa4c5d7993fd1a483cb61fed5707f5498bbf1d9d8d6af8fea93175e64eff378676b017a01a5703dc13381e30⟩)))
private def s7_9 : Table :=
  (.node 0x46817c0f (.page ⟨0x4600029d,3,40,0x7fc83803f0802fb51eab02a005b416ac13b8069a3d929e02b69037d27a8aaf04f08053930cdc0c9004810ef73af0ec3c02efe4408057e03c4dc0028417dc600be001bfe7940fe5098717923fd0820fe509871792⟩)
    (.node 0x46f074a9 (.page ⟨0x4690029d,3,40,0x57e0099b22f54083098717923fdfe7098717923df4b17887089a6fe504b73fe7940fe5098717923fb4a64080b83aa89101a88002e88027f80f4ff10f17f90ef038df07b0049401810f0ed503c005c703c013d2⟩)
    (.page ⟨0x470010f6,2,40,0x111786f6f3a91cfd1487d53fc45484053bfd110eeff0e2185ef24c5dff8f687f5498baf3277f9db361380710c26703c608be05ede31c4ff121f2f00c2100f21e642029fb81a1bfc76632c06048420edda0888e78baf79⟩)))
private def s7_10 : Table :=
  (.node 0x4810842b (.page ⟨0x47701da7,3,40,0x208001a5dc19e0088904b73fe7942ffe3cdbb90299880fe8409e1ba00cd03f9dac38df07b017b9098710f8069a3fcebe18ec17927fc2c63fefdb109f07b020c010f83fc9d717df25a23fc8ee31b8069a3deff901c882088b07b0⟩)
    (.node 0x48f0215d (.page ⟨0x4811902b,3,40,0x7b0139006e909870eb83fa0be1fcc098c0f843fc0c567a001bbc6cf049ae801bff3a42bc83ea78a388048802dae01810f0bac14d43fd1ad07b007d4019028d4069a3fc18507b007d40adc25a23fc0f807b020c010f879e9ca⟩)
    (.page ⟨0x490001cd,3,39,0x10f83fc7d419e01f883d909841c68870c007b012b025a237fbaa01e8800187e004d5fc19e00cc03fe79418ec3fd9d107b007d429e4069a3fc0fe0f8429e47dceaf01f8f819e01f88069a3ee296198962f809874092bc7fc7a43f82⟩)))
private def s7_11 : Table :=
  (.node 0x4ad01c2e (.page ⟨0x49e0145f,2,39,0x1ffd77e18517de3fd6bf599d9f142d78dfee5e7c03bb7f8284202e7fc78c1ff84a0cfe57bf8e3a7f392b0a119fb0cf403ffdb911f68cb7179907fdc5e22fce9de9710ba37e88604c5ddbff28edfe4b8c05484036d79117975c⟩)
    (.node 0x4b80215b (.page ⟨0x4ad03078,3,40,0x1ac006e909870eb84086a63fc0f207b020c010f8069a3ed1ba77f031b8069a3dc7c601f8f819e00e9010f8069a3fc7f620c017927cc9a601bb89e4029080048fef0184ce43c308803e87c4089e3f8808b857e018a317c53831⟩)
    (.page ⟨0x4b9004f6,3,40,0x19f909870eb83db0ee029eba19bd17fb069a3fc1fe07b007d401900ed520997fd99e3fe5e419e00e9010f83fb6f9109f38e83fc7d43fffc427f010f8069a3ee2a240dedc27f010f87981a802908404be9807d429e4069a3da8e102d086⟩)))
private def s7_12 : Table :=
  (.node 0x4d6024eb (.page ⟨0x4c70015d,3,40,0x10bc20c017923da8b402978a02841ee909870ef43fc6dc38e8069a3fdafa0e9010f83fceac20c017923ff9e301bd8fd70290807689f104c09f05f8803fe5c019e0603fe7b007b017b920997fc7ae07d429e4069a3fc8ae07d429e4069a⟩)
    (.node 0x4e700d6b (.page ⟨0x4d7000dd,3,40,0x10f8069a3fc9aa31b8069a7fd9e2409fc47690911009d3e04080803dcbed01efc23feed138df07b037d23f8a9738df07b017b920993f90d640aeac38e83daffa02d0863fcfc431b8069a3fc08e19e01f88069a3fc2ee07b007d40fe52099⟩)
    (.page ⟨0x4e90205f,3,40,0x27f010f8069a7ffe807ec2c03a920180e395399ceb0290843844c2f418ec3faba840b0a81ee909873fdec031b8069a3fc8ae31b8069a3fc8ae31b8069a3da8f002d0863fc79838e8069a3fc0f007b012b01f883fc7d6109428d4069a3fc2be⟩)))
private def s7_13 : Table :=
  (.node 0x50d0215b (.page ⟨0x4fc004f6,3,40,0x19e01f883fc7a419e06006e917bf3fc98807b017b920993ebf8040d2af40b59f31b83fcec831b83fcec831b83fc8f807b007d418ec17923fbfbe38e8069a4080803fc0fe19e01f883fc79819e01f880180849a3ec2c001bdc03ffca63fff81⟩)
    (.node 0x52c0215b (.page ⟨0x50e00e2f,3,39,0x38e840809c3fcfa831b8069a7fc08e02841ee93fdf9338e84080f04080803fc89807b007d42ffe3fbfbe19e01f883fc79819e01f8840869a7fce820fe5098717923ffca640808004bef89b1fb63ebf9f01c18040b0bc18bc01bfa08040988053e0⟩)
    (.page ⟨0x52d004f3,3,40,0x4099fc1f883fe0f81f883fe0f81f887db08e02b7f707830284408ef4028080a03fc79838e804ffb8bc409be01ab03fd89c19e03fde8410bc07d429e4069a3fc8ae31b8069a3fc0be27f017923fc0fe27f017923ff9b6069a3ff9d74080833fc79838e8⟩)))
private def s7_14 : Table :=
  (.node 0x583050b7 (.page ⟨0x54d004e7,3,40,0x40ec9c0fe5098717923fd3ca408c9d02bffd983fe5c327f0408ac4104086c040808002bfc78840808001c081f01ee9098709bfa7e84bd101bfeaa935f03fc2c038e801c0808e069a3ff9e6069a4080c03fc2b327f03fa8db40d5a43fd89c19e01f883fc79819e01f88⟩)
    (.node 0x101001000dc (.page ⟨0x5a70204b,3,40,0x6010103ffffffff10501e02062085d3fde7a941f3f07fb4af40e08001bfff804080807f81ab01c0d0913faf8206c0d99b26809087103f9fe93fffe348803fb8bc6080408be03fe7947fc4944080800580d6b80780919840808011f690a901c8b44888cb06f9098702bfd7c4⟩)
    (.page ⟨0x10100200294,2,39,0x210842424ffe7764c076d22218423498843ff3ff9fb6783c2b8c5fe0c2108603fffefa340383087fefff5d7c901fc25dfc238c5f17ffb980a01c1821⟩)))
private def s7_15 : Table :=
  (.node 0x101c04004e6 (.page ⟨0x1018030046b,2,40,0x78384718a1ffe7ac481202ee890142109e102806083087fdfff49f853a17580e0847fedf80a0e887702f7e3848308bff5e551024070610b481708⟩)
    (.node 0x10200500c4f (.page ⟨0x101c050000f,2,39,0x3fff8605f88a05e403838470887fffcf0184234c1fc21ff5ff7216140dea0b90444b3ba03843ff3fd507ba09081ff840bd214030708fe240500c030⟩)
    (.page ⟨0x10200501056,2,40,0x82fe83c23ffad58308577270982118c21ff3ff5ef8140300c09be0a03f6470342e5e403840bd2140507fbfbd061134ee5a611017f4ffc3133e0e1⟩)))
private def s7_16 : Table :=
  (.node 0x10280100155 (.page ⟨0x102404001d1,2,40,0x3a01c1843fe3fea5342e409fe0bfc43f2bb7c502c1080e1ff84782a0ad80c22bfec838d9feecfc43c202e41112ceec23ffff40f821091a3ff3f74f7f8e32⟩)
    (.node 0x102c0300159 (.page ⟨0x10280400154,2,38,0x70a1085ec3fdffe9eb43f40fdca190bbf081c70ff7ff57ff10da235433f740b522407e13fdfcec383cfe4e611034021b9082fe9ff87a618439080e120e0c2⟩)
    (.page ⟨0x102c04001d1,2,40,0x19d8b0617e2eff5f381411ce8c70c12185fe4ff735b18fa308b830b0610c1fffea01e10f0fbffcae4f838490a0d7f887837fe5fc2f32⟩)))
private def s7_17 : Table :=
  (.node 0x103007014ab (.page ⟨0x102c0a00572,2,40,0x480e0c108f0822f840e3e7fef0e1b2ffe75564203fe83c109ff9fea20ee08f45ffed7c81c2418060fffb700c211d60382107fb7fbbb5c9180ff01f083ec17f81ff8⟩)
    (.node 0x10340600d4b (.page ⟨0x1030080045b,2,40,0x140306105fcbcb380a01c108ffcfbd65fe38e9fe7ff76c8e517ff9ef1203821038e0508427a1e0c21febff723b7fef4faf7967fe38e9fe843ccf41ffbca0cfdc4befc38⟩)
    (.page ⟨0x10340601193,3,36,0x19e00e9010f83fc79819a11810140410100def3fd08018900fe519ff069a3fc08e19e0058c19c0403fcf9411f006880888068c0bac2018083fdfe825a23fdaee058c⟩)))
private def s7_18 : Table :=
  (.node 0x10380c018c1 (.page ⟨0x103801000d5,2,40,0x1e071653627ff76c8604c506ff7fbc5ef2ffc2570eedc341fec4e8bbe4f838490bbff49543c1f7e3be504bfd7a81a6ffcbd14c303f6dfffff6ffcef73c107097eb9c47084211⟩)
    (.node 0x103c0801d0f (.page ⟨0x10380c01c2a,2,40,0x3fd09be8fe11c2e48605f897d70e07093fdcf7832d49ffa5242822f87fe7fe9fe1242e13fee38e9fe7fe5fc22f11ca2fff6be40e3214210b60383087f9ffd0bd9f6c93177fbf8a1fe2⟩)
    (.page ⟨0x103c09004a3,2,40,0xfe11de04960fd812183fd798bfdcbe1fed7b898f84befdf8c3fd3ce19a88f8309e1f7fb108057f813fc3c607fe1f840bfa0f84ff421d67a078503089e971e084⟩)))
private def s7_19 : Table :=
  (.node 0x10400c01d39 (.page ⟨0x103c0e024ae,3,40,0xc0411b006880eb8180ab078083fcec637d27ff9e608083ff4de3febd61ff80805e220100e023fedf20ac8025e207ff49d0bc006a17ffeb84082c860180803f9bf9fb110e60790⟩)
    (.node 0x10440801c0b (.page ⟨0x10400d0011d,2,40,0x17204ff07fea0effe9fee4743c757fd8e3a7fbb3f1e14172088967743ff4e519080f787fe7ee8610bff638e850842f81fe3fe63370e0dee8bb090e3a7f61aa0703c3fd41e07df2f790c2397f3f2a0bb090e3a⟩)
    (.page ⟨0x1044090140b,2,40,0x7fffee87073dba4859ffe62248583fffef41fe1ff431c0fbfc7f319fbf10447e18517de0f1d25f0ff6fbb442affde7b670787db2bfedff84f85f09fed6a288fd9d8b0612c1830bffadfc3085690⟩)))
private def s7_20 : Table :=
  (.node 0x104c09004e3 (.page ⟨0x104806004d3,3,40,0x40818c3fe0a81f88069a3fe8c206b30f060ab001c080ec069a018080f803f7ffd986078d3c7fb8f0478408c83f7ff6f97c068701cc380ef43fe0bc0e903fc7f129e01c043fde8f4092c00fbc1f843fe8f93ff88320409edc⟩)
    (.node 0x104c1204051 (.page ⟨0x104c0b01452,2,38,0x5f207e0afce19fcdcfcaa2f900d2b83327633fbeec83886038de1fea57267fbf8a8a21a52860c23933fdafc19f90606f797993fd0ad1f05f7078c073c967f7fe18c9946⟩)
    (.page ⟨0x10500100095,3,38,0xe3ff8f804ba4083a818060203f9ffc1b20f840fe5098717923ff7ea018080fc3ffed43c044080ec7ff4a50f03b13806c7201804044080dc3ff7814088ff084087923fffc820180602⟩)))
private def s7_21 : Table :=
  (.node 0x10580a00437 (.page ⟨0x105406004d3,2,40,0x1c74ff421e67a0785117c20847faf9a33f95fee18425993ff4bc98444f03c21ff9f7a7f8610a4627bc0728bffdaf9038c9c284217c087f87f9f9f0909521e45f0284277d0bffff38ffd29210e7179676⟩)
    (.node 0x10600d0011d (.page ⟨0x10580a01136,3,40,0x3fbfc4408040808001bfe285409e8720100e023fffb4018080847ffeb84083a818060203f8ffae9902c087d327f519ff3ff68c018080bc03fabff89e3fd88019e03fc5f65a82069a7fe0e77fdf9b27f010f83fe0f50410103fddef18900fe5⟩)
    (.page ⟨0x10600f0011d,3,38,0x178828d83e3fcfe635f801c09288103fe5bc02c017a007c909873fefc1102e1001bfee8b19bb3e3ff7e725a201bfeaa93e03f9ffb5ae188e189029e4069a03bfeff2018080bc3fffd4028089e4069a03f68080bf02bfc1d4018080ad3dff⟩)))
private def s7_22 : Table :=
  (.node 0x106c1203141 (.page ⟨0x10681200c0b,3,39,0x41ef3ff8c7047fe7ed043fdef5102128c604209b043fd5f0028417dc25a23fc0d401f02ca13febb67fe6af19e04088993ff8a31f88069a3fdab202c0a78603f6fef0c407f018ed488f103fbe90747c4fcc3e⟩)
    (.node 0x10701a00c29 (.page ⟨0x106c1203413,3,40,0x3bfe5e80a9c103fffd006f53c08cb3c7fdde002842fb401ffc69c19e05006f906c702c00eb83fe0f71810281001c087c83ff8a34094970f0ab67ff0f13c01c096d103f6fef1841fc0212eaf01f02ca13faaad01f0⟩)
    (.page ⟨0x10701a010b0,3,40,0xe9009e41006e509877fd8900e9009e41006e5098704bfd89e188406e57ff8fc0ffc3fd89f0ff10f3feff80e9019e07fefa9181001809eef3fcfd4028417b93ff8a3078d4086d710f87ff0f101c0978d03f3bfc1bc17f41006e5⟩)))
private def s7_23 : Table :=
  (.node 0x108401000d5 (.page ⟨0x107801000d5,2,38,0x3fefffc578384278c0ff2ff77c98fffff28184710a33ff1c743fff1091210a7a838e87ea7fd19e8f1833d07fb7d91e302cb88ffe7ca1e302c784ffe7e91ff17bff89c0f18139c3c60bcc83ff763b2c05087e977fe998bffc94df8c0e3a7fef7dbcb08665e⟩)
    (.node 0x108809004e3 (.page ⟨0x10840400c26,3,40,0x7fe1b4408de406833ff3d220997ffe9003f2ffdaaa7f96a001f04e903faffa01f050801ee9098703ffa08f0e9701f0068a29fe01c09fe17fd89717f010803fd88a1ee909873fefaf01809f973fd1d817b93c3ff7e7078d3ff8c70e9010f87ff0f13c⟩)
    (.page ⟨0x10880d00a24,3,40,0x4080803801bff7c401c087d050103fedec40b0cb3fe1d53fffdf25a23fe8c206c13ff3e402809ed103effef0fd3c01c09fb84080b87fdfd40404c08ffc1884381fc4108c301fd23f97e23880089e3fcfe63825c310bc26890baf3fe0b70180949a⟩)))
private def s7_24 : Table :=
  (.node 0x109411010a2 (.page ⟨0x108c1d00c2a,3,40,0x2bff8f906f909873fefaf50107fffaf1f887fe1b43fffd4500dc010f87ff1ad01c096d103f2ff91b205bfffc2385c883fa3fb47e83fc7dd381fe6380fc83801809bea3feba701809f973ff5e03febd4408de406c802c092ae03f1bfd9bf3ffff0100fec⟩)
    (.node 0x109c0d01407 (.page ⟨0x1094110140b,3,40,0x24f27fda9b3001bfeebb31b83fe0a81f88069a3ff9ba02c087fe03edffe1a3048080803fa7fa57c80580809e3c3fa7ec57c87fb0b847ec3fd09402c0cec77fe1b4408de402c098f603eeffe9ab02bff0970ff03ff080103fffea06f909873ff08604bfffe007b109873fefc838⟩)
    (.page ⟨0x109c0d01437,3,40,0x40c7fd1007ff9e9101a418cc40c7d23fa6be01a458da3fb7e201c0ae8e19e00e90028090c47fe1b41f883fe0e41ef002c087fe03edbe9fd0608011fe48804080803fb7847c40c8803fb78102ffef8159fe05ffb7827e01808f820207fd0330fc3fe5f019e0⟩)))
private def s7_25 : Table :=
  (.node 0x10b009004e3 (.page ⟨0x10a40200195,3,40,0x1bfe188079906f710f802c087fe03ebbef0cc407fff887802c0d0801ee902beb8bf01808028d83fd7a828d805bfc7c00fc83847c801bfe1b301bfffc517d01f8801bfe18601c0809040a7fe01ffff8803efffe1a30280808005bff8a704c09ea87fe1b4408de410f802c087fe03fcbfefbe02bffff0408f92⟩)
    (.node 0x10d00b0147a (.page ⟨0x10b0090146b,2,40,0x5084f785f7e284275b3ff0e6c77b8e912cee384216e0ff8ff7dfeb2300d3d47fff998bff8630fc607084f1614210be07f8ffb8cdcb084fb30cff50c21886c508427c7fffda1210bffc7fffffde343fd3ff86e878c117c1216fff7fe0e1085b81842f990ff2ff6f7f96109f6619feacffc5ffee981ff9ff4f55143f41c74ff73f1⟩)
    (.page ⟨0x10d011010c2,2,40,0x880bffffb838e850842f81fb5ff73370c610e420384278c0ff0ffe1ac17fffe68ffde9c1f681a7a8ffff330fff0dd0517dae38e83ffc6371421f96450842f81ff7ffe3561c213c6071d1fb6fef348a612c420eff6f8db23d25201c47e484213b9e10ff3028425fda2f81c210b707ee7ff0a60f1822f81fff3ed43084210⟩)))
private def s7_26 : Table :=
  (.node 0x110401000d5 (.page ⟨0x10e8060145b,3,40,0x3f8ffaf9f02c087d3488e03fcbfc28c18bc05c093f50ac50202c087fc07eeffd9c709ffffd001ffffc47fe6af38e83fcfd431b83fe0a825a23fe8c202c098f603ffbff7f203f8bfd9990480a6e77fe1b4408de4028104c00ab74088f601ffff8803f8bfc7a831b803bfe08a1f883fcfd431b84085ca01803fd9b2⟩)
    (.node 0x11200600d4b (.page ⟨0x11040300467,2,40,0x22f81c210b707fefffbf747fdc214851fffe66384211816109ffc3fc7fdbe765846fcc33ff1c743febfeec769843f6d9203fd3fea560384693e1e10d5f487fef79967f7fe95e8ff5fff93c1a10fd76ffd31d5ffe18425cd06107ff7bd3ff4af47f8ffb7fc454a40fffff9b1c0908423b7e3038e9ffa5248be070842dc⟩)
    (.page ⟨0x1120070142f,3,40,0x3efbfa4830bffffe10280dfc4103801ffe7eb03edffe7e61280bdbc3ff9ba7ff1ad03fcbfc5ec40888f27f519ff069a07feffbfc419e001c09f967fe1b4408de410f802c087fe03eeffd9c70d809eab7fe1b4409edc02c087fe03fbffd8ea3feedc40b7823ff9ba1003e2bfe0dc19c090e03fd5f019e00e907ff1ad028080cb⟩)))
private def s7_27 : Table :=
  (.node 0x11600500825 (.page ⟨0x11400f0200e,3,40,0x7ffea003f6bff7f605bff195028080cb409edc02c087fe03ebbff1ac7fffc802fffffd0b8080833fffff01c0809907f2ffe7cd0bffeece018097d8409fc93ff9ba03fbbfc9c52ff403bfefd40280888007e41003f0ffde8a0cc0a8e501813fe68c409fc93ff9ba018103fbbfc8bc03c09dff0281028087f00ef006a13ff2b303f7c080bc02bfd098⟩)
    (.node 0x11800801156 (.page ⟨0x116401000d5,3,40,0x3ffaa725a23ff9ba7feeed179203fcbff2f201ffe8b30bfbffdd85098c38e8069a02ffc0d138e83fe78d409fc93fe8c210f87feeed179203f6ffdb9903f7bfedb412b008c080b80e9005bff19501809f9740818c3fe0a825a23fe8c210f803fdbfe0d97fe6af38e87fe1b425a23fe8c24099ee01ffff88⟩)
    (.page ⟨0x11800b0147a,3,40,0xf03d3c0808429ffffed01ffe7eb408de40bffbff29c4094a503f003fabf97f005c0dddf018081e93c07c43c03fcbfe7ac6001809eb7018086d63ff9ba7ff1ad03fabfccfc098c38e8069a01ffc7f212b001809f973fe78d3ffaa725a23ff9ba02c087fe03fbfff7f2018086d63fe8c210f802c087fe03faffc6ab12b0⟩)))
private def s7_28 : Table :=
  (.node 0x11d40a01d2e (.page ⟨0x11b001000d5,3,40,0x40b0cb7fe1b40380a6da03fdfff1ce0becfeffbe508030800e8080af03bfefc80280908003f9bfe8cb01ffffd002809ed47fe1b4409edc02c087fe03ebbff1ac0ebfff884080806901ffffef018080af03fec086b7018086d63ff9ba01c08786018080f803efbff0ed3c07bfffcb3c06bff5da018089e93c03fdc086c301bfef9806c10ab702c087fe⟩)
    (.node 0x1228070142f (.page ⟨0x11d801000d5,3,40,0xbfebff5d50280988f10f803f1fef8fb0e80f68d13ffbff29c408de4018082a507c403fcbfe7e80280a5ed3ff9ba03e8bff8af0d8080b405c080803c01c0808002bfffe202bffff03c07fbffe7ac028080cb25a23fe8c210f803fdbfe0d97fe6af38e87fe1b425a23ff9ba0bfbbfc9c5048097df25a20bfcbfeb8602c08ea401bff99106ff02c087fe⟩)
    (.page ⟨0x12380900883,3,40,0xbc08080048081fc3ff9ffdfbd04808088bf04809ea808808080807fe1b4409edc02c087fe17fcfffec817e8fff2a914c086f301c0808e0480888e0bfcffd9a62ff2bf97e3048d81808303fbbfd0be058097dc088080a5a22beffdea870cc280f80482fff7bc0180868713d9c08ac0258086a801bfef98018081e903fcbfefe8028080cb25a23fe8c210f80bfdffcfa8088280aa9103fffff5cf06c10ab70ffebff8d0⟩)))
private def s7_29 : Table :=
  (.node 0x14502100838 (.page ⟨0x13800400c62,3,40,0xa80808403f0ffffeb0dbffec405c081fe03f9ffe7f90bf58098870dffffdd1001ffe7eb0480c08de40fffc097be03f9fff1ec2889808fcc048080808013fcfffec8038081b807f8fff1bb0bffff9f94048480c8d7409edc03febffff001c080903ff9cc02808eb227faffd8db303fdde040c1870ffeffe0e90c81c088a8028087f03c4087c43c03fbffe7ac181001c08880028087f0⟩)
    (.node 0x19340800849 (.page ⟨0x14d4070142f,3,37,0x1080bfe89a02ec80c08de4048080808017ffc097be038ffefff9aa01c0809002c087fe07fbfff7f201c0809007febffff00c81fff9bd1063fcffe79c0481809f970480888e1beabff0cf13c080ff03fcffe78d501003ffffffa0181038048580a6c517fcffd9a625a207f9fff18804878081e2103bfebfffca27febfe7cf02c08eaf06c103fec08aa77fe1b4⟩)
    (.page ⟨0x19400b0147a,3,40,0x500480bfffe81001808fb81ff7fffffecd03fffff9ba1080c087fe1febffbff7b203febff8d801c0878804808081c007ffffffa0069a0480c080f81febfebff18f300180908903fffff7b603fefff7fd0c81c090811ff3ffbffec801fe03fffff6e904808080ff069a0480c080f8081ffbffbff8ba080480c086fa1ff7fefff0eb208480c0888008860480bfff8c2080808080ff0280adabfdfff0ce0bfe8086a404808080800bfeffe0e9⟩)))
private def s7_30 : Table :=
  (.node 0x4110200400842 (.page ⟨0x40b01c050082a,3,40,0x1feffebffe9902c089b80c8080808e03fdbff8da0482c08dfc03fffff9ba1080c087fe1fcffcbff0b70482bffffc07feffffe80881c0879703febff985183ffff40c80bfffe4048080808c0881808f8d3fdbfdfff0db0c80c080a80880bffe874088f807ffbff8f10480c087fb0480c087921febfdfff0ea04808080a20481c08fb003ffbff0b5020480c08dd90480c080f81fdffcffefa704818081c06007ffffffa0300c0301⟩)
    (.node 0x41b02c0500822 (.page ⟨0x41102c050080a,3,40,0x101fdffec0808102bffff017fdc080907ffe9001c081e007feffffc1102e100c80bfffc23e1080bfffb23e3fefffbfffd20481808ec31480c081b83fdbfdfff09b0881c087970bffbff79810818090f63fe3ffbff7f20c808080901080c087fe1fc7fcfff0f40bffc0809002bffff003ff8080907ffe9003ff8081d906101fffffffffb8181c818080803c1fe3feffff9c2838⟩)
    (.page ⟨0x41b0300300901,3,40,0x381481ffffc85fd3fec080a00c808080801c8180809e1f908080808003fcbffe820483c081fb1c808080812ffcbffe841083c081fc0203fffffffd0301409c80ffffe05f8bf3fffff2078080800380808817fcfffff82c838080880880bfffe013ffc080a07ff8818080961ffffffffff0100c80c080801080bffff01fe3feffffc210380c80bfffc81080bffff03c1fc3ff8080937ffe901bff8081e0107ffe90⟩)))
private def s7_31 : Table :=
  (.page ⟨0x42b03c04008a0,3,39,0x1008ffffffffffd013c080808080803801fffffffffff81c80fffff011e080808080800680808080808007ffe3ff8080801003c08c80bfffd01080c080803c3fefffbffff41080bffff001ffe3ff8080981fffffffffe8029f908080809d6fffffffdd1040808080808e01a080808080805fa3febfffc23c808080872c81ffffff1f97fdbffffa20dc828080be1c8180808401e080808080801ee7edbfffe50dc08080088080808003ffffffa040808024828080c004808080b8388080808001fffee9⟩)
private def layer7 : Table := (.node 0x10240300467 (.node 0x44a026ab (.node 0x414010f6 (.node 0x40600e2b (.node 0x15a4f7 s7_0 s7_1) (.node 0x40c002b9 s7_2 s7_3)) (.node 0x42804e34 (.node 0x41b050b7 s7_4 s7_5) (.node 0x4320205f s7_6 s7_7))) (.node 0x4c601d8f (.node 0x477019d3 (.node 0x45f13c27 s7_8 s7_9) (.node 0x49d00d6b s7_10 s7_11)) (.node 0x54c0215b (.node 0x4fb0211f s7_12 s7_13) (.node 0x1018030045b s7_14 s7_15)))) (.node 0x108c1201446 (.node 0x10480500c4f (.node 0x10340c0211b (.node 0x102c090214b s7_16 s7_17) (.node 0x103c0e0205e s7_18 s7_19)) (.node 0x10681104029 (.node 0x10540300159 s7_20 s7_21) (.node 0x10741c02019 s7_22 s7_23))) (.node 0x11a4060081a (.node 0x10e806004d3 (.node 0x10a02403823 s7_24 s7_25) (.node 0x11400600a0a s7_26 s7_27)) (.node 0x40b018050085a (.node 0x13702400903 s7_28 s7_29) (.node 0x42b0340800841 s7_30 s7_31)))))
private def s8_0 : Table :=
  (.node 0x10173f (.page ⟨0x5ff,1,38,0x5243243242f991cda17793cbee7d1c864521b2191c86472190f9f47a2864323d763f23f2323c9fffcd7e⟩)
    (.node 0x102b3f (.page ⟨0x101a8b,1,40,0x5243243242faf22d643178638ed9148a43239148a43219148643217ddf2191cb22d6290c8e186470b70c⟩)
    (.page ⟨0x102eab,1,39,0x721993874af995f73486c8645242befd499fc6485f77c864921d0c86ea7f77e8f6f1f889793dbd7f9323⟩)))
private def s8_1 : Table :=
  (.node 0x109ebf (.page ⟨0x104ea7,2,39,0x1c07ec1210365e3bc034375e3bc0380cfd8445e3c48441fb01c1b2f1de095907ec2690140da806101fa02277c81e05080646⟩)
    (.node 0x113a3e (.page ⟨0x10a22f,2,40,0x2eff21ffc0c07f823983cf048410180fd8242088404181fff0fcfd80e03ec1100bc9780e10642048409080a01aea0480605fc090813303de01c1b2f⟩)
    (.page ⟨0x113abf,2,40,0x36100c60bdc1110efe18fa421f784ac03f816901720dee0d978bf01c07d833341f03f8121024204840bc82a9044204841108169037205a405c8161047201c0603c07d0⟩)))
private def s8_2 : Table :=
  (.node 0x13307e (.page ⟨0x11f6bf,3,40,0x1f05d04008d004c00ac0088068b001e01cf408fc3994106c1007f007847c15f0501007a04998103805c02990059009c1088041ff1ec01fe01207cf22cf03f011c406bc⟩)
    (.node 0x401000fd (.page ⟨0x13309f,2,40,0xc20e0c21fff89cfbf0c69080f03f4c35fd3848069083e1988edf1f20aa0baf3f283e1201df20fdc093dc1b1787704f20580602dca01a7226fc51cf3f106620785050d7170⟩)
    (.page ⟨0x4020022d,2,40,0x840a0689e083843ac1c28ee4c2745ffaf2ac80e0181678420d84205f9384e139ffd670a80e7a1403e11a2f⟩)))
private def s8_3 : Table :=
  (.node 0x406004fb (.page ⟨0x40400de7,2,40,0x1081a108417ec1851fefda47c9c27ba0300c05ec3e0180a028c12f0c0b281f080c03017741f08fe117c20c1cffcaf8⟩)
    (.node 0x407001ed (.page ⟨0x40600a0b,2,40,0x1838418384e1384e83fdba79100d09c0d18180af424385a30818308e806d0249c28156480a0180564⟩)
    (.page ⟨0x407004af,2,40,0xe105c203817a41f08307c1feb63c2806141db818120480e0180e0180af8421911c1071cf038060184038822259dc3016108⟩)))
private def s8_4 : Table :=
  (.node 0x40900a2e (.page ⟨0x40800a4b,2,40,0x2ce642108420e1673fd4b40500c0305409014030172018505fe3a0280602be0d0140303c4d00e0e117ae1806018403cc0f42⟩)
    (.node 0x40a01d3f (.page ⟨0x40900d6f,2,40,0x6017fc55a1a01e102f27382c64ff086101c2e39c09cc220880459c9a010f44feffde0c0305fa0880a84e0601a3055e0602812b4⟩)
    (.page ⟨0x40a01d6f,2,40,0x4300c0fdf87840c1f016b81850fb81f811b46d18ad80c223bdd84141d00f2a33d4b3b8e3a7f77f91e0c2043f1fb83dc090⟩)))
private def s8_5 : Table :=
  (.node 0x40c0217b (.page ⟨0x40b0297e,2,40,0x5070879e061211f703f08e13842b61ff10ef760841f09be107703bc46b89a22ce0410871b3fb7f4cfc⟩)
    (.node 0x40d0293f (.page ⟨0x40d0019d,2,37,0xf3025701820500c1781e0d8812d044098140380c03015b0184474ba0504060282b03c071a11baf2db0817a41c07c2⟩)
    (.page ⟨0x40e0006d,3,40,0x201007a04130100f05d46c090f29240f0d0f07d0090f10191f06a1084006c760483820310f10100e98604006f872⟩)))
private def s8_6 : Table :=
  (.node 0x40e034bf (.page ⟨0x40e0215f,1,40,0xcd5f321d5f3239ac3df4f237995e47f4ea793b7d3a375bb5af4c87ddfad178e294cee2fe4⟩)
    (.node 0x40f025af (.page ⟨0x40f000bc,3,37,0x8d020201001b1201f0104ef02810eef018040112f101004e802810687403010206140300f04810ab74005da201e0201e1⟩)
    (.page ⟨0x40f0283e,2,40,0x48c0327c05ef0e0182247f0bb027a03861133f870b8b9a359259fc47b205fd07c27f317b8b0181c2f1647bc0ffa37fc480fe10c1f0⟩)))
private def s8_7 : Table :=
  (.node 0x41101d0f (.page ⟨0x41003079,2,40,0x1a87e0bd47407a8178280a0180602a707c6c5071e45ff9a0aa0f879e1038c9c1b49fc9cbc184475c8603c07c90fc3978602f407c90614⟩)
    (.node 0x41200a87 (.page ⟨0x4110204b,2,39,0xd9796381c74981e87e3f7ef78d01587c3f87889203d4443e0a22dfcd81e05c1e0941e05a912024f843f087c822101d78c81204⟩)
    (.page ⟨0x41200c4b,2,40,0x7f0f421d843ac1de11bfc2c282ff030a0b1c141d210a018138280602ed1f017f89913c280602c71d71dba180608908d00c184⟩)))
private def s8_8 : Table :=
  (.node 0x413034b5 (.page ⟨0x4120359f,2,40,0x1f28fcc83233b461eb4644b01919463c3466e8c29c5262ce038e9fbec6063e05f822c7f0eff2447d1dfe1918781c5e2c6856⟩)
    (.node 0x41600d0f (.page ⟨0x41303595,2,40,0x44703c205dd0a01f09ffff20fe763e172107eff7918de4485cd12063507630f4617b41c060e80f793121930601dbcca30b500c830⟩)
    (.page ⟨0x41600d2f,3,40,0x17a012102e1006ab3e06c7223e01a23e0eb8069a7ff0fe0fe21e027eefbe10e011801f80079008d020201006e0089008e0018040401004f8028106c73010⟩)))
private def s8_9 : Table :=
  (.node 0x41b00c6b (.page ⟨0x41a0205d,2,40,0x20a5d22c859c1fbbd64183a03d58761f8fc17643f0ac7e0fc2dc8b00c1d03d70180bc18076f0c03f78602be83074033ad8321f972⟩)
    (.node 0x41b04cf1 (.page ⟨0x41b00d47,2,40,0x72e1f47910fe17603e113c20f843ee24841618103d22c8c20b500c283e49f99068fa0f5c2227c23083b547898a84⟩)
    (.page ⟨0x41c001dd,2,40,0x3507c2405b80f0ba10f837a01c0603c2a841e078bae9d3e0f85cbc3f7030a0b5c0c287e0bd427381c0603c0e5d1f074b9a0aa0f81c68baf0e3a⟩)))
private def s8_10 : Table :=
  (.node 0x41e004f7 (.page ⟨0x41c04d95,3,40,0x3ea7da68780ea0687845b07e6206780ef306780791060a025d1f04fa7e1062027c1dec07fe01f005ae02820204780fd824fa3eb1b0103788⟩)
    (.node 0x41e06d63 (.page ⟨0x41e00a27,3,40,0x723e403dde40643c40279010022c10211f05a012018e62027c1dec07ec1201f007b27c10801006ab023c4006876001a43c03f90f⟩)
    (.page ⟨0x41e07075,3,40,0x1a43c16cc101d0f101d0f101d0f102dc05001f004f012b014102c1006e906eb3c01e00eb8069a01be98b8107e627e05921040643c40⟩)))
private def s8_11 : Table :=
  (.node 0x42300cae (.page ⟨0x4210454b,2,40,0x1d1e2ebcf3c3f1cbec9080b72f9e26807c108e1f4fc7217fe184511f86dff061116be184512f9e301d2212cec38e9f8e6e47918f83e3029cacba0f87f0bb4⟩)
    (.node 0x423084b6 (.page ⟨0x42300ce6,3,40,0x17c23e4007ba06780f8807c23e37fa0607e0384006f2067807f838078808d80eea380ebe109f028405ac01c93b10ac18103806ad3c06c7243c29⟩)
    (.page ⟨0x424001dd,2,40,0x783ca6e806ddc3e029cac7a1f83a78d43f07bb127b1d76180f02abc300e43f36ecf83e3a0c282d7030a1f82f509ce0f1d3f070b86140f306ebcb380e3a⟩)))
private def s8_12 : Table :=
  (.node 0x4250752b (.page ⟨0x425001dd,3,39,0x1062067806ca780696723e4046a872067806f206780fb516cd78781e9a1201f005ae038005e409e4103806e906c76001e0038c780ab4069a⟩)
    (.node 0x42602057 (.page ⟨0x42507873,2,40,0xf03bd112e0642228441e072e8f83b64c3c2a4220f01fe5e59c1f79e3c650bc182b03c0f911ffc3ac430348c7c2bb83c8fe⟩)
    (.page ⟨0x4260205b,2,40,0x194e9105d90603c2a841e056fc0c3c2e841c343f2a4220f02e68301e15420f03c5c93d192650883c06dd919dc⟩)))
private def s8_13 : Table :=
  (.node 0x42804165 (.page ⟨0x42607873,3,39,0x1001e008b707a7590f1005f81027b809b8780fb018100de83defe8108001d101a8af3805983028a827f006e00a98069a3ddae40607fa06382dd6102e1001a4⟩)
    (.node 0x42a01c2f (.page ⟨0x4280442f,2,39,0x17a84e70b00c076c920385cd07403f99922207f78724180fcaa221024ea197723f060aa32100fe1e0c1d01cb07c08f610e9c1707c1f07c⟩)
    (.page ⟨0x42a03517,2,40,0x4a70f1822f87da7d80607f68ca337843ff83e5437a64ca337845c34183a01f7e0b8087e10f7024073f060e81f360c051786039c030⟩)))
private def s8_14 : Table :=
  (.node 0x42e058bf (.page ⟨0x42b0204f,3,40,0x1a0807df7d938100187d37c07843c400fa11008b0101de009b306ec029005a009e408cc07991006e702a004a11010c13dd1f418802880088058801c02027a2ee61f8a0290⟩)
    (.node 0x434044cb (.page ⟨0x433001dd,3,39,0x3c400fa11008b0102dff029005a009e408cc07991006e702a004a1100aa7069a3efa921884691de0109f07b0201290201006f906e720028003c8690aa72005fa⟩)
    (.page ⟨0x4340484f,2,40,0x1baf1fa27e407eb8f038bddd8a23f0c22f16a0184512f8a2f37a08be071d0bf6c7f048411080ee1bf322c4204cd9f7d06f7b0f704ce078c074896771c74fbd65f0c093eccfc⟩)))
private def s8_15 : Table :=
  (.node 0x43d004f7 (.page ⟨0x43a0015d,2,40,0xe3a0fef585c78252901e663e0a2bd5c781443787d9e80621f9bd00ca01e60b90fdf7ee6a49cbe49f15417bc98d8780cb9424383dc1101f6818139c3c603a60b382202ce910⟩)
    (.node 0x43f0215f (.page ⟨0x43d00a2e,2,40,0x20c1f016bc24cbc20c0301db23c54418403cc1f059d8438e03fbd6171e094a407998f828af180fcb90de1f1ee018443f44601887e6f4030887e1e60b9⟩)
    (.page ⟨0x43f0387c,3,40,0xab0069a083deaa7100188c00f07c0210fb0102fc3078c02801005a0028007d408dc0789078702800ef8069a02803dd698408050802af62df027f010f8069a7ef284189d07d7381021⟩)))
private def s8_16 : Table :=
  (.node 0x44408cb6 (.page ⟨0x44300d67,2,40,0x127ab9e87e0ef477e81a57048061015e099c0900c0301db23a5c900c2079e0901774483f78ad8f43f05d823b125201bc6e80c1f016b084cb080c03037b08⟩)
    (.node 0x44a0215f (.page ⟨0x448001dd,2,38,0x1845ebec05179bd045f0fbe231253375ea248fc379c0300c202d41338060280ed91dee3a44b3b86038683077f7eb1f33892f2fba0c8405f80695c0f704ce078c117c0e3a⟩)
    (.page ⟨0x44a0384f,2,40,0x30842f87db5ac06b0d9a7388fdc0c282d703881f700e030160301cba3c4c30a1ef41c742fef3893ef81e0300de7c0c28bef083c6478986140f305d708fdf258375e3f457ab9b2f⟩)))
private def s8_17 : Table :=
  (.node 0x4590147f (.page ⟨0x452001dd,2,40,0x78c117c07fadd70287f01bd303dc13381e3045f038e9ffcebc1fdfd399393f3f9425f83ccc98e0f701f685af058c931745f038e83fbe6d126b7e7f28887d501fb83dc1117fc55a16bc16324c5d17c0e3a⟩)
    (.node 0x4620215f (.page ⟨0x4590215f,2,40,0xf8a16bc16324c5d7993ef595cb487c300de781ee099c0f1822f87f2f3cbf94443e4c70f8a16bc3c608be071d3ff99d85fe6bd97f28887c98e0f704ce078c117c0e3a0ff589f895940f1822f81c74fde61415efa⟩)
    (.page ⟨0x462025eb,2,40,0x358507fefe5d447ecf40f1822f81ff7bd6890841f014210979f39524ba63c3dc13381e3045f0fff2327faf8b33d009e1f45f02fff9583fffce1faff6038469380f9083edbc60fc9607b826702c0dc81a0e81e781c74fe523f0dfb3⟩)))
private def s8_18 : Table :=
  (.node 0x4dc0094b (.page ⟨0x47c001dd,3,39,0x7ff89bc40f6c44081a4103fe8981f887ff7d0100dc080ec7c06fffde202c080be3ff7a010f8069a04fff2c606bfffec403fce8c07b012b00e9010f8069a3ff2e17fc591098c19e00e9010f8069a3fb7f210bc07d40adc0e9010f8069a⟩)
    (.node 0x10100300967 (.page ⟨0x4df00987,3,40,0x24613c340807012c080701408cd101e503fffff98106920e0480c080da1e02208286fff09f22c080ba02bffdb77a2780819502fffdf10fffd8960b80aa8805bffff13a3ffeaf01c080e803c0808001b604fffec64080ed0d9f04fef2904187d609fff6f0⟩)
    (.page ⟨0x1014020005f,3,39,0x3ffdfc018070103ffecd30080775408083408cde201e0201e47c03febfeee401827ffddc100c044088d81808078a01f003feffeee37f603fffa822020438408798069a01fe⟩)))
private def s8_19 : Table :=
  (.node 0x1024070090b (.page ⟨0x10200200059,3,39,0x1808180442c0c3ffd8c01d14081874086b808084003fdbff6f401a43e22107fffbc1202043ffdf014713c24160603013ffe8302820204384087981806820284⟩)
    (.node 0x1034050083f (.page ⟨0x1028020015d,2,40,0x1fffe3623f1fffc2e18503084ef41ff3ffeebc0c2119784fffbd20c210f504e10b0e13fffb5c4fffe972f84df087fd7ffeec070843d00d46d1bfffd45fffd2e683a03fe7fff720384211807ffffaa28429ff8e3a⟩)
    (.page ⟨0x1034060090b,3,40,0x7e3fff827ffef60180809f01c33e3ffef206787fffc82718107ffde824656c0f4086f4069a03fcbff292403fffec123fff9e01813ffee57fffd3408187243c03fcfffdcc383fffc6261201b8387ffe92⟩)))
private def s8_20 : Table :=
  (.node 0x104c0600949 (.page ⟨0x103c0e008a6,2,36,0x306108c6c6507fffc6064f8c3b187f9ffffcc5108421b3f050842100fffee4030a0f83fcffffdb2784215c8ffffeae3fd61085e02ffffca8f03fffdfa3b841e1fffde82ffffbc8f8490f828427bf8e3a1fe7ffe377⟩)
    (.node 0x10680d00925 (.page ⟨0x104c0700827,3,40,0x10647c3ffe8c10687801bffdf03e01c080804081a6102e103ffea73e0881808ed507fcfff0be01c081e07ffe904088f80bf8fff7921001e001bffe9010647c3ffdd41001a04001bffea8064081f03fffaa067606⟩)
    (.page ⟨0x10681000835,2,39,0xffff575507c1fbffffb9c0c150240bfffe9e0c0d23f9fff764182a0480ffffcb047708184212d103fffffc0c08fffe571f8907fff6b91bc20fdfffff09060e80bfffc60183784⟩)))
private def s8_21 : Table :=
  (.node 0x10840f0083a (.page ⟨0x1070050081d,3,40,0x7ffe9710627e3ffe8a10687801bffeae3ffffe01b43c3ffef406787fffc8102c100bfdfffdd43ffffe01f03fffb27c018080807ffea001a43c03fcfffe9c3ffffe01f003fcbffee902fffeeb018081a07c7fffc8102810⟩)
    (.node 0x108c080085c (.page ⟨0x10841a00839,3,37,0x4080ae7fffc81028107fffb43c03f0ffffb63c01bfffc84080b87fffc40404c080983ffff03ffff8387fffd03ffff83801fffdf3018081dd303ffdf301d140808c3e7fffc203f3fffec910627e3ffe8a106878⟩)
    (.page ⟨0x1090030082b,3,38,0xd80809f4080ae7fffc81028107ffe9003f0ffffe2060a0601da0602fffdd2103e01a23e05bfffc23840808301bffde53801a83801bffdf006384081b206387ffdd2018081977c3fffcd0638⟩)))
private def s8_22 : Table :=
  (.node 0x10a02400871 (.page ⟨0x10980400836,2,38,0x3f23ffff243f1ffffc3cba0f82ffff282a83e0bfffc60f808bffff303e03ffff9613843e0fbeffff180a1084207ffff89321085fc28421883fff848fe44210e40500c1080fffff407f9fffff748884210dbffef485084633⟩)
    (.node 0x10a82800925 (.page ⟨0x10a80300827,2,36,0x60e8087fffffa30bfffff4637fff878306f089ffff18060de105fffe307c04684210b088fffbbe0c2118f0445088fffed5241fffdaa66e844⟩)
    (.page ⟨0x10ac060084b,3,36,0x18080c43ffef54081871bedffffc402c0809b1009bfffb6100380808b40408080018080807ffee9103c4080cb3c03ecbffee6407fff88783fffa43e40809e01fffffd01ffff8b4080b805bfffe0038080a04001ffffa0601e027ffffe⟩)))
private def s8_23 : Table :=
  (.node 0x10e00500856 (.page ⟨0x10d0030080f,3,39,0xf290f0bedbffeea40028080803fff844080807c3fff814080f83fff8b3c0280808004ffffc43c403fffa001bfffe13f01ffffc401c0809c780201bffff63ffef103eec080dd02c0809b100cbfffd14080c0018080807ffee9102c104080cb3c⟩)
    (.node 0x10f42c008c6 (.page ⟨0x10e0070082e,3,38,0x3ffffd128080be5d3fffd44080937fffdd1f1d1f07e5bfffc101bfff894080f7048080803fff85128080be5d1f3fffb5408093191f7fffc41d1f03ebffffa601fffee20c8081cd02fffeaf018081e007e9bfff9d4003ffff8838058080a20cc0808240809f40809d⟩)
    (.page ⟨0x10f4340084e,3,40,0x4c080ed0dbfffd13ffee040829c107fffb403edffffdc02c0809b0cbfffe12101c080900f01c0808003ecbffe86028080800180808001bfffc002808080058080804002c0818004c080807e3807eefffd8a0fc082ac3fffb03ffee04081e4103ffee53c3fffa701a43c07e5bfff9f01bfffc94080b740⟩)))
private def s8_24 : Table :=
  (.page ⟨0x1110030082b,3,40,0x1808080102be7fffef91fef80808a0affffb8020d80808e08918081ac102ff1bfff9f0ec080cd103ffee940818703e2ffffdd0180808003c080800480808004ffffe20d8080a140809d7fffd80f2903f1bfffb20d8080a101c080843ffee503ffc081cb7ffff00fe6ffff8204fffffc04c080ed0d8080a17ffe904081e4103ffee5408187⟩)
private def layer8 : Table := (.node 0x42408c76 (.node 0x40e0207f (.node 0x40400d77 (.node 0x104b0f s8_0 (.node 0x11f2bf s8_1 s8_2)) (.node 0x408004f7 s8_3 (.node 0x40b0297b s8_4 s8_5))) (.node 0x41a0201f (.node 0x4100256f s8_6 (.node 0x4120358d s8_7 s8_8)) (.node 0x41c04d55 s8_9 (.node 0x4210450f s8_10 s8_11)))) (.node 0x47901daf (.node 0x438048cb (.node 0x4260752d s8_12 (.node 0x42b018cb s8_13 s8_14)) (.node 0x44300a27 s8_15 (.node 0x450008a7 s8_16 s8_17))) (.node 0x107004008b4 (.node 0x101c060082b s8_18 (.node 0x103c0d008b4 s8_19 s8_20)) (.node 0x10cc070088b (.node 0x10942200878 s8_21 s8_22) (.node 0x110c2b008e1 s8_23 s8_24)))))
private def s9_0 : Table :=
  (.node 0x1010fe (.page ⟨0x6af,1,37,0x3cbbef32190c87487c8643648645219918b4514516afb90be6cf228bfd1191e4f48fffafff191c864⟩)
    (.node 0x10295f (.page ⟨0x1011d7,3,38,0x1e00580102001d406fc10101070602004e01030101001b0301005b0201001d406fc101060101060101004e0081010⟩)
    (.page ⟨0x10296f,1,40,0x5a57f9767e643a451451450e86432290be645748a190c874321916d1e8bc91190c8f4897fe192c5ff8a485f⟩)))
private def s9_1 : Table :=
  (.node 0x1049ff (.page ⟨0x103daf,3,40,0x120e020e025e101052021c02025c2004e01020201010201010540c042c10301005f01010627e05804010⟩)
    (.node 0x10755f (.page ⟨0x104cf7,2,40,0x1a4221f02c40380c0580c0700c0d420f0480b100e0306f082fe0320c05e0c1521f9dc812018060e82b900c8ca33746⟩)
    (.page ⟨0x10756f,2,40,0x4c030350fc16201c0602c060a88c811dc22dfc3088bff2c0305507c5720190602f0603806069087c2405880646518d8⟩)))
private def s9_2 : Table :=
  (.node 0x10d1ff (.page ⟨0x10947f,3,40,0x2901005e0201001f035e002901007e01007801001a0400e901068780580201009d202043805c012060a062810301062063840⟩)
    (.node 0x1111ff (.page ⟨0x10d4ef,2,40,0x240300c1d0172080c0307405fc06100bc3017a0180a07ec0418060e81bfe1c1b10fd1080bd0440300c1d0362038362f57e0180610⟩)
    (.page ⟨0x1121ff,2,40,0x2c0307405c81210242018420884090806103c20282fd0442088bc30741d880646518580c0700c0d21107824178a121c17e0180a0e80bf0⟩)))
private def s9_3 : Table :=
  (.node 0x404008fc (.page ⟨0x11b9ff,3,40,0x2040301340701383ffdff102020101022020438340c042c104086b008404004fa1e027010647c0480b6bcfe01c080188008807080⟩)
    (.node 0x4070083f (.page ⟨0x40400997,3,40,0x103ffcd012063824100c04527e3ffdfc18102810201202040a020428102008080808081810103ffca814102c10⟩)
    (.page ⟨0x4070086f,2,40,0x787fff3e3fffcc05230f02a060c2260483ffeff032709c23c0441e0521078213ffeb70700c1100c0721105c6107c⟩)))
private def s9_4 : Table :=
  (.node 0x40e008ed (.page ⟨0x40c0087b,1,40,0x118b231686452be647fffafd8c86e33191dc645a1916c9dc8cb1e8ffff5bb1916864722791d727727f2⟩)
    (.node 0x4120098f (.page ⟨0x40e008ff,3,39,0x4072020438403ffcf02206384062020438403ffdf0181028102604384204383ffd801810019b0638030401383ffeff⟩)
    (.page ⟨0x412009c7,2,40,0x217c41e883e11fff664180bc180b4180bc180ac41e883d0fc3fffd880e10846465185a328c5f187630f467ffd9c0646⟩)))
private def s9_5 : Table :=
  (.node 0x421008bd (.page ⟨0x41b00967,3,40,0x63c3c01bffcda102e10301062023c403ffdca060a066810620204783ffcda1028103010640438403ffd98102e102c04⟩)
    (.node 0x4250096b (.page ⟨0x421008f3,3,40,0x10620638403ffe8e060a0628102606383e06383ffec30638403ffe91106106384001013ffdcf060a062c102c102606⟩)
    (.page ⟨0x4260083f,2,39,0x328c9d0883d0881ffff0d0602f0602d087c1e843e3ffeb614614030420784e1fffd346518580c15211078⟩)))
private def s9_6 : Table :=
  (.node 0x434008ed (.page ⟨0x42b0086f,2,38,0x222844160301c0307ffd991878240f211078240dfffef21114220b0180e0183fffb488c10843c0e2f⟩)
    (.node 0x43a0096d (.page ⟨0x4350086f,2,35,0x22284416030548441e03fffaf230f048166648882cbc7178bfff62480c1d0408821d890⟩)
    (.page ⟨0x43b0085f,3,39,0x21008060236405a7ffe901028103010640438407ffdb00638405306190204191f211f7ffe9072020438211f⟩)))
private def s9_7 : Table :=
  (.node 0x444009ad (.page ⟨0x4420085f,2,34,0x6518d80c0d2110f87ffd5d0602f0603806069087c241fffdf664888a11039786028bc30⟩)
    (.page ⟨0x448008b7,2,36,0x183a08ffffffabfff76e183a07ffffbe083fffeb2421d05ffffdf8c3c120fffe5c348441e0717bffed48c3c120690883c120fffb980c1d0⟩))
private def layer9 : Table := (.node 0x40b008f3 (.node 0x1091ff (.node 0x103d9f s9_0 s9_1) (.node 0x118dff s9_2 s9_3)) (.node 0x42a0096d (.node 0x41b0095b s9_4 s9_5) (.node 0x441009e7 s9_6 s9_7)))
private def tab : Nat → Table
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | _ => .empty
open SharedSigned734.StockSymmetry734
private def scan := walk (orient symmetryMask) (compactSkip tab codec)
private theorem nonOverlap : symmetryMask &&& (symmetryMask >>> 1) = 0 := by decide +kernel
private theorem fixesGoal : cross symmetryMask M60 = M60 := by decide +kernel
private theorem fixesFull : cross symmetryMask M2 = M2 := by decide +kernel
private theorem rootCoverage : roots.all (fun s => reps.contains (orient symmetryMask s)) = true := by decide +kernel
private theorem ps4_0 : s4_0.proven codec (scan 3) = true := by decide +kernel
private theorem ps4_1 : s4_1.proven codec (scan 3) = true := by decide +kernel
private theorem ps5_0 : s5_0.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_1 : s5_1.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_2 : s5_2.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_3 : s5_3.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_4 : s5_4.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_5 : s5_5.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_6 : s5_6.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_7 : s5_7.proven codec (scan 4) = true := by decide +kernel
private theorem ps6_0 : s6_0.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_1 : s6_1.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_2 : s6_2.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_3 : s6_3.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_4 : s6_4.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_5 : s6_5.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_6 : s6_6.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_7 : s6_7.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_8 : s6_8.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_9 : s6_9.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_10 : s6_10.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_11 : s6_11.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_12 : s6_12.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_13 : s6_13.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_14 : s6_14.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_15 : s6_15.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_16 : s6_16.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_17 : s6_17.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_18 : s6_18.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_19 : s6_19.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_20 : s6_20.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_21 : s6_21.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_22 : s6_22.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_23 : s6_23.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_24 : s6_24.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_25 : s6_25.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_26 : s6_26.proven codec (scan 5) = true := by decide +kernel
private theorem ps7_0 : s7_0.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_1 : s7_1.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_2 : s7_2.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_3 : s7_3.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_4 : s7_4.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_5 : s7_5.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_6 : s7_6.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_7 : s7_7.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_8 : s7_8.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_9 : s7_9.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_10 : s7_10.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_11 : s7_11.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_12 : s7_12.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_13 : s7_13.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_14 : s7_14.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_15 : s7_15.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_16 : s7_16.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_17 : s7_17.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_18 : s7_18.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_19 : s7_19.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_20 : s7_20.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_21 : s7_21.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_22 : s7_22.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_23 : s7_23.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_24 : s7_24.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_25 : s7_25.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_26 : s7_26.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_27 : s7_27.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_28 : s7_28.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_29 : s7_29.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_30 : s7_30.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_31 : s7_31.proven codec (scan 6) = true := by decide +kernel
private theorem ps8_0 : s8_0.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_1 : s8_1.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_2 : s8_2.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_3 : s8_3.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_4 : s8_4.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_5 : s8_5.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_6 : s8_6.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_7 : s8_7.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_8 : s8_8.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_9 : s8_9.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_10 : s8_10.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_11 : s8_11.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_12 : s8_12.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_13 : s8_13.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_14 : s8_14.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_15 : s8_15.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_16 : s8_16.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_17 : s8_17.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_18 : s8_18.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_19 : s8_19.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_20 : s8_20.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_21 : s8_21.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_22 : s8_22.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_23 : s8_23.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_24 : s8_24.proven codec (scan 7) = true := by decide +kernel
private theorem ps9_0 : s9_0.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_1 : s9_1.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_2 : s9_2.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_3 : s9_3.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_4 : s9_4.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_5 : s9_5.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_6 : s9_6.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_7 : s9_7.proven codec (scan 8) = true := by decide +kernel
private theorem ready4 : (tab 4).proven codec (scan 3) = true := (atNode ps4_0 ps4_1)
private theorem ready5 : (tab 5).proven codec (scan 4) = true := (atNode (atNode (atNode ps5_0 ps5_1) (atNode ps5_2 ps5_3)) (atNode (atNode ps5_4 ps5_5) (atNode ps5_6 ps5_7)))
private theorem ready6 : (tab 6).proven codec (scan 5) = true := (atNode (atNode (atNode (atNode ps6_0 (atNode ps6_1 ps6_2)) (atNode ps6_3 (atNode ps6_4 ps6_5))) (atNode (atNode ps6_6 (atNode ps6_7 ps6_8)) (atNode (atNode ps6_9 ps6_10) (atNode ps6_11 ps6_12)))) (atNode (atNode (atNode ps6_13 (atNode ps6_14 ps6_15)) (atNode (atNode ps6_16 ps6_17) (atNode ps6_18 ps6_19))) (atNode (atNode ps6_20 (atNode ps6_21 ps6_22)) (atNode (atNode ps6_23 ps6_24) (atNode ps6_25 ps6_26)))))
private theorem ready7 : (tab 7).proven codec (scan 6) = true := (atNode (atNode (atNode (atNode (atNode ps7_0 ps7_1) (atNode ps7_2 ps7_3)) (atNode (atNode ps7_4 ps7_5) (atNode ps7_6 ps7_7))) (atNode (atNode (atNode ps7_8 ps7_9) (atNode ps7_10 ps7_11)) (atNode (atNode ps7_12 ps7_13) (atNode ps7_14 ps7_15)))) (atNode (atNode (atNode (atNode ps7_16 ps7_17) (atNode ps7_18 ps7_19)) (atNode (atNode ps7_20 ps7_21) (atNode ps7_22 ps7_23))) (atNode (atNode (atNode ps7_24 ps7_25) (atNode ps7_26 ps7_27)) (atNode (atNode ps7_28 ps7_29) (atNode ps7_30 ps7_31)))))
private theorem ready8 : (tab 8).proven codec (scan 7) = true := (atNode (atNode (atNode (atNode ps8_0 (atNode ps8_1 ps8_2)) (atNode ps8_3 (atNode ps8_4 ps8_5))) (atNode (atNode ps8_6 (atNode ps8_7 ps8_8)) (atNode ps8_9 (atNode ps8_10 ps8_11)))) (atNode (atNode (atNode ps8_12 (atNode ps8_13 ps8_14)) (atNode ps8_15 (atNode ps8_16 ps8_17))) (atNode (atNode ps8_18 (atNode ps8_19 ps8_20)) (atNode (atNode ps8_21 ps8_22) (atNode ps8_23 ps8_24)))))
private theorem ready9 : (tab 9).proven codec (scan 8) = true := (atNode (atNode (atNode ps9_0 ps9_1) (atNode ps9_2 ps9_3)) (atNode (atNode ps9_4 ps9_5) (atNode ps9_6 ps9_7)))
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
  have h := rootsByCompactWalk symmetryMask nonOverlap fixesGoal fixesFull tab codec valid 9 roots reps rootCoverage work
  by_contra! b
  apply refuteSamplesLive 10 10 truth rows pins (by decide +kernel) _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h C _ (by omega) hr
  · intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    simp [oneRow,PEqualNP.Represents.oneEach]
  · intro g hg
    exact ⟨(hf g hg).1,(hf g hg).2,by simp [NT]⟩
end CompactOrbit812129

namespace CompactOrbit3672369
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
def pins : List Nat := [0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000]
def roots := pins.sublists.filter (okRoot 10)
def symmetryMask : Nat := 0x15555555555555555555555555555555551555555555555555555555555555555555
def reps : List (List Nat) := [[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x30300003000300000c0c000003030004000000000000ffff000000003ffffffff,0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xaa550005500550002a9540000aa550001555555550000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000],[0x55aa000aa00aa000156a8000055aa0002aaaaaaaa0000000000000000000000000,0xcc030030303030303300c00c0cc030030800000000ffff000000000000000000000,0x10084048240824082402101209008404822aaaaaaaa0000000055555555400000000,0x15000002a002a002a5400000a95000002a00000000000000000aaaaaaaaaaaaaaaaa,0x200480841804180418012021060048084115555555500000000aaaaaaaa800000000,0x2a000001500150015a80000056a00000150000000000000000055555555555555555,0xc00000fc000c000c0000003f0000000fc0c00000000ffffffff00000000000000000,0xc3300c30c0c0c0c0c0cc030c303300c30c0000000000000000000000000000000000]]

open CompactSearch734
private def wordBlocks : Nat → Nat
  | 0 => 0x1004007c020009f2109f210842109f225294a484213e00080017c4217c1f00084f9088fa108fa1084210847c21f842847d088421f807e10844217c5f84210843f08084217c842108007c00421084084210a10842000001ff800000000f802108420f8000
  | 1 => 0x8fa53f4a41f07c010843ff800806318c60000240a5294aa5294a318c630c6318c5294a594a5297fe000000f83ff10842084290fd1f42000ffc00ffc008c6318c212843e108420003fffc3f087c0007c210fc20f801ff801f00c6318c000200108c21
  | 2 => 0x1846108400f8231fc63f42908def7bdfe10fc00100000f880000000813ff2118cfb18f7bdefa53f4a03ffffc21fa42217c4200040f8002f83def7bdfffc1f47d08fdef7bdfffffc1f84a10ef7bde801f4013f4a522f885f07c0800000007ff07fe842908
  | 3 => 0xf83fff8fe318c0200000400000001004210c4052108452fca514842fe31fc6084f93e00008001000008425080000403108421085ffa3ff423e1f84210802100048046108419f6319ffa10804000f8802f83e8423ff27c844211f4080207e10843e10001f
  | 4 => 0x5c0000842103e00040942108ffc842001f20294a7e81f80005214840202040bf294b000000200000211f47fe94a53084bf000009f93e4f9084ffc8318fe31084b102000009f213f0fc2106318cf87e30845f1001284a10f8009000000443f0a42108431
  | 5 => 0xf800080100400140001087f1017c000000027ff294a42003e006c00003000000006c021086247d484252b4a41f0240007d20f9084ffe94a51000000318c7f09421083c00001d000009000004400000000fc4212be84291f10000f8000f843108422108c2
  | 6 => 0x18842ffd3f4a4401200a5295fb800003c00002f705ee210843fc00000200f8000f82094a53f84200821084261086608c21080400081084ffff8c6306318df803e00201f00080f80010ffe184230805210841f0801f5294af83e800000fc1080210207c00
  | 7 => 0xbfc1e003e05001f01800f82400021f0025084210842301084bf82020025097e08c211f084690fcc631be5294a000008fb18c60000008000008047c00013e004210a4360000108021008c21088421480003c1f000014210942108461084200800100
  | 8 => 0xa429083e008043108400005f8001f01000f80000037f1085ff885f10fe308528423f1843f000040087e1f84a52fca007c20318df3001f02000f808c421084310842128423e00101f40000f9000006a10841f00202108461184210000f880007c80003a0
  | 9 => 0xc4210842188410a4211084211f8010007a10843708420f8001210c420842009ef03df085e10842d08000007400f803f843101885f10c21084001241ff84210ffe10abea52a10ffe000fc00083e0077bd077e04001f01000f820002109422908421085210
  | 10 => 0x421e84210e42210f421084e10000084211f40100fa00047d001084f1084215c4210a7f4010010843fc21fcc3f0843e30080052148f87e10ffe01201ff7bde37cc637d9f63108ffd0a57d4a10862177bfef400fc01f00008f800020080f800207c0008421
  | 11 => 0xf800847e00843f0002021081ffc7f188623084000220afa9080004080a02040100200cffd8c294a5fb3ec67fe427c842148405ef7b884290b084211def7a017c5f1200007c80003e04001f01000f804007ff18c621c84210cc210ffe210800403e00101f
  | 12 => 0x4210852108431086210a4210810846fa0084200842101d8421e83bdeca5297f08fa10847d0c623e84219f42109fa10847d28463e84291f42108fa30947d08423e8488021084017c4847908423684211a421085a11f21884843e08421a84100fa10047d08
  | 13 => 0x842508fc02007e01021f52bea8421ff8802040401241f94a5f0c4290820047cc6f98def781ef7bfef0c7f18c1f0080521084843f48421f87e52fca5fffd1fffe10842109425297e40013e00021f00400007de07bde07bde03def7ff1fc603f004230fc21
  | 14 => 0xc7e10843f0c529fa7e9ffd2912842f88c217c4010be21085b083e10a1084fc7f10840fa00007c800210047ff085210803f00401f84a1f84210fc22007d08043e087d00423e84201f02100bc21084e108405f12840008201fc210fe10844211862290be2
  | 15 => 0xfa1c847d1a423f0c421f85210fc21187e10043708421f87a10fc35087e16842108760280000187e9084214c7f0100008081ffc2508881f4005f12c518c7f1297ff294bf2fd1f4a108f800027c0007fff27d08c210217c5f108425094210829f84212fc21
  | 16 => 0x7a10840842f984617c4210bf21085f18842f804216c40003000fd21087e50843f0863ffc6318fe318fe9fa5063ffc614fd214fd694cbf29493f42108c290894bf2f8be21491f02108f8100fc3f887d084a3e84213f0210840008f810047fe847d1f47908
  | 17 => 0x11f47d1ffa94affcc6303e108631ffe21083e1dec1bd843f0fc210ec242fc8427ca42621f84290fc21087e308c3f08421b840a4213e087e1062108fa10c47d0c423e85211f52108fa00847d08423604211f
  | _ => 0
private def lookBlocks : Nat → Nat
  | 0 => 0x5c000071aa000006457f00000000000019011c00000003bca10000054c00000a95bc0013c005295f19532000000000003000651810014b7105200000001c07700015ccd3f0a20ae072f4261a5274e120001745edc85306c270b50d8007fc7e464000000027568000550020389c0000000000457344e72c5877c000020600000000005b11d50c000000065cd92d00031c000000008c0066c0000234
  | 1 => 0x1630000000107008631a000000d1000000000034800000000013171614001f1000003b8a5000000000002dfa00103000000000051c000000000193100000006b2207400161188000005b7840000000000000020b000008980000000001d000000248000000000034001710003b00000001bb75caf0001612c0089572000002f9a90007d001ad0008745cec7b0000e00079400000724bc005646621595001d4
  | 2 => 0x3fce50010e0015b70433000d40000085dfe5f80045800000000000000000000002e1890015160c508d6202ecf45f13a00000000000000000000000000013400000000000006e0018208000252330021b011ce001920000000000164007689737454330c2864001a8716d9d1414377e0008c61800000001247a40051400000000000086800370003b400000c600000000001740021800000000002e6fd3608800
  | 3 => 0x4c0730012d4a800035a50c17d00000000000943d3a40000070001be3d83503800690c4001ae4f0006d1794085a388e12663720cd5044ae8092659988000000000000000001e435c0036c00448007ae2914c0084c2a000ad7d400000000008b2d80000000000210005f0004d01d151e400320086bca3000006580061ddd7d92b000006c0000000024c006c9730014171800000001580000000000fb000007ec00
  | 4 => 0x55c000009e000007f000000000000000000002104209a0021200000000a60022d00106001236e40000000001290016b588004b0801bda600000461d5001e2631c3000c3000006d4df1b400000000011b4f4a4834da6800056000000282380009000000003f4894de1c1040087c4a000000053e2111e00000000003049600000855b7000007b4ac000008b0c0670f777901000ba1dc9f6000063c1d8840000000
  | 5 => 0x3e400000000013933d3b1d9425a8954d55e2c88c3cc0044c00000005b40038cc50fccb000000000000031000005b87f42955130396f528000b30000044000000006296961400000e422800000000000000078804e76699e47c8d1d4004360500000000007a00000000360003791476c00760000001e0014f10c00000000b4000142c00150000008b829000490005c000000559f4b800469e7000002f0005d891
  | 6 => 0x8454800e23000b768800001a3001b8000f200000000131f000574000000000000000e03a800338060016000000328a88e236000006f1b10000000046000b9001440000000000001f90000000000001ef00000001780009006c0059e2a43000000193f8c900000001e37d0000000000000001f07640000000000d371d006a000731d3048000000009c0000149000000021e0018b025ab49400000000000000239
  | 7 => 0x22f0f8008747b208a7121cf8295a26d8d0000000000001560000059400000008adf3001ca0000000133000005380000000590005dc0078000108f80002f0019d2c63206a0f000d600000000170423000000001ee000e80000a000000000000000000bf051520015c8900000000000f51850b06140001ea3adc9001e6470006cd2200200838000000039a0c20400001d200000000000000000000001f714400
  | 8 => 0x811ac00000684642c000001040c8000000000175664d0660003e8000000000000001fd0000000000001a7000008200000000000000013f0006000000000f05340000000424002a8007587a0003a00000000006e8000010f00000000000000000000001116180063800888a0484008240000000000002ad840003c708001100f550008a0000008f00000518003c40007d7a8585e000670000026000001f2
  | _ => 0
private def shiftBlocks : Nat → Nat
  | 0 => 0x280082000130041104412044b0040000822008020986000c4000000100000900d00003050420040000005085c1484011402000840000000840400000080c2084470048028801000430142000c0129c00
  | 1 => 0x801094a0280201000310000080005884000c010186201040010610806558ce5000010000b18c62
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
  let b := w % 191
  let v := part (shiftBlocks (b/128)) 5 (b%128)
  let p := (w % 1151 + v) % 1151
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
private def s4_0 : Table :=
  (.page ⟨0x4d314013,3,39,0x1bdea7e980888e05fffffa05a09483ffe7c808c0808044848088b033f7bff88006dff7fffffff0108880809840908401bffffffffff4028bb39ff7bfe7f8048080808e0283e2befff8019ff5bfd7f002e7fffffffa58a681aff80a80809840908437d4bee88e01e3faffeffc1a81b8847ffffc04fffffe53eabe97bc0188801bbfb8a00281809818846fedbea88e2c80c0bff40280808f07fffff222babb8187d910a529af8d2195808001a0f84cbbbffb⟩)
private def layer4 : Table := s4_0
private def s5_0 : Table :=
  (.node 0x50c1e89c (.page ⟨0x43e09455,3,40,0x1efe4208c049ff83ff98d3fff940eb4ef880289e002e688059ffa79c28e018f8102988f17f243f8ad08be07c841909110a809f9e78824bfb09706a0b82fbc03bbe0b1028080b00380c7a37fb8a50182b8955fe804fc87e6039880188037e210860abdb09f01bffff20bc0a8bf208f2ff44ffe⟩)
    (.node 0x10bc1600851 (.page ⟨0x50d34c33,3,40,0x10a87f97f747c220cd27f9ff9887688f01beb7bc01c8c404bf97d93fe328ac218e95bfe7ec258df001db89c22f98d417cd97a53fffe876b8f378dfac2093f89b27b4188c78b18e01efe412fba7e002908f20b00187b7e5108f179407df38d1a501efe437fe1184bff347c210a510a80af2e7f8⟩)
    (.page ⟨0x10bc200000b,3,38,0x11bfa0bf40dfc120cd7fdef302c080c020cd01bfbfe101c097d428ac7fd7e307ef20cd01bfff843fffef0e0bf5fee0d20280f7e203f1c0a0bc05fffffa02bfc88e05ffffe803fa80c09801beb7bc01c8c403bfefba10a87fd7da28ac0ff9ff989847c201bed88904c0e09d3fe307df17f9ffb8ca47c220cd⟩)))
private def s5_1 : Table :=
  (.node 0x116c4105426 (.page ⟨0x11041400026,3,39,0xbf680d7fa27a3188420bfc0df27a307df07ffbfd0fe27a307df03f7bfd0f0108f179408ffd8dd108f1794058080b90180808f03f9bfd897108f1ef303ecfff8d8188410a80490bfe7fa07f0beafe00a80808123fb81e8a80affefd810a80abfefd510a80180809f0617f2fed7e10380ffce28ac3fd89240a7f4⟩)
    (.node 0x11dc470002c (.page ⟨0x11702400813,3,40,0x1cbfd7d418840be7ffefc001bea0f85fe80dc0a09805ffffe813ff80efa007ffc0898603c080807ff7887fc8e001c0c09802ffff841bcfffb8d60c86bfffd07ffff44fcf07fbbfe8f72dc098a303f6bfaff1108f1ef30befc088ea0980808006ffcfc61f9c10a007e43fe8ba408fe803ddffc8f82f8210a501bfc0cb108f2f9818bff0d910a5⟩)
    (.page ⟨0x11e41b00451,3,40,0x1794148080818513cdc087f70effffe410a503bfe7fa048dbfe88b11c0c08006ffffc801ffffbc0180808040808417e1ffb0b4108f3fc003e2bfc8a2309e29fffffa05808080078080bb0fc9ffcfdd309e22bfe7db10a507c087fa17d5bfc88b0effffe42f9801ffe888188421ffd0e0179403ddffd9842f8201bfd0f0108f049880b7bc06b004fff9d0⟩)))
private def s5_2 : Table :=
  (.node 0x150c0500c13 (.page ⟨0x125c6100c38,3,40,0x3fffdf7ffffffffc53e4feafb20892c1bfee18840484bfe8d103ffffd7f1108f1ef303e98090ca7085bfd8dd26a609f80492ffefd903c097ac03f6bfb0ec108f1ef30483bff8ce0480c09092058087e710a84ffbbfb0830884c0c0932fadffd7bb1180808f028080b02e80b6900487bfd9b14080be77ccc097c610a803eb80808216bfc7ba309e03f9fff88f028080b004808ff03c8bffe7eb⟩)
    (.node 0x4160400200005 (.page ⟨0x1514150140b,3,40,0x17febfefb510a81001bffff407fec0809b0c81bfff881fc3fbffd8ef0180808f01c086f330808080f81fe080c09ff40bfdffd8820c81c0a8801007ffffdfc20e20bf3fffdf0bffffff940284d0f7fbbfc0ea048580b79c0bea8080f001abfebfd7d516808ff103fe80a0a802bfffa303cbfff7ff04b4c087fe03ffffffe803fd8080fe02bfffa306caffdebb05b5c091b40bfaffe8bc048080808e01f7fcc080b00c80808080018bf380a88f0c8cffd880⟩)
    (.page ⟨0x4170500501050,3,39,0x4bfffc2018090cd1bfeffffdb018080a5029fc7fbffd7f10180808f1fdc83c0a7fa03ffc080840ffabf9fd558984087f704fffea04081f82bf9ffeff505c0908f1c808080801fabf3ffe7e31c8b80888e018094808090880bfdffd8820c81c0a8800880bffffe5fbbf6c080891ffc80ffd7811485c080f00180808f07df01bfff943ffbfe8088e0028097a808808080863ffffabfd8f102ffffff0180808f07df01bfff941ff881c0a18b07febfdfb5⟩)))
private def s5_3 : Table :=
  (.node 0x4470940200005 (.page ⟨0x42f06c0d00418,3,40,0x1c0bffcffd7fb1c81c0a8805fb7fbffc08401c0c08040888480808314808080802083f9ffd7eb1084c087c83c8280a0c60c808080841f8ff4fff7fc0487bff8843c808080801482c087f41fb080c0888c0ffaffffe402bfefd210a80380809e2bffc080841bfffffffa067fb7fabf9fe458982bfffff88403ffefbe4090841efbfffffff45c80c080bf40908c4fffbfefb510a83fffe404808080c15f9480c080803fe3f9fff7eb05c086974081f827f9fff7f1⟩)
    (.node 0x4850bc0d0040a (.page ⟨0x4500741700003,3,40,0x19ddc81ffee88018080fa4080fe018388828097862083fcffd8fa3f9880c0a7e90380809e019fcff9bfd7eb1884019c84bfef840ffbc090fc03c09081ffe8820180808f01c086f31ec081c0a18d0181bbffbfeff11fffbff7fa08818098957fd3fcbfe7e11fe482c0879224808080801f9ff4fff8ee3c88fff09f5ffffefffff902c0878240908440a3fcffe8c202c087821fdbfdbff9a80180808f20a3ff80a7e71ff082c0809901c0808417febffffb01c0808413fefffefe04818080845efbffffff831ff5c081fe⟩)
    (.page ⟨0x4860800a0000a,3,40,0x1ffc08480c080823bff9febfdffdfc205fda08481c0a0bf02829ffbfebfdff90281e09081c0a0840dfea0808080808001dffc8080808303fffffffd03febfeffebff082608c81c090803ffffefffffa04818080840e80dfffffffff840280a084808080fe1089a4dffbfffffefe7fe7fec080fa09bfb480bfff865f93fefff0c00ee1d082808fc0079febffbff8f2099ee7fe8088897c808080803edffeffe687018080fa4080fe01a7febffff8079fe083c0988d1f9bfdbfffdd0380809e1fffffc0808703bff3fdffefc201b080fffff11fdffdbff8a03fefe80380a7c402bfe3febfe0ec40908401dfd3fbbfd08a01c0c080⟩)))
private def layer5 : Table := (.node 0x125c150202c (.node 0x10f83b01054 s5_0 s5_1) (.node 0x42f0380d00812 s5_2 s5_3))
private def s6_0 : Table :=
  (.node 0x4160287c (.page ⟨0x10f8d7,2,37,0x90b92185e6889407ea22587f716fa21f5e683efd12abfb3f45948221f5e683efc948b21c67ffffe9ff84e2895490a5fdfee9fff8e10b921024201bea048409080b54b4036bff45c4fc18eed1762d716ffa14f56⟩)
    (.node 0x4360145b (.page ⟨0x41d0008f,3,38,0x7df08c107e43edfea08be019fe03fe7d308c107e401be9080188037e208be6fc21ec211dc06b07e99cc40a06fc2309e06b004fed9ee07c80186bc11dc06b03fe1b108c107e401ffa7b918c0108f1ef320cd01bfb8b847c8⟩)
    (.page ⟨0x4390045e,3,39,0x3804030107c8ee63ffff40380c0fc01efc00fc2288220bc18c008801880078407df180601088214cc03c03008087fe8cc07e410a83dffd14fe208be07c83fb7d801e0803ed8a208be6fc2309e⟩)))
private def s6_1 : Table :=
  (.node 0x45211073 (.page ⟨0x4470045d,2,40,0x711e1f1080a1281f9224fc1bf6019fe2887d79a1f83eecc2a4c308220480f0420fbc24203fc03fbc2301ef900febbe44f08d2ba0c21f7ff04dff86a4783f4454987102407c1087de1210⟩)
    (.node 0x4650f03b (.page ⟨0x45211467,3,40,0x56885ffa7cf8d40ff44380fc37a04181973fe307df08c107e410a83ddfd80180b8803eb7e90287c03be88317f204888667fa08fe3ec7e440a001bbff8a03c09e01afe20ea27e8aa437a040c89250b908872fbc07e410a83de0ba37a07cf8dd488f⟩)
    (.page ⟨0x4651843b,3,40,0x3ca88f17f204bfff18c0088708881ef320cd3fc89a1ec211dc06b07fa1ab0880288006a3188409d91f01be87bf5fe801fce8d941889f0190806f8210863dc8ba42f7ce288126a605f903e0100f02bbd0d27e9f8803f8fe37a03be0dc⟩)))
private def s6_2 : Table :=
  (.node 0x49b1c10f (.page ⟨0x47b160ae,3,40,0x3a1e056885ffa01f1803ba8c61ff9508302a09c4fe2108601bff7ab02bfc0e501ffc7e137a03c899b37fe04ffe207df08c107e403bb9efd488f37f840f801ff82108640e8e601ffeeba19f827a002bbdfaf07f470fc01afa05fe870f838dfde01efe4208c⟩)
    (.node 0x4d507da5 (.page ⟨0x4a60002f,3,39,0x199fe27fa26a609f83fe89308c107e406c08dcc3ed28f06c0c8be47c208c107e410a803b9c0900287c26fff208f1ff85ffa04b8d7ef04bff8688807f402a09c4fe2108639bffa07b8a107df08c107e43fd7db309e38bfeb07b0b807e410a8⟩)
    (.page ⟨0x4ea0046e,2,40,0x7c21afcc90c23f016a889407ea22583ff9cfd9948221f5e683efc948b21c7f37f8b290443ebcd07df92916438fe6ff16520887d79a0fbf2522c871fcdfe2ca4110faf341f7e4a4590e13ff9fba1ff694e321016210⟩)))
private def s6_3 : Table :=
  (.node 0x54a01c75 (.page ⟨0x5150012d,2,39,0x7d248ef07383f53ff090bf8339589fc071ff723357283f5112c3fd0a411f80b5464284ff6b3b3290443e1ff20fe6ff16520887df798614e8bb1e4f01fd2106e2107e75ab139ff2f1045f44bf9fff4bff0ffd344a03f509fc0e70⟩)
    (.node 0x5590216c (.page ⟨0x54b0048f,3,40,0x11f005a4188401ffeaf907df10a53fe7fc07df08c107e43fa7b947c220cd3f97f118c0108f3fc07fe09310a510a83f97f147c210a510a83fdfb308c107e410a83fb5fc19f827a03fbef410fa08fe27a03fbee810fa08fe27a0⟩)
    (.page ⟨0x55a001ac,3,40,0x8fe408fbf08c107e43fefdb10a53fefdb08c107e43fe7fc07df10a53fbfe1108f17943fe0fc2fbc3faffd47c220cd3fe09310a53fefdb10a53fd7e21ec211dc3fcf8208fe2dd03fc9b208fe2dd03fc9da0ea20bfffa8f15c407e410a8⟩)))
private def s6_4 : Table :=
  (.node 0x5bd01857 (.page ⟨0x58100857,3,39,0x2dd03fd2b02dd001bf91cb40c010ffcf8830f827a03dd8a702b08802bfc88001c088b11da801bff2d810a53fefdb10a53fefdb10a53fefdb10a53fefdb10a53fefdb08c107e43fefdb10a53fefdb08c107e43fefdb10a53fefdb10a53fefdb08c107e4⟩)
    (.node 0x5f301857 (.page ⟨0x5be00127,3,40,0x4080804080804080804080800280adcc0a8081de4080804080803fe7f4188c01bfc880408080408080408080409ff4188c3ea6c440f9b3589801c080cf3fd7f83ff6fe08fe3ff78208fe3fe88447c83fb8b847c83fe09310a53fc8802fbc3fe0a61ec24091dc06b03ff9d006b0⟩)
    (.page ⟨0x5f80044f,3,40,0x3fe0b120cd3fdeb71804020108be3fffdf0207de10ae3ff093088007f040809c17fabfc0d92f9801bfe8bc28ac3fe7fb3fefe801c086f3409084018090cd20b1fabfd08b40808040808002ff80800180d08601c0d7d84080c04080803d8087438080408080408080408088408080⟩)))
private def s6_5 : Table :=
  (.node 0x10501300cb2 (.page ⟨0x10500800c27,2,39,0x3fee2101d21f7fb9580fbf2522c871ff9e281ffa96e9210243e15e663efc909321c17fd0a4151a07103e0831f7e3e48fc643e17fbfb912916438ff67d40e207820841f7a3e4cfc⟩)
    (.node 0x10540a00836 (.page ⟨0x10540200087,2,40,0xfcfecbfd085d79a12b7243248f0ff83fda8f0308220480a0183083e7dc885c300fff7eed12abff6bfd901403c10428855fff7fec80a01c18210c210844308621c⟩)
    (.page ⟨0x10540a0103c,2,38,0x1fa88961ffbf763c12101fe0fffa540c20c80e083087eeffb8a7d10fbef30ffd8bf910faf3414210be07dfa25517fd3f4490c06f9c0bfea5a048607f91a520c208812028078308fbe⟩)))
private def s6_6 : Table :=
  (.node 0x10580a00c3c (.page ⟨0x105805008d1,2,40,0x1fae7965fe085fdff2ebcd0fc1fa22a4c308220480f041087de12101fe03c3fd9f503881a01830421f7a3e4cfc1f301822580fff7ee112c3fdfad493f8f98⟩)
    (.node 0x105c1403436 (.page ⟨0x10580a00cb8,3,40,0x47c208c1188c03bff88902ffefe5188c02bffea64081f803f6bf96db18c0108f179410a0188c3fb8b12fbc3fc8c4108f179440988010a83fd8d028ac3fb7c82fbc7fd0b518b8178406a401c010a801bfb8b80888149403807c02020fa0⟩)
    (.page ⟨0x105c1500817,3,40,0x7fe20ae1f3fdfba0882188c30103fd7bc28bc01bfdeb720cd3fefb74090c903f4bed7e5088280e8ba1794188410a83fb8f60888179418843fd0b03fc003febed8f30180d7fd108f179407df0480bfe18d1ef303fefff8db10a007e410a83fd89207df10a5⟩)))
private def s6_7 : Table :=
  (.node 0x1080100000f (.page ⟨0x10740d0109c,3,40,0x1bfaff1088007f0201ef208820884108801bfe0b2108610a8100f013fdfb2060883188c383fdfc1108710b83fff823fe0b120cd3fdeb740908410c64080834080840bf38080807ffff901c080ff7fb7f802c0c88801bfaff107e81f26fb⟩)
    (.node 0x10900d00c3a (.page ⟨0x1080110008b,3,40,0x188c01bfd7d40180808f01c086f37c08c13fffdf0206e67e024080813c040fe83fffe40ff3ffffb97f80f12fff088708881ef33fb8fe47c220cd3f96f318c00887088827b4188c7f97f718c0108f1ef308c1188c01bf97ed688f⟩)
    (.page ⟨0x10901900c33,2,40,0x1c40d00f82ff7f9444a03f5112c3fdbed190a0fff9ff8894190e3fdbed190a3ffb9f11c80e700fff88c090832039c1ffe7681ac03881a01c19fff7f4184110240500c1c21fadffcfb37ff7cb1291⟩)))
private def s6_8 : Table :=
  (.node 0x10bc0b01078 (.page ⟨0x10940d0303c,2,39,0x44aa284290807fefff489407e8121014e01c40901c1847fbfb8a2550ffff8489dc87e284210b0e700e0847ffffc32028060c2077e9ffdf9dc30a757ff7fffaf9ffc7683ff6fea2212e47039c05ff73b044a0feeffd⟩)
    (.node 0x10c40c01074 (.page ⟨0x10bc0c0002b,2,40,0x1853a4ffb7d91a540e20480f041087de121014e01c40901c10613fdbec87df8a10e47efffe92640738061084781842108320382107f4fffbee8fff711c8b90807830bff3d4912aa258⟩)
    (.page ⟨0x10c40d00417,3,40,0x607fa08a03fd7e207df10a53fedfe08be11c006c03fefc609d91f018080864088b803ebbfe7d60dbff7cd08c1048097fe7fdfd108c13ffbe303fc0407dc4080c10180908c0bedffe5de11dc06b003bfc9b436ce07ff99ed47c208c1188c3f9ff1589807⟩)))
private def s6_9 : Table :=
  (.node 0x10d80501078 (.page ⟨0x10d40700c2d,2,40,0x1e0893f8f987ff91b887cb07060c21084c7824203fc1ffffa83ec3fe9fa4fa491de2fffbc7c8ef0ffff2161ffb7f5033fe9708623e6428fee239172100fc2ff7f931f7e8955ff9ff83efd12a8fff9ff421f7e3e4cfc⟩)
    (.node 0x10e4070045c (.page ⟨0x10d8070002d,3,40,0x7b0703fd7e218844087fc01c080844088a81007eebfe7eb03bff6df20cd03febf98e947c208c1188c03ffd7f407df10a57fa7db3fe310a007e410a87f97f73fe307df08c1188c3fe7ed0280808f7ffff107e410a801bfd7d410a04080873fefe810a04097fe⟩)
    (.page ⟨0x10e40700c3c,3,40,0x4081f803e4bfed8909f808c0808003c0888001c080803f9fe8589802c080f04086f20180808601fff98801ffbfe8088801c0b8903ffff02001bffef401c0808440888803e5ffc8a2309e01ffcfda309e05fffffa03bfcfe4309e3ff88401ffafe405c0b89840a0bc3fdfc4188410a83fd7d4188401ffe7fa02109e⟩)))
private def s6_10 : Table :=
  (.node 0x10f80e03496 (.page ⟨0x10ec070002d,3,40,0x47c220cd04ffefb307e5bff99a188c01ffd7e310a007e401ffe7f410a0188c05ffd7ce10a007e410a803c0808202bfefd8068080bc02fff7de188c7fe8924087c640808238088007f03fffe4300840808003f4bf8fd301c0d08003bff7e228ac3ff8903fdfc44080800280988510a8⟩)
    (.node 0x1114060106c (.page ⟨0x10f81400087,3,40,0x10a501c087bc03e6bfa0d147c210a510a80aff979118c0108f1ef320cd04ff97d318c0088708882f9810a87f97f718c0108f1ef320cd06bffffa3fe0b110a510a801fffda80be4ffca970ea210ffe9de4080be3fffc80380c0b80180808005c080800bf0bfdeda0680808008c1188c⟩)
    (.page ⟨0x11140900447,3,39,0x1be3bff0e1188c0bbfd7d410a007808080188c0880808003f9bfaff7108f179407df03e7ffb88a18c02f8210a506ffa9953fe307df08c107e40affa7b918c0088726fb08c104ffafdf18c008871f9c10a007e47fa89f18c027a307df08c105bfff8011dc⟩)))
private def s6_11 : Table :=
  (.node 0x11480e00c33 (.page ⟨0x1138060002e,2,40,0xff87f5ff409bbfcbff43111423be413084f7f25222ffe13f0a10fef8fff27d25227e43febeeafcf11280fd47fb15e06f9c22586ffdcac11280fd444b01affbbee090c067ba321c4ffbc8e890c2f3444a03f5112c07fe852cbcd1128321c57ffcac05084f5a7ff15b2258⟩)
    (.node 0x11581f01865 (.page ⟨0x11481400027,3,40,0x15c411dc08ffa89f58983fe7aa08c101bfe0be1ec2018080fa07e43ff0d908c107e403f8bfc89237a003faffe0a427a006b008ffa1ef40a0cf1ef320cd01bfc8b20180a7a010a83fe0b110a502c08fc803fcbfd8c007df10a501bfeeef40908403e6ffe98110a010ffaffd47c208c1188c⟩)
    (.page ⟨0x11600c00887,3,39,0x1f9c18847ff89c018090dc3feeab018080fa3ff8bd08c107e402c08fb903f5ffb0d4088708881ef304bfd98526fb03e5bfc0d213c0808006c080b058983fe7aa20cd02bfefd210a802bffea64081f803fbbfd7b50180808f01c086f340908403efc088fb06b00487ffba8204bff7f908871f9c07df10a5⟩)))
private def s6_12 : Table :=
  (.node 0x11880801549 (.page ⟨0x1178010000f,3,39,0x180929007e402808dd04081f803f3bfe8d303c080800280808f7ffff101c080804080874080883ffff20180809e3fffe140889f088007f003faff9f954090c0108f1ef308c1188c01bfc8b21ec2018080fa188c3fe0b108c107fcbfb7e558983fe7aa20cd02bfefd210a801bff7d1018086d54081f8⟩)
    (.node 0x11981f01835 (.page ⟨0x11880900d31,3,40,0x27a009bfc8ee1ef301bfe8ff0180a7a03ff0d910a503e5808fec7ff79d04c086eb05fffffa06ffc9f007c0808c0ea24080f207fec080bf4087e608c1188c3fd7dc07df01bfff944088a007e410a83ff09940908c03fabf9fd31f882f9809f83fb8a8108f179410a0188c7fd6cd28ac3fe7fb⟩)
    (.page ⟨0x11a00600817,3,40,0xfd38088911680a082188c01bfc7b30280808f1ec201ffe1b61ec2188c05ffe7ee188c0effe8f4188c3fe0b103fbffd8a608882f98028088f87ffff07fe7f210a503faffe7be02ffffff0180808f07df01bfff9403d48098ca2e80888013e2bfd8f3188401bfd7db309e0280808f01ffcfda309e05fffffa0fbfe08207df10a5⟩)))
private def s6_13 : Table :=
  (.node 0x12180e0285a (.page ⟨0x11d43a0048e,3,40,0x108f1ef303efbfe8ef309e0bfdbff0920491ffe08013fcffefc50888179410a0188c03ffd7d4188403fcbfc99e04c080800888179403fbbfe1830885c08fab40b0a501bfe7db10a57ffd8303e5c08ae803f0ffbe9719f815c424ffd8dd2f9809f801bfdec428ac3fe7fb4087ec09f87ff09407e4408dcc03e5bff9fb⟩)
    (.node 0x1250060103c (.page ⟨0x121820010d8,3,40,0x10a57ffd8303f4bfd0b3399001ffd0e0309e06b007ffd8d228ac3fe0b108c102c097ac03fabfd8b407df20cd02bfefd210a80380809e0ffabfbfa9179410a0188c01bfc8b201809fbc07e410a83fe8f207e402c08fc803f5fff0f71487808fea0380809e03f9fff7f102ffefe507e410a802bffea64081f803f0bfdeb7⟩)
    (.page ⟨0x12500a01c3c,3,40,0x4088dd08c107e403e8bfd89a0ea221fc0effcfe226a609f803f0bfdfc410a013ffaffd3fe303ffffd89d27a307df10a54087f9028080c701bfe7db08c107e403fcc087ad028080c73fcfea40b7c002bffea64081f803f9bfb8970888179418840483fff19810a503fec087c13fde8c40a99e3ff0d603fdffd89a⟩)))
private def s6_14 : Table :=
  (.node 0x129c2f01c78 (.page ⟨0x12700900447,3,40,0x309e1892c086ae01fff1d703febff6a311dc3fde8c409192188c3fe8f207e402808dd04081f803fcffe7d6188c3fe8f207e402808dd003fcbfe8d411dc3fde8c409192188c3fe8f207e402808dd04081f803fbffe6dc11dc3fde8c409192188c3fe8f207e402808dd003f3bff9bd01ffd0e0309e04ffffbd028080c7⟩)
    (.node 0x12c407000ac (.page ⟨0x12a0160002d,3,40,0x3fe8f207e402c08fc803fdbfe0a210a503f4bfeef320cd0489fff8b406b0018080fa3fe0b110a502c08fc803fcffffdf3ff0d603febff6a411dc3fde8c409192188c3fe8f207e402808dd04081f803fcffffe53fe0b110a503f7bfd89a309e07ffdf824088dd10a503e7ffe7bd10a013ffefe028ac03fbffd7d510a0188c⟩)
    (.page ⟨0x12c40900456,3,39,0x2ffefe5188c0380809e03edbfbfe817940ec0a8ec3fd7dc02c097b803fdc088cc3fef96188c3fe0b108c14095b003fbfff0ed09f802ffefe5188c7fddd5409084018090cd4081f803fbffe5dd11dc3fde8c409192188c3fe8f207e402808dd04081f803e2bfe8f3188c12c080800484bfbfe11794188402c088c0⟩)))
private def s6_15 : Table :=
  (.node 0x1328070002d (.page ⟨0x12e00600853,3,40,0x7ffea2028081fc03fbffe5fc018099863fe0b108c103f6808fcd06c080b002ffefe5188c02bffea64081f803f8bffe840480ffd9b110a0188c03c0808103fcbfbfdf3fc01084ffefba0480808080048080808003e7fff99b188c0496bfffa003febffee101fff1d703ffc08fa93ff0d603f0fff8a303f9bfaffd47c208c1188c0491fff78d02c080cf4087a23fe0b110a5⟩)
    (.node 0x13640200107 (.page ⟨0x13280700855,3,40,0x4081f803fcffffe27ffea203ff8081de02bffea64081f803f9fff7f102ffefe5188c02bffea64081f807fbffe7dc7ffffa188c0bffffff883fe0b103ffc09fcf3fe0b103f180808008c1108087df03fdc088bd3fcfea018097f110a503fe8087c101c087b13fe0b102c09fed03fbbff8ad01c087b13fe0b110a502c08fc803fbffe8d84087ec01c08fbc03feffd8b21884⟩)
    (.page ⟨0x1364070002d,3,40,0x3fe0b110a503fec0888c01bfe7db10a513feffe7fc0380a7c403fcbfff80018080fa3fe0b103f7c09ed1088080fe3fe0b108c107fcbfd7ed0680bfa027febfefba048080808003fec090c73fe0b103ffc09fb73fe0b103ffc09fe73fe0b1048080908703ff8088c67fe7d310a503fec087c4018087aa3fe0b110a503feffd7ee40b7c00380809e03f2fff8ae078080bb02ffdfc528ac⟩)))
private def s6_16 : Table :=
  (.node 0x1448060106c (.page ⟨0x13dc0600853,3,39,0x10a503ffc08f9e3fe0b110a503ffc08faa3fe0b110a503ffffefe710a507f0fff8940ff4ffdf871880b8fe03ffffa713feffefb3048080808003fec091a70480808080048080808003ffffff883fe0b103ffc09fcf048080808007d7ffd0d727c0a8803fef96188c3fe8f207e403fffff09a10a503ffffefdb10a503ffc08eee3fe0b110a503ffc08faa3fe0b110a5⟩)
    (.node 0x1544010000f (.page ⟨0x144c0600817,3,40,0x33e4bfd4c73c99808aec048080808003ffc0a0af03ffbfc7e040b7c003ffffffe83fe0b10bffc09fc83ff0d603fdffe7fc0180808f048180888f10a503f4c08f900c8bbfe09b10a503febff8943fefe80380a7c403e8bfc8b236ce0891bfb1cb108f179418842483fff0a10480808080048080808003ffc0a0c703ffffffa03fe0b103ffc09fcf3fe0b107ffbff78428ac3ff0d603fffff09a10a5⟩)
    (.page ⟨0x1544070002d,3,40,0x17fd808fab288afff0db348b80879d5c83c090e904808080802080bfefd7048080808037e6c088b8118080800486ffefeb02bffefb1ff08081851083c097ac4c89c080db0881ffdfd80481808f800bfec091a70480808080048080808004808080800880808080048080808007e6bff79f04808080803099ffe8d210a53c80fffec3018090cd07febfdeaf20cd07fdc081dd03ffffa707f9ffd8ad50848087ee10a503ffffefdb10a513ffbff88e188c⟩)))
private def s6_17 : Table :=
  (.node 0x40801c0400ca8 (.page ⟨0x182004008d4,2,40,0xfc1f3089e0508423f33ffffe8ffe7ffbdd5c284210b8610a4f03ffbffdeeee0c2148e91084210955feffff0842101ffbffcedf24230852103fe0fffa540ff071ffffffffc33ff7ff7ffa4b63f08908c213e507811211842fdb8e0843ffc843fffdb6e44210842177ffffffffff7dc484afebff9ffdf72⟩)
    (.node 0x40a014010002a (.page ⟨0x40801c050000b,2,40,0xc1845fffffffd40c1febff3ff6fb31f7e4a449094210868cfff7d30e207c108c851ffbf763e0847f60cffffbe1c1c21ffbffdf710c210a45908c2178c030843901c104842108428ff6ffbffbf9f929f70f9844ec2⟩)
    (.page ⟨0x40a0140200452,3,40,0x18090ae03fcffd7e301c087ef08c13fffdf0207de10a00e3ff0930ff040809c40808003fdffdfaf0e08bf07c810b83fefb710a8018080a507feffefb34080c103ffbff6fb07c810b80180809503ffbfefef02408ffe0e04808080831febfebfe0b92083fffffff240908410a80180809f0607fffff7b5⟩)))
private def s6_18 : Table :=
  (.node 0x40e0240500c13 (.page ⟨0x40c028050001a,3,40,0x3fffe107de4080c1088007f040809c03febfdfbd08bf07c801c090bc07feffefb3018090cd03feffe6ef07c804818090ca04808080831fdbfbffd8e94087e60882188c3fd7fc1f17e501bfef8e4090840c808088f84080820180888c03fdfff7e401c0808440889813ffffff841fe3fbffd8b840808801c087f208be07c810a810⟩)
    (.node 0x41001c0200005 (.page ⟨0x40e0240800c23,3,40,0x3ffff803febfe7d507e404808087fc018086d54081f803ffbff7b74088a804808080a104808080841fcffbffe7e41480fff7bf08c10881bffefb04808080fe1fe3fcfff09018843ff7e4089c0ff03fd89b17e5018080903feefe40908440808240908c0bfcbfd8b410a03fefe810a04097fe7fdfd408be4087c6018090ae1f03fcffd7c410a0⟩)
    (.page ⟨0x41001c020000d,3,40,0x7febfffff0180808f07fefffff10180808f1080c080801fdffd80a0a902fff7c910a802bffea64081f807f9ffeef905c0908f1bfeffffdb018080a51fe3febfe0ab4088a007e403ffc088ba3ffffe01c0888e03fdffdfb64088a007e410a83ff09940908c03feffefb30fffbff8bb17f0103fe7e1188c3fefdb380ff03ffca403c03008⟩)))
private def s6_19 : Table :=
  (.node 0x4170300501058 (.page ⟨0x4130380900c32,3,40,0x4090844080c140908c03febfdfaf4090840fffbff8bb3fffe1188c3ff093088007f040809c40808003fdffdfb540908404808087fc018086d54081f803ffbff7b70480c088c904808080841fcff9ffbfdb2f9801bfe8bc28ac3fe7fb3fefe80380a7c42087fbffd8eb4087e63ff8a901c086f34090841ff7fbbfd0ee01c097d428ac7fd7e301c086f31ffffe80899e⟩)
    (.node 0x41a038080144a (.page ⟨0x417034010000e,3,39,0x188403808fc003fcfff8f803ffbfefdc188c01ffff9c0c828080fc04808080800bffffff84088080808004808080841fabfabfe09602c0909f2bfebfe7ff0180808f01c086f34088a00bfec080ff188c0380809e0bfebfe7cf1fdffdbff88440808801bfff9440908413febff8e3188c03ffffd7dc0482c0a7c41fd7fabff8eb05c086974081f80bf9ffeff503ffefbe40908403ffc088ba3ffffe01c0888e⟩)
    (.page ⟨0x41a040010000e,3,40,0x40908c03feffe8cd07e44080c11fbbfe808fea0380809e27fcbff7fd1480bfdfc51fc481c097f507ffffffc014808080c0018090cd0bfbffeff102ffff820bffc080c23ffffe018090ae03feffefd203ffc080913fffef018090cd07feffefb303ffffff84018090cd03ffffffef0e1fdffbffd8b428ac02bfded620cd3fffdf1480bff09340908c03ffbff0f21fd7fb8087f705c086974081f81fe3ffffffff1c80808080⟩)))
private def s6_20 : Table :=
  (.node 0x4320200701449 (.page ⟨0x4200380900c13,3,40,0x18840481808fbc01c080841fbffdbfe8d4188c0380809e409bfcffefb610a802bffea620a7febfe1ab4090847ff3febff8a31fefffc090a30c83c088801ff3fabfbfe804828097e3148380a7be1fb3ffbff7fb44808080f71feffbbfc7ed04818097d428ac7fd7e301c086f31fd3fc8099b405c086974081f820b3fbffd7bb0480c0808f01c090b04087bf0c80808080208080808080018090cd3ffffeffe7cf07e41fdffbbfd0c601c0c0803fe7fb⟩)
    (.node 0x43a024010000e (.page ⟨0x4320240700c31,3,39,0x4808080801fc3fcffe7d6188c0380809e1f93f9ffed8a01bfe8bc6080c090a611dc7fef9e4080fe07e43fffc0909a0880ffdde40880c091f40881808dd01fdbfaffc2de0280b89803feffdfbc28ac7fd7e301c086f3088280a1c203fcffe7dd0882c097ac03febfe0ad4090841fdffbc080be03ffefbe409084018090cd1fdbfabff7f902ffefe520c08280988040809c40808003febfefb91ff081c090c62083fcffe7dd⟩)
    (.page ⟨0x43a028010000e,3,40,0x2f9801c090e802ffeeda018090cd209ffefff0af1ff480c088c10bffbff7bf044080bd1fdffdbfe7c920848080a0bc0c83c0888003fcffe7dd038098aa0bfebfefb3018090cd1ff480c080800bfebfefb310018090bd3ffffeffe7cf07e4401fbc8180908d1fe7feffefb340808088b803ffbfe7c44090840480808080148080808004808087fc04818080841fb480c088c617ffffff8404808080fc07ffbfff8803fcfff8f803ffc087e80884808098⟩)))
private def s6_21 : Table :=
  (.node 0x4670180400c38 (.page ⟨0x44503804008c4,3,39,0x7e43fbbfec090ab0380809e02e093fbbfd7b90180808f1febfdc0a0a905c086974081f83ea7fbffe68801bff9b708c101c29c818087b71fe7fcffe8820180808f01c086f3209880c090fc1fdffdbff8a23fefe80380a7c42083fcffef8009f80c80c087e27ffea21080bff1b65ff480c088c10880c0878e03febfe0ad4090844080c13fffffbfffbf3fdffcffe8ba0180808f01c086f31ffffc80909201bfe8bc4090a701fff6db409084⟩)
    (.page ⟨0x46705c010000b,3,39,0x208080808080019fe3fe8088c60cc09c81fff7ba0e80808080808020808080808020808080808002fff081c090c60ca08ffebfefba5fe3fbffd0ae12c0848180c080208c81bfe7f57ffc8080988509a09081bfefd8208080808080058080808080800b9ffc81808fcf068083fefff0b120808080808001dff3febff8a33deffefffe9f018080fa188c3fe8f202e29c80ffffe207e45feffec090a82080808080801fcbffffe893188c01c0c481bfefb91feffec090a81081bfefd83fabfbc087bc028080c70ffe8080b7038087f102bffea64081f8⟩))
private def layer6 : Table := (.node 0x1138030049a (.node 0x105007000a5 (.node 0x47b0749e (.node 0x4470022d s6_0 s6_1) (.node 0x50b03067 s6_2 (.node 0x57f01cb9 s6_3 s6_4))) (.node 0x10940d0061c (.node 0x10580400cb8 s6_5 (.node 0x10740a0145a s6_6 s6_7)) (.node 0x10d4070084d s6_8 (.node 0x10ec0200107 s6_9 s6_10)))) (.node 0x13d807000a9 (.node 0x11d00e0202e (.node 0x11740e02466 s6_11 s6_12) (.node 0x127007014c9 s6_13 (.node 0x12dc0d0041e s6_14 s6_15))) (.node 0x4120400701451 (.node 0x181c3400c39 s6_16 (.node 0x40c0280400854 s6_17 s6_18)) (.node 0x41f01c0300891 s6_19 (.node 0x4440380d0202a s6_20 s6_21)))))
private def s7_0 : Table :=
  (.node 0x15e4df (.page ⟨0x1001af,2,39,0x22d02420eec0f59c0fa832d0572879efe4840358f4fade1780c301ed03c81efda9774fa39d81773812902d2107ee82ccfe9a42a2dff02147560fa0280a76c169980b9280e75812f225fcae511de0e70⟩)
    (.node 0x18616f (.page ⟨0x15f47f,2,40,0x242048407fc0f7c2420484090812102420bfe2a1e403fbe490812107d3c4840908121045201842058e092cf094ef11420f75d0674f228b97db7e9210242048409082210442048415ca267c⟩)
    (.page ⟨0x18656f,2,40,0x1103c1081de44bf83aa07d00f081efc5080e910c207ef0538061064070420bfef27024397bc7934526d8609fd8f781f6e48409081210242049e07cc0ef0242048409081210⟩)))
private def s7_1 : Table :=
  (.node 0x415050b7 (.page ⟨0x41402267,2,38,0xff94426887032bc43c8120285c308061014301841901c0304e681e40500f081efc3ff08d2a86100c203fe1fca4b03cc0d3887f842a900e207c207ff8a30⟩)
    (.node 0x41a058fc (.page ⟨0x416000ad,2,36,0x24fc284290b8610852039ff4fe7f1165fe3cc0f38b20ac403082207f8490b8a180c20f80607fc05aa3a0281e507f843e503e10ff814e01841901c030⟩)
    (.page ⟨0x41c054b7,2,40,0x1ff843a4570e0610640500c03017f3bde117c0678c2283be0308f516d97fc0e2068070820fd41e644bf983be07df8ed164090a1a98450fc640501408fd6fb4⟩)))
private def s7_2 : Table :=
  (.node 0x42400d3b (.page ⟨0x420014db,2,40,0x1c1b0481201787b40e206807080c07ec07038e1901ff548c033c6117c0f3034e21f403f0aa900e20680a0285c38822028603881a0180603bc897f0f14⟩)
    (.node 0x4250387d (.page ⟨0x42400e0b,2,40,0x22107c604fc090812542ca01c40b6a07f80e20680a0417b83838447df1c98690b8fd80c43c95cfc892171c17dc0612c0f99242e48607f92a110ffe10df2cc0a2f⟩)
    (.page ⟨0x42503d6d,3,40,0x19f00880169009f207fe12c40380780de40380602002b0038070107dd7ae5080608e09f037827e022c9e0380601c0402b00380404003bde1b4117fffef37a040a03fdebe508c⟩)))
private def s7_3 : Table :=
  (.node 0x43501e6d (.page ⟨0x4340006f,2,39,0x28407ff12541f7e2e44b6a07f80e20883e97ed033ff854840388419080710b07ffc921724303fc8fa91f81f4c3881fc108f9110fc3e103ea0710340501ff03dc87e⟩)
    (.node 0x4390387e (.page ⟨0x4350306f,2,40,0x22100ca120e207f0423ff892a2e130c221fe03881fe11cbe2fe71b88a10b8ffc142143ff469483082208807bf0e207f8474886100fa81841104407fc0e707e77ca0b9fe2210⟩)
    (.page ⟨0x43a0048b,2,36,0x36a01c4056a07103405034b01c40f00c1f4bfe68841108131080bfbf0690897d53f97f44cfe5e2c4ad9fcdf201be3e1b4b81c405eaa28f0d3a1f848f⟩)))
private def s7_4 : Table :=
  (.node 0x449008d7 (.page ⟨0x43c01c7d,3,38,0xdcc7ddb8e7e879203e7fe08fe15c411dc3e87f401bef008f208fe27a006b001bdbf8503c004c0288030804bf8208007b008d007b028810cf203c01fcd1f06b002813cdfb10281b0822880508c2ff8088807f2⟩)
    (.node 0x44b0d055 (.page ⟨0x449010fc,3,40,0x80c88038040f0082fe81e0190800ff207e92527c92807df0888032516ec07df05f10ab47db0fe10800448801f847e0c8203e047a07e088037d50a108517940a7e06d7⟩)
    (.page ⟨0x44c00853,2,39,0x610faf7037221e40d4faf0186076d2a990f20c8d47383bbdac8859f70984201bffe485df9e0fbf44aa89605fc6fb80fed3ef5f3ff897f067a807f3c5e82e42819ff81fff281ffe3c4281ffbc442239⟩)))
private def s7_5 : Table :=
  (.node 0x45e09077 (.page ⟨0x456004cf,3,39,0x111080308001c6c33fa8b51080088050801f7bfda901cbc01fef1101f89b3bc6e77e0881120f8e7e01b6fe50e3608007fd018ff22426d711b501fef7a137bf0dc103c016f90cea03c0049f03c01895⟩)
    (.node 0x46204c74 (.page ⟨0x45e10466,2,39,0xa9080bff2c60bcd0f1c23bc0ff78a5c3087d7b81b910f206a7c3c837730f20fa55d8cd724bff8440b7c90fc1bfe43a420c8409083a180e20585fcbe687e7ff085f24aac9f0feec3f0790⟩)
    (.page ⟨0x463000af,2,40,0x22ffdb12171e2171623017e739515ffe090c12f225fc19ea01fe2ded139ff231117fe486030c0eda44b4ffd03ec62d94079a1f8f484037fc901de09c879d0907fe3cfd964624a44fce0e707f71b8921714f98⟩)))
private def s7_6 : Table :=
  (.node 0x4740ec3c (.page ⟨0x46b12c65,2,40,0xb9dfc484a15fab946438fe63b144204840f8b921825e44bf833c443f7769399233222104167d8261080790b0677da25536b61f6ebd98b1081690e0fd0c07fe0e7f60ffc4df6a887d79a0fbf44aaeee2dd1ffc7⟩)
    (.node 0x48202c69 (.page ⟨0x476001ad,2,40,0xb6b07d05c701f41f5d7e07e420eafedd0c275960709e89be48899ff81f7e189921081affcaf10812170f2103720cfe036e3f08b409fedffd6520485d17d12fe16a83efc9488fd427f01ff7f5d12185e68c8509fc0e70⟩)
    (.page ⟨0x48204129,2,39,0x32fbd9c3e15a517e7dc7d333a863e8127ca327c1d3be0ca525ca41f403fa7f78772189b393b209054f7840affc1298a3af3a58e4a4203c5eebce507b20bbc5954bf9f7bc7c694057c603e80f59c07d0⟩)))
private def s7_7 : Table :=
  (.node 0x49117c36 (.page ⟨0x48b01698,2,40,0x137590e4c2403084202e466fcdfd240efada28c5ee0485c90c2f341f7e8955143ea88a3b7fce1f88403c84057ca21f7de6ddf47383ffce745e9d3524ff14220746129380f90812104d754⟩)
    (.node 0x49606d31 (.page ⟨0x4911fca6,2,40,0x412ff9121825e44bf9109a2551df08a11fdf6a2486097912fe16a889407ea13f81ce0fee2f0242e486097912fe16a83efd12a93f87fa73c12f27d24fef67c0cffa35b41e41ffa37f3d7433e787e⟩)
    (.page ⟨0x497038fc,2,39,0xe203be03883f9ee7d948121724308fc05aa22501fa84fe07383fd09fd79a3ff0b5090c2f3444a03f509fc0e707f793c12180c21084179a061fe0e707fa9c8be9217ff0df9f4923bc7cf5eb2b17f12f225fcfefeff⟩)))
private def s7_8 : Table :=
  (.node 0x4ad015da (.page ⟨0x4a202cc9,2,40,0x22501fa84fe07383fd0a4179a3ff4b7c97912fe4426895477c2302d61fde5e8486097912fe0cf501fe98951dbff6a8bfc97e5093ff433c4262e460ee521066efc450708403884039ffdb7e87f4cf3c3a4201c40d6c07102c3b8⟩)
    (.node 0x4b700d3b (.page ⟨0x4ad0187e,3,40,0x7e409f806b03fb9b8088827b407e410a83fbec827b411dc06b03fcaaa0ea23fe7ed018088f2309e3fbef710fa08fe108305c10ae406f801843d84b61b8001cfe1458027a33fbbd62ed008f208fe2dd03fb8b5088808f208fe⟩)
    (.page ⟨0x4b70155b,3,40,0x8089d3ea7db43bb208f24f1108f0aaa08fe15c4188c3f97d318c021ff05a410a007e409f806b03ea6bd63ca358003c006ea08fe03ec03c03da5bd23e001c7814580108f018081ba08f208fe27a006b03fcaae0ea2⟩)))
private def s7_9 : Table :=
  (.node 0x4c309077 (.page ⟨0x4be02c69,2,39,0xe01dde08a0614f7b8cfe15ca0b5827f0fec69d6520485c90c2f341f7e4a447ea22587f37f8b290242e486179a0fbf25223f5112c3f9bfc594812172430bcd07df92911fa88961f7b52e5efee8⟩)
    (.node 0x4ce02537 (.page ⟨0x4c40282e,3,40,0x88808f208fe27a03fcfaa08fe15c411dc06b03fc0bc08f208fe27a03fc0e40888179410a007e410a83df3aa2fe40184dc25803ff1f608f21ec2188c3faac12df310a07fe1be309e3cc59102d1f036c8bb03d08004c080508078f5⟩)
    (.page ⟨0x4cf00c3b,2,40,0x12f225fcae51ff8cecfa49ff86fc79491280fd427f039c1fea6e479491280fd427f0ff5fd23ca489403ff63940fe50a65bee5d9fc2b947fb94a12f225fcae511de0e707fa14812f225fc2d5112823bc1ce0f9c65a65292⟩)))
private def s7_10 : Table :=
  (.node 0x4e1014db (.page ⟨0x4da0c9e5,2,40,0x1f7e4a447ea22587fa7d912fe44262e4590e228feff5425e44bf95ca23bc1ce0fef2b024304bc897f2b946438fe6fb36520485c90c2f3464284fe1fdfeac486097912fe0cf507fa73a12f20e23e1ce0f9df96⟩)
    (.node 0x4f002477 (.page ⟨0x4e10206f,2,37,0x7e7889407ea22587fa7d912fe5728c871fea6e4fa4990e17f4e7f44b40d3c45109a21c0caf17de9af92d027ff41d31c0d2be0cff40fef3ef070352100cfb017ff484090c2f341f7e4a447ea22587f793c1218⟩)
    (.page ⟨0x4f5004cf,3,39,0x8f208fe15c411dc06b03fc0c008f208fe15c411dc06b07ff9c93fbfa7088808f208fe27a03fbee8088808f208fe27a03fcfa608fe27a006b03fc9b208fe27a006b03fc9b208fe27a006b03fc9be08fe15c411dc⟩)))
private def s7_11 : Table :=
  (.node 0x50502703 (.page ⟨0x4ff00123,2,39,0xcfe0359c07383fbd9d090c2f341f7e4a447ea3fd4b4090c2f341f7e4a447ea3fdcae8f2922501fa84fe07383fd4dc8f2922501fa84fe07383fd4dc8f2922501fa84fe07383ff0ded79ea282d7114⟩)
    (.node 0x5160185f (.page ⟨0x506000af,3,40,0x15c4188c7fc99308fe27a03fb1b00df7088839903fcfb208fe15c411dc3fc6e4399006b03fc0c0399006b03fc9be08fe15c411dc03bdf4e72080019bf7084c983db2a0080281b8084c983fc3da0888179410a007e410a8⟩)
    (.page ⟨0x51601cdd,2,40,0x90c2f3444a03f5112c3fbc9e090c2f3444a03f5112c3fbbbf117d12fe7fedda23f057288ef07383fd0a411f82b94477839c1fe85208fc15ca23bc1ce0fe57100ff5a35b41e41ffa3fd7c4897f2b946438ff5372⟩)))
private def s7_12 : Table :=
  (.node 0x5330155b (.page ⟨0x51f0185f,3,39,0x188409f806b03fc8d208fe15c43fd8b4399006b001bfc9ab08fe27a03fe08307df10a53fd89a08fe27a03fc0c847c801bfc7a208fe27a03fc8e027b401bfa7fe7f8c9901b88c3d8c9b0397a03a91a101ec9003fe2ff23adfa904b0c0048ef608fe⟩)
    (.node 0x53b02477 (.page ⟨0x5340018f,2,38,0x486179a321444b0fefe9825e44bf95ca23bc7fa77812f225fcae511de3fd3b7097912fe0cf501ce0ff429025e44bf833d407383f74fdc3087c32bc510faf347ff3ba12fe5728c871fea6e44bf95ca321c⟩)
    (.page ⟨0x53c008d7,3,39,0x3fcfe208fe15c411dc3fb0fc4bc201ffdca215c43feabc15c402bfe2ae04fecfa601bea5eb0182aab8208f24f1108f1794388bd9288c0280f005eba47e3efbd338800fd030188001bed49643fb4880108f17943fd895108f179407df10a5⟩)))
private def s7_13 : Table :=
  (.node 0x56902cc5 (.page ⟨0x55d00dab,3,40,0x25803f9c97208028801080408fe73ed7d60188bb108f1794408ee011dc3fbea0088808f208fe3ff7c21ec211dc06b03fefa809f83fc6e017943ff1ae08fe15c411dc3fcfe208fe15c411dc3fcfe208fe15c411dc3fcfe208fe15c4⟩)
    (.node 0x5a201c7d (.page ⟨0x56908585,3,40,0x309e06b03e98d841affa08fe15c44091c006b03fc0c0399006b03fc0c0399006b03f8ac614810bf840bfb33feca17fe4a101c0c09806b03fc9b2309e3fcfe2309e3fcfe2309e7fcfe2309e3fcfe2309e7fffc106bfffff0afef0b3408007f8083ec5e7⟩)
    (.page ⟨0x5a601493,3,39,0x3fbb8001818ce37eb3e00dc0eec7168091b94ca03fb3e0083fffa0040180a8c727a03fd8e027a03fe8e610a53fd7d6309e7fc6b039903fc6f0399002bfd4da04c083c74080800fbfd88d084c983fbbdd108f17943d88d442e78108fe27a03fb9a8108f1794⟩)))
private def s7_14 : Table :=
  (.node 0x10140200383 (.page ⟨0x10080100087,2,40,0xff847ffdfc0610640901ffbffdff70c211e403e807060843d9bba7fb8ceebffec6c34eb8317187ff7ffbdd87383fff8e03083a0183083ffffff4288a1f8c80f08⟩)
    (.node 0x101803008d3 (.page ⟨0x101402004d3,3,40,0x382818040418201006f0403c041003e003807c043ff7d404900380601008083ffff82010100403febfe4f207c805f903e01e010106bf02817ff7c5⟩)
    (.page ⟨0x10180300a1b,1,39,0x237fc8c91f84926536da748743897ff3a53a1c49ba1c49bc9a497ee87f7f4af3ffdd2eef4⟩)))
private def s7_15 : Table :=
  (.node 0x101c03004d9 (.page ⟨0x10180500857,2,40,0x1f0420c03e807901f0427ffd1e183bd183a307467ffd7f067c140501ff7ff77753f036a0782084bc0f82115221c40d00f083a60fc⟩)
    (.node 0x101c060145d (.page ⟨0x101c0300899,2,39,0x30d1c07102407c1087de18c3fd053807102409023fdf9c43f15201e407c20f9644b0ffcff10847e99a590f203f09ffb4661e40c1d2038⟩)
    (.page ⟨0x1020010000b,2,40,0x3c1c15c1ca3e4f07045bf22038607bc13019e0fc206900e208806107fedbb262780fb80fc73806110fff9f543881f082520fff7f80e20780604⟩)))
private def s7_16 : Table :=
  (.node 0x1024010008f (.page ⟨0x10200501301,2,39,0x160304203814083fe7fecf201c40fc207bf0ffc108f7371f8a8483c80e0183fd9f483881a0183083e7dc2a4c3881203e107ca060ffd6b6⟩)
    (.node 0x10240501290 (.page ⟨0x102401000c7,2,40,0x7903e178abff7d404180f9c277267ff7498701c07f0641903e0840c0703403821033807103f08fff39c0d601c40d00e1047ffdbe0f0184098⟩)
    (.page ⟨0x10240600067,2,40,0xfc1fa429f0388187a1f842207be0e206807081ff060c851c071040f03f09fecf741c40f82107db98549871024078210fde0ff0⟩)))
private def s7_17 : Table :=
  (.node 0x1028040045d (.page ⟨0x10240800457,2,40,0x1207fff4241c40f838434f8790140304208fffbb50fc3081a24807e18bc2f0c083fe3febea82b51500ca028fc3c806910e207c1088df030⟩)
    (.node 0x102c010000b (.page ⟨0x1028040045e,2,40,0x1fefffef357fb90c0e530c3bd7fe1188911f1fd014e01e4070709fedee61f8fbf15241c40fc20fd33fb2ff7e3524fc2e6c7e5fc5fca87e0cf07f8472f8601845ffb72a4ee43e⟩)
    (.page ⟨0x102c0200013,2,40,0x12101fe0ff6a3c26033c1a0180603e7d11a860ffef9e24f07d51147fbfae92f11ee88961fefcee1f0428855ffff7e1c182144dfffdfc49e07f80c3e7ffd8b867c45070⟩)))
private def s7_18 : Table :=
  (.node 0x1030030089b (.page ⟨0x102c0900c07,2,40,0x20301fb09786108ff88a1f8e8060183ffec5037a0ff6ff791c92181613ee13019e0d0506a140fb624683fc83f7faff812523de44adcc2bcdb01c1301c07c⟩)
    (.node 0x10300901274 (.page ⟨0x103003008b3,2,40,0x7103f842a443082207e10fde0a700c20881e08411fedef0180603e7c7d89f8fffef66438ffd2f21fa889618ff769b0ffe10c2168503e807070a2567fed1d87d0⟩)
    (.page ⟨0x10300901457,2,40,0x93c0ff07fbd9b06114ffc1ff0617ff70a8efd206b80fc2ffffd20fdfffffa70c212865140d781f847fafff486d9683fbbd7490c323309f503f07eb9a590e207f85fdff2ebcd0fc⟩)))
private def s7_19 : Table :=
  (.node 0x10340c0049e (.page ⟨0x10340600c3b,2,40,0xffd2d622077926048dc90a8ed0451fedc3e184570993791403f091ffb7ae78d438812e3c905f9bfdbff03280fbf3c2a2fe4388120383c2f7fff890ff07fe1389291⟩)
    (.node 0x1038080107c (.page ⟨0x10340c00606,2,40,0x22350c112c3ff3bd830842fe7ff36986107fc2885512c060ffd7970ffc10a238707fffcaee8060183ffffe07fa7fb4af583f6050c07103e0e120a140e2078060bbd19298b31⟩)
    (.page ⟨0x1038080144b,2,40,0x45093e3fffbe11420ff3ff7bdc8610440901c1e11de4884972a3a0280ff817fd096090c2e347403f0afd435301c40901c0307f7fcbaf343ea01840fde3fdf871d00c030⟩)))
private def s7_20 : Table :=
  (.node 0x103c0b00843 (.page ⟨0x103c040002c,2,40,0x1feff6a2b503e8060c5fb03de0987fb7bfa6940e20480f084738ff5fda45a43efd7debff3b4c939b91690f3c7fe1388ab10e20481203ed1ffaf3e1fc111a8f782605fc3ff7a5c3f82258⟩)
    (.node 0x10400501159 (.page ⟨0x103c0b00c8a,2,40,0x19ff0e707fe7f90fd427f039c1ffe464c80e707ff9da06b00e2022f8507ffdfc071010fc280a03fcbfcdda2ca4090bbff3de51424202aea47f06bc451fddef8485c37df096c12107f791e867a99ff9⟩)
    (.page ⟨0x10400600c3b,3,40,0x3fe307df08c107e410a83ff4910380025e204087ef3fafdb27f907df10a57ff6a44080883ff0d2601e0207dd04c30380018003e40380601e0207f804b00380403e023fd7d207df08c1⟩)))
private def s7_21 : Table :=
  (.node 0x10480100203 (.page ⟨0x10400f00d2b,3,38,0x2bc384c300803f8ffafa3308010a53ffef03fb09909904ef0203ff7c710a83fb0f9081087028096ca10a0188c3fd8d207df08c12807bc7ffc8701808afd06b018084081b820101003f8ffc89e1ec2⟩)
    (.node 0x10480c000a7 (.page ⟨0x10480200103,3,40,0x1843fafad500fbf179410d018e03fd491239c3fd0811ec23011ac06b03fd1c004e4239c103fef9e07e410a83fd7da08d70604f303903008300407b00ff03fdbd71bbd4081823ffefe06b040809c0184⟩)
    (.page ⟨0x10480c00c83,3,40,0x47fffc2068b01843ffdf902dc1f651f03f7ffaf9b3e108f1ef3404098993fb7f33e27a307df17e37e3fb7cd108f17943fc89d01840c06f67e0c4f880184073fb79d108f179407df08c130⟩)))
private def s7_22 : Table :=
  (.node 0x105c010020f (.page ⟨0x104c0500492,3,39,0x3804020200407fabfafcd108f1ef310a507fcffd0f101c0979c3fe09408883fc03ff9943fc7ac27b4188c01843fc084279c18e03fd8901fbc3fc7fa4094da03e01c0307df108607b8484086f93fe0b110a53fefbf1886⟩)
    (.node 0x1060030049b (.page ⟨0x105c0200103,2,40,0xa10a4383f7bffe4f02ffef2e3fb8f743ff4c7dfa25544b0fe7ff116a500e20680a047fefdfb21c7fbfb98a109d328ef1ffbcb818421792203ef0c69683c80fc27fe7f93ffbf4c30862141f701f8a108d6c1c40d00e104⟩)
    (.page ⟨0x10600501098,3,40,0x4081f803f7bfd0ca3e27b63e7f97d618b02ff40de011dc06b07fb1ef108f179407df10a53fb8df0c01808fe73e37b63e3fe7bb3e408de711dc06b03fc9ba10a43e07df4086f307e410a83fe0b108c107e410a83fdf97⟩)))
private def s7_23 : Table :=
  (.node 0x10680a0044a (.page ⟨0x10640600857,3,40,0x7ffffb4087a23fe0b110a5408dcc02813ff7ae01c084ce01840402f70103f4ffa09b27fa309e06b001ffc281047feff4108f7feff90427a37fc7cd58983fb8a8108f27b4188c7fd5950180808f11d83ff0d210a007e410a83fd8d207df10a5⟩)
    (.node 0x106c0c00a41 (.page ⟨0x10680a0045e,3,40,0x8803fc3e01e37fa088008987fc7bc1ec23fe1c61ec23ff0d210a007e410a83fd8d207df08c107e402808dd03ffef603f6ffdb8740a0c701bfdfb93fe0940888179410a007e410a83fa984044c9c3ff2d0188c3fc0c030ab1099043ff7c8⟩)
    (.page ⟨0x106c0c02c61,2,40,0xe7147781a3fd7ed8d6d0790147e1e4191ab1ffbe34c871ff84e24a447ea3ff5e5d01de103f6bfea5ae2b4a06ff6bdc8b7fc07efecff02420284211c07f1823bc1ce0ffebdc0fe039c03fe7bf924201fdd02b470fee770⟩)))
private def s7_24 : Table :=
  (.node 0x10740400ad4 (.page ⟨0x10700901443,2,40,0x3ff04218421088610b5388a1f8c80e08411fff6201bd183f5bfcfe7a884b9a98bfde47a19ea63efd96887fd94a21b705ad7036e068fef234443ebcd07df8af20f3e1887ffb66080ef087fefdaa272⟩)
    (.node 0x10781b00a41 (.page ⟨0x107405008d3,3,40,0x7fc09f0180cbc706b003ffe1c310a501fff7b9018090b33fcfea409fb4188c3fd8d207df08c107e47ff7af04d80c02f40c0d9c03803ff0a5408d8003803ffff403f4fff0b802ffff840280809d1f07f93fc0c72fbc188c7ff0b840808008803ff7f0018080903fff84⟩)
    (.page ⟨0x107c0100083,3,40,0x27a33fd3c0258003e07f97b1208f24f1108f3feb9c5424ac03e02494038002bfafed18f836fc7fb08f2ea07fdad50e8b0180b9837fb4fa40a080088c3ff3a31ec211dc06b03fc9ba408f9410a0188c3fe58c1e03e002c094a002f40c⟩)))
private def s7_25 : Table :=
  (.node 0x108807000ad (.page ⟨0x10800e02457,3,40,0x3fe0b110a510a83fdb9f03c04088a804d803800da803803ff88d4085987c02843ffff403f4bfa8f602c0cf810401bfeedb11dc06b03ff9a83c7ffcb102fa01bffd8a03b63fcfe91ec2408eae03b63fef96188c3fe8f24095b001c080843ffefe02fa03f9bfb8b8⟩)
    (.node 0x108c1900222 (.page ⟨0x10880801064,3,40,0x2ffc3fc179c7fd8d80810877feffd27a37fd0d94ca001bfdff8084091d73feeb04092ca188c3fe0b108c103f5bfb3db0480a4ba3ffc02fff78c3fec9c03e015803feb9818e03fd49803c010a807d810a83fdfc606b102900fcc3fdcd403c0049f03c0⟩)
    (.page ⟨0x108c1e02a22,3,40,0x3fe0b108c107e410a801bff7944086944081f807f8ffb8a87fe8a940bfc208c107e410a87fb7b940888f189007e104c33001d0018040380404010f07cc088007f001bfe4e403c81807cc03f3bef7b3108334fd27a33fd8df⟩)))
private def s7_26 : Table :=
  (.node 0x109c0900c32 (.page ⟨0x109807008d5,3,40,0x3fecaf03c0109907e73ff78a188c3fd8ea07c708c107e414408db803f6bfb2d7108f179402bfafed388017f47fb08f24f10180808c7ff2ee58983fb8a8108f179407df08c1188c7fbd8317f403de3fefdd1ec211dc06b03fd9e4408f8a07e4⟩)
    (.node 0x10a00a0045e (.page ⟨0x109c0a01452,3,40,0xc3fcfdd1ec211dc06b03fd6a403c0408f8a07e410a83fe0b108c11807cc02c08ccd0702f4050703f0feabe33bf0208f358001c0aaff3fa0c12080048098b701ffd880188427a318c07faca10bf8188040a78840809808c73fe4b103c0⟩)
    (.page ⟨0x10a00a01452,3,40,0x1801c080a402c0aef503809ffa7fb8d21827a37e0f8a7e3febf340a3c106b0018080fa3fd59c0b9504f30bb210a801fffda84081f803efbea4af01c3be02ffeca03fc8a20bf80740abdf03bfecdc03bfefb027a307df04f203cf11158002fb7fd59503c0⟩)))
private def s7_27 : Table :=
  (.node 0x10a8180180d (.page ⟨0x10a42102c15,2,40,0x33fd09ff4fdd5e68384217fbf7c1ce02ff69fab0568d037d07fde5b481fae494179a221824f08961fed4621ff830856390f3cffc39635a81ff87dfbffbacd90a22587fe1388af30f3c3f51ffbefe3843b9b86fa7fff7f06fa1f7ffed2fa⟩)
    (.node 0x10b0060145b (.page ⟨0x10ac010008f,3,40,0x7df08c107e43fecbf038003edbff183208007fc0407bf8df46e90048083f7047fb7de20a50fdb10a508807fb7e720a50fdb0ea901fc06fe7e0402ffedd411dc06b07fe8ee188c3fe0b108c11207d210a87fec9b408af90180888c⟩)
    (.page ⟨0x10b007000ad,3,39,0x188407f60180808f4087a23fe0b110a5408dcc01c080844081f803eafff8f63fe0800e9001ffa1e4388003bfe88028800680888b40808707df17e37fe0b83ffe9601f807df17e37fb0914ca07fe48510883feff140808707df06813ff2a807df06814080f2188c⟩)))
private def s7_28 : Table :=
  (.node 0x10b80b0202c (.page ⟨0x10b40b0000b,3,40,0x253fdb213fd7f118843ff5e311dc3fe0cc07df10a53ff6ce188c3fe8f207e43fefbf4090844087f903ebffb8ff40ce933fb1ed01bfc78b34fd03e027a303bf9e9031fc028080bc04c087f53e108f1ef33fd0bc3080028097ba7fb9880810873ff903⟩)
    (.node 0x10c82102c49 (.page ⟨0x10b80b02816,3,39,0x7fffe84ca0038006ffd58003fc0280a4bb03803fbcc93ffafd60089b1f8810bc08c27ff6904091e47fe7d304f703ca07e407ebfef8bb02c0808001bfffe803c0e4af27f4068083f706bfe79e10a5408dcc03fabfca92309e06b003fbffaa9202c097ed01bfe8972ffc188402bfbfff⟩)
    (.page ⟨0x10c82b01a05,2,38,0xa109fb43efc9488fd447ff3fe8d2a07102407c1087de187fd0a700f203f09fefee22bcc3cf08301f683f4bf8ceea5e5fca8421082fffafe081423fd407ffdf710c210bf87dfa2551f6ffeefb21f0708ca94⟩)))
private def s7_29 : Table :=
  (.node 0x10e01201846 (.page ⟨0x10d41701c6d,3,40,0x2bfee982f9809f87fc0d8409dec408cd803cf1111cb3fcfea0ea2408dc303cf113ff8ac04f203cf1107d33fecff409084018090cd4081f803f9ffc0e101c097d408408e9f02800fdc3fcfea10a2083ffeea10a04080fe3ff6e301c09ed1028007f5bfc89a⟩)
    (.node 0x10f40900d33 (.page ⟨0x10e01a009c6,3,40,0x11dc403fde8c0fe04080f24080fe4095b001c080844081f807f9bfe09301c080803ff4e403c001c087dc4080803ffce401bf028140908403f58087b606bffc967e03804087dc05bffca0018402dc100f010407e7bfd09d1da80bffc8df10fa08fe05a410a007e4⟩)
    (.page ⟨0x10f40d0049e,3,40,0xc8093b6018080803ff08a0ff64094e403c07ffcc0239c03fbffeeb511dc06b001bff98f018001ffcfa91ec211dc06b03fc9ba409fb40180178c3fe8f2188c01fffda801804080f8018003f9fff6f11001ffeedb1011cc103fee9c4080f2104080ee1007fcc08f8d⟩)))
private def s7_30 : Table :=
  (.node 0x11181302026 (.page ⟨0x1108010008b,2,38,0x13086a340c218efd1de0e7014210be9ff84e24a447ea225817ffbcd0508521c1fe5fef2581ffffffff41ff70852971fff88405094f3017fdec5030863d70c11cd09fef53828433d806048435aa061087f03fcfffdfbe424210a4c81ffef9d321c17ff6af450863992061087e84⟩)
    (.node 0x112c3202c49 (.page ⟨0x11181b02221,3,40,0x4288016808fc908f107b403febff6a411dc7fef9e2007c410a83fe8f22002c0978c03f2ffa8be084ff806ffffb97e7fb7c6080580d0c103f6ffbfe501fff08002c0a4944091df11dc3fdcd44092ca084080f6083ff3a30280a4810807e7bface327a30bbf93d1558f⟩)
    (.page ⟨0x1130130002a,3,40,0x3f3bfaa9f04c0a8a202c09db009f87fc0d8408fca0ea228ac3fe4ac03cf1111cb3fde8c409192188c3fe5a303cf113ff4d201c0a0d14081f803f9bfb8990480c0b5e009f801bfdec44090a711dc3fde8c4091924080fe3ff4e301c0a0d14081f803f0fee7df0c028080bc4080048098c23ffc⟩)))
private def s7_31 : Table :=
  (.node 0x116407014d9 (.page ⟨0x11400400a50,3,40,0x10a0188c3fd8d207df08c107e407ebffb7cb1280d0ae7fcff1309e4087a23fe0b110a5408dcc3ff9af01c088cd0ff8bff8b201bffcc502fa0602ffefdf188c02fffda402fa0607f2fff8b806ffffb301ffeeeb11dc7fef9e4080fe018087e701808dcd4081f803fbbfd4fd0180808f01809bac3febc74090c0⟩)
    (.node 0x119c0d0049e (.page ⟨0x11680b02864,3,35,0x1ffeeeb11dc7fef9e4080fe028095b44081f807f4fffee4088080fe3fe8f203f3bfc497088083fe02c0a49403c0028087d610a503ffc08faa0ff0bee8f948800e80a89a03fdbfd7f401bfffb040809240a4d203c0408e9f0bfaffda8d03bfffbf01c0a6b411dc3fdcd403c003eaffcf820bc080e0088087fd⟩)
    (.page ⟨0x11a01701c3d,2,40,0x1ff8dffcf3e25e23dd0b08629c1fabfecf5a5fff89dd90a0fffff24284a23fc2109fe4dffffb9a283ffedeba3bc0fff7cf990e3ff4bc87ea0a1084262842dcea28184217a2283fcffdf77a1be704fe05ff7e940c21895d1de3fdf87030863326438ffd2f21fa8ffdaff1c230ac430843f81fb3ff52b2⟩)))
private def s7_32 : Table :=
  (.node 0x11cc0700cb9 (.page ⟨0x11b807000ad,3,40,0x188c3fe0b108c107e43fecff409084018090cd4081f803f9ffedf909f801bfdec44090a711dc3fde8c4091923ff8bd08c107e43fecff409084018090cd4081f803f9ffbee12f9809f801bfd0a20ea228ac7fd7e3018089cf10a53fecff409084018090cd4081f80bfaffb8ca37f401fff798188c⟩)
    (.node 0x12004d02556 (.page ⟨0x11cc080154b,3,39,0x88808f208fe1fbfeff027b4188c03f3fee88a048cc1908601c080c00180808f4087a23fe0b110a5408dcc01c080844081f803fcbfd9841ff6bfcfa30980beb511dc7fef9e4080fe02c097ac0103f9bfdfd2048080c03fffe4408d84038003fbbfcee62f9809f801bfd0a20ea228ac3fe7fb11dc3fde8c⟩)
    (.page ⟨0x12080600c3b,3,35,0x3fffe44090c403fbc087b601ffeeeb3fefe8409192188c3fe8f2028095b44081f803f9fff7f101ffeeeb11dc3fde8c4091923ff8bd08c1028095b44081f803f6ffc0e905c094a303c0018087c708c107e40feffef7a709c0d98603f0bfe6e913c088d10808a5048180ae90018080fa4080fe⟩)))
private def s7_33 : Table :=
  (.node 0x133c060107c (.page ⟨0x123c0501098,2,40,0x25223f505bfdbfe84ba485a11d7ee380e10a6b84842dd82283fee10856c684211f228ffe7ff9d64c871ffefff3be91de0b9097ffc8409085bb015fdffffb4a0bfde47a486611ff3e28421098a10b73a8a0ff4fff96a8fffbdb68ef1fefc381843199321c7fe13892911fa84842dd8061087f0484210842049fbbff42d9443308721c1421087c7084ef3⟩)
    (.node 0x147c0a01612 (.page ⟨0x1348010000b,3,39,0x180808f0bffc091d0018080fa4080fe37fd80979402bffffa02bffea64081f803fbffe6dc01c081f813fffff7bf0bfec086f901c081c8307bfec08fb47fef9e188c3fe0b108c107e402c08fc803fbffe6dc3004808091ac7fef9e4080fe07e402c08fc803fbfff8b87fef9e3ff8bd08c107e402c08fc843fcbfd98440a6de0380809e0184⟩)
    (.page ⟨0x14800a0141a,3,40,0x2b8808080800380809e01c7fcffe7d6188c108380809e03fbfff8b8048087c807fdbff0b802808dd007fdffeacc0fffbfff820480bff8bd04808090a52ffcc087b904838087f10193fabfd0ea0884c0969011dc0c83c085d04081f803fdbfe8d423fcbfb78558984483bff8c70bffffefdb148080808008c107e403ffffefdb08c107e44bfec08880048087c823fdbfe09303ffc087c3188c3fe0b103fdbfd0c840a89a⟩)))
private def layer7 : Table := (.node 0x102407014d3 (.node 0x4a200b03 (.node 0x43c014db (.node 0x420012dc (.node 0x41402167 s7_0 s7_1) (.node 0x43103d67 s7_2 s7_3)) (.node 0x46b12c4b (.node 0x45404cb2 s7_4 s7_5) (.node 0x4881f427 s7_6 s7_7))) (.node 0x51e02477 (.node 0x4da02167 (.node 0x4be00651 s7_8 s7_9) (.node 0x4fe02167 s7_10 s7_11)) (.node 0x62e02a34 (.node 0x55d004cf s7_12 s7_13) (.node 0x10180400e3c s7_14 (.node 0x10200501288 s7_15 s7_16))))) (.node 0x107c1c02a24 (.node 0x10400e0343e (.node 0x10340600857 (.node 0x102c0900857 s7_17 s7_18) (.node 0x103c02004c7 s7_19 s7_20)) (.node 0x10640200187 (.node 0x104c0400458 s7_21 s7_22) (.node 0x10700901064 s7_23 s7_24))) (.node 0x10d01201845 (.node 0x10a41b02c49 (.node 0x109807000ad s7_25 s7_26) (.node 0x10b40a01458 s7_27 s7_28)) (.node 0x11400200187 (.node 0x11042602a24 s7_29 s7_30) (.node 0x11b00d00618 s7_31 (.node 0x122c060107c s7_32 s7_33))))))
private def s8_0 : Table :=
  (.node 0x114cff (.page ⟨0x1038ff,2,37,0x64a847f7c441e4285901be101f17fa0f6c621f41fc38197e01c41101522bf8fb024e0e8c03882202fc05082e101d3104403bc40500ded015310⟩)
    (.node 0x1210be (.page ⟨0x11686f,2,40,0x31fa887ca841f15d79206c40987e07bdc0d2d1a01bd85834070e3e0456f0c84074d203fb0ef80c2911cfe18615fc06181c606c0a8c2c46c⟩)
    (.page ⟨0x1211ab,2,40,0x1a0cb0a9a3c601c409af607fc0a11c0692e31dc60fb817b08a07f1a07d015b181e701c40338e034ad1f440ff875f2884110f8b98c3b273728fc3ffd24190b8bf85f388⟩)))
private def s8_1 : Table :=
  (.node 0x4010019f (.page ⟨0x1418ff,2,40,0x302278180604606046108820fffbd250f8a31c5c3e34039cf884bf9d8d711d8103797035fe99fe1a948207fc07c6f6acc7649bf9a78893994135c⟩)
    (.node 0x403005bb (.page ⟨0x401001af,2,40,0x7845403c20a01e205ae0e0c23ffaee87e24035e07082065c45030e1a084103423e8fff6186583a1408480a01a30bc⟩)
    (.page ⟨0x4030079b,2,38,0x7f5d70ca2480706084bf0e0c2237a1c18210f701f86106fc210f42121072b09ffbfe480d081851fc⟩)))
private def s8_2 : Table :=
  (.node 0x406000ef (.page ⟨0x4050018f,2,40,0x901c0301c10ff72be261b90f04108a07f878443721e08211c7a383e02860900e2028487e24035c078440e386103c⟩)
    (.node 0x40600e8b (.page ⟨0x4060044f,2,38,0x9061054410318120180b840c05c211040d686807080da01c20b840708407f031101b78d014030⟩)
    (.page ⟨0x4060106d,2,38,0x11028c1c24403383842f09c27fb51d0a41906d40f0882d0880d1080f6210bfe889fa1084e8⟩)))
private def s8_3 : Table :=
  (.node 0x40701a7d (.page ⟨0x407004dd,1,40,0xac31436c87fc8c87598fbf247649fbf2b2448efe24f6491fa63eec7237238ffb29618a1b643f2⟩)
    (.node 0x4080156f (.page ⟨0x40800127,2,40,0x22a068060c20a3d64453f06941c1841f0700c10fc0a185e10a81a0182038d27c1ae104c06084205ac120380608⟩)
    (.page ⟨0x408015eb,2,40,0x1fa01c40d0141d0440502e101c205b80f038210fc3fd1e6037938f0138508283e1403ac06087f0984e0901403061050⟩)))
private def s8_4 : Table :=
  (.node 0x40901a77 (.page ⟨0x40900d23,2,40,0xc83e1403ac20300f681e40d00f03a997cdc98323c4f8305f2270818070423b8681030160381508422084⟩)
    (.node 0x40a00b57 (.page ⟨0x40901c77,2,40,0x6512fcd00e10889a01c1c3899a01a9881fb6e6887e1416e1406e80cb01c4090241f17f7bfb8a0bc0bf80e2023d846⟩)
    (.page ⟨0x40a00c3e,2,40,0x1417f0c222960505fc30887f10e207f085188ec80ebe188633260f9240500f0611fcfc220f93403c18451f079017227e11fd⟩)))
private def s8_5 : Table :=
  (.node 0x40b014fb (.page ⟨0x40b00037,2,36,0x3c2203db87fe12202e45900c8b20f201f5832410d00e08420ef03110791102944ff640c7d8e07⟩)
    (.node 0x40b02a7e (.page ⟨0x40b016db,2,38,0x2901be101f1605204c1087f51c036907c58078c407b82457f468f640eda15084ad8c440644406f4⟩)
    (.page ⟨0x40c000ab,2,38,0xf083ef4210df2ecbdb80c1581f081787b445035e07082303fb30f2606d863059ca2e45d0700c023⟩)))
private def s8_6 : Table :=
  (.node 0x40d004df (.page ⟨0x40c016db,2,39,0x512076420bd87f69bf303260a990c87e0ce07f843014ae1ac0f840601fe0915fd07c1e018047788b1c6064c0f301c071c⟩)
    (.node 0x40d032b8 (.page ⟨0x40d0063a,2,40,0xc3f836f848c0fecc0fe6440af10ffc2ffd0183e02c611043f039c890163080fbc840af41dfe1c407088f540e201efc39310bb⟩)
    (.page ⟨0x40e000af,2,40,0xc20881fe1142e1841103e102860308220880ef225fc1d503083a01e105dfbfc108a910c20c80f840fa81841d00e103fe0538061064090⟩)))
private def s8_7 : Table :=
  (.node 0x40f01563 (.page ⟨0x40e034be,2,40,0xfc077f2419320f84565c11c5c11624383083b50d0251fc240304071a3f835c12842403016b08a3f8fe66f10c20c80fe1⟩)
    (.node 0x40f038ef (.page ⟨0x40f0186f,2,40,0x3a411423f02c70905d463e8c77e1881d07a325053cafe4a10f924070785970ca0e83203c41f81d202c4141f075016030⟩)
    (.page ⟨0x4100012b,2,40,0x52c20384075e5203da1fca82a47f07ff1417f0c22f993c3806d236881812b63f83fc0710310b6140840cb01c40c6d0604⟩)))
private def s8_8 : Table :=
  (.node 0x411010bc (.page ⟨0x41001c7f,2,40,0x1045ff0e0f80a980ea01ee147f06b80f082c06180f203e11fca42441d89421f47f0f701d204e407ab309e15081fec500f2078745f907fe⟩)
    (.node 0x41102933 (.page ⟨0x411010da,2,40,0x20b1140fc187d85c1b0140b8206747e090260741f185e0a0783073a0b1a406c80d602c2038416881ee81f4c30ba19f⟩)
    (.page ⟨0x41102a3a,2,40,0x188f974608fbe25201c40c1fe8d414091e3f7ec5902f13082c8502f85015604c370280f701d2048e1b80c5e3dc1480d90188b10⟩)))
private def s8_9 : Table :=
  (.node 0x413004df (.page ⟨0x41201274,2,40,0xc40fc97c3f7aaf47e24098f1fc3cc0d01de03ec1f01d202a307e90641e8c73e2a2681e17560d01de02c40320f83881601807081de86807ff⟩)
    (.node 0x413044f8 (.page ⟨0x413004f4,2,40,0x7e2407bf1fc3ec077812923f874b307260e8c1e24391383fc87e1e302c6030b9f2480e0f08e7125fca40ff31ffc2e44b0a97e3ae4c4⟩)
    (.page ⟨0x4170012f,2,39,0x3f0a7e20fc19f883d105ec3f7c9d110e13f01d204e409083a120e207f087ff0e141ffc184434887103f08181b9c0e20680a080cb01c40901c030⟩)))
private def s8_10 : Table :=
  (.node 0x4180403d (.page ⟨0x41800a17,2,39,0x1c6445e87e1de0bf69039103e20ee740f731f83ec8fcf82e43f0e305e87e1ce42d6103b075240ec81d6c29f4d00e206b5c7e⟩)
    (.node 0x4190287a (.page ⟨0x41804135,2,40,0x10d4daf8185083b6859a103a207980d08ea3e01e4051d907c206fc20e791db01c407fa0e707eeb788e1b61643f0a43f0ebe1f857f3a84⟩)
    (.page ⟨0x41902a3a,2,40,0x7fe21fc1a643f0c08416721c41fa9ce6186263f107c1c6ef80bb07c110c107c227160f83179201b70341ff440e885e103ef907a⟩)))
private def s8_11 : Table :=
  (.node 0x41a04cec (.page ⟨0x41a00a47,2,40,0x1f8901eae680b946e03179ffd240bc91fc1c40fca903a217840ff63f079014ae1f4053cafe18447788602c603e0f3018203de07903c60180ed4⟩)
    (.node 0x41b04d69 (.page ⟨0x41b001af,2,36,0x3ba18ec5ee16944075c0d07cb06762d288de101840f80f8be10882116182fe478f101ee15bc1e9a0e082106f260e54⟩)
    (.page ⟨0x41b06671,2,37,0xc463fc8a30d905c1461fdd03b203bc2052b8e547f0b2d2a9940f080df081ce26f6907f06dc62071e3f3aa79f0⟩)))
private def s8_12 : Table :=
  (.node 0x41e006d1 (.page ⟨0x41c03263,2,38,0x18793036c3181d51f83f18fc07f9b42a3e543e140900e201bfee3b20901c369e1a03cd101c20f0c3f84827160f83d18fa3⟩)
    (.node 0x41e02cf1 (.page ⟨0x41e008c7,2,39,0x29c3261685387df60e4c0ee8c1476c0f68c17f04bc858e3032607b46175f60e8c0de8c15a2d8070fc0ab80e20c⟩)
    (.page ⟨0x41e03c6b,2,39,0x25fc1f591df1bda1403d9067e0fe4fc7b9e1f8900e202be87888fc48071014321f0a04807100dfdb60e4c1d183ced85a305ca370281e187e090⟩)))
private def s8_13 : Table :=
  (.node 0x42100699 (.page ⟨0x41f0216f,2,39,0x20f840dec62075c0f836907c1fe3bed3f83850900e202a409083e03c4181c4033fd18ec963b0ff8ee16380fe04f3b720f38191b819d988fe17e⟩)
    (.node 0x42103da9 (.page ⟨0x42100d8b,2,40,0x207440f88bc07c2907cfecc6c0d9028cc3e0ea41f0bd70c9f00f833907cdd07ca829f80f875912fe5203642b340c83e⟩)
    (.page ⟨0x4210421d,2,39,0x3e80a900f203b6897f17972207422037c0ad96c09ec1b580e20fcf73e7c1307c033f443e14870db1f00f85ab203643641f0712221f0⟩)))
private def s8_14 : Table :=
  (.node 0x42207eb1 (.page ⟨0x42202a2e,2,40,0x18184e881e223f107c0e201dffc391103a3079db0b460f3440708442041f089c4c7261201c407fd1fc1fd8881c888⟩)
    (.node 0x423032e1 (.page ⟨0x423000ae,2,39,0x7c18bc900e203fc901b20b8407f740fc1de10295dd47f034a3eabf861138eda25fc3d71078c0ded20f6406dc62071e0611⟩)
    (.page ⟨0x423034ae,2,37,0x3b20900e209a649c807c1c9c79386f938650907c18bc900e201bfee3b20901eae680f34406278ddf538f272ef67f0710⟩)))
private def s8_15 : Table :=
  (.node 0x42700dbb (.page ⟨0x426001af,2,40,0x9ec0ff41ce0fc5bfe63ff17a2303403880650887fe084d0987be44b84827731b03af127b787f93f821443abc12f217603ce83c80abf0e2039e4f2913da⟩)
    (.node 0x42706a6a (.page ⟨0x42701a47,2,40,0x38807938107e99a02ec1b00e4e8854e3c8cbb99fc1c403dc87c1e8c900e203fdc640e885c8c3fb8fc1e40d4c1cb2d0b3420744⟩)
    (.page ⟨0x42706aa6,2,40,0x16701f07d00f3a78dd1b907f2607700de8c7de5bd9c3e14079386f9387fb1f883e07104d324e407738f270df2734243d8c900e205fec92⟩)))
private def s8_16 : Table :=
  (.node 0x428072a6 (.page ⟨0x42802067,2,40,0x903e243f1201c4053a073fe1e336c03939e302417538f274e2639303af8623f78e53864c274e5387f31f910c1d780c227⟩)
    (.node 0x42902c5b (.page ⟨0x42808a66,2,40,0x20723607b30ffc280e376c05017304c370280e7216b080e101d78584070814681c4053f8a01b40500ee21ac07046b839c1f7b736393090⟩)
    (.page ⟨0x42902cad,2,40,0xb083de6680b911c073b07fe1df08a1072e3efa8c8887c11843e01adb886c381c4034afc70db1b014170e11b8141f5b110188c88⟩)))
private def s8_17 : Table :=
  (.node 0x42b00699 (.page ⟨0x42a01a4d,2,38,0x103be10fa20b58307c683efbcc8887c053b50884c0d00cf9157fe4c21f00ced40f462bf43ff07d90ffc19c9f85f8987e07390b70⟩)
    (.node 0x42b0a98d (.page ⟨0x42b00857,2,40,0xf80e303f8f23f874f7901e41938113834033cfcdeea03e7c0dfb074fe0691986f57c03c80bd825e42e6101f073a406c834661e405c88641f1674⟩)
    (.page ⟨0x42c001af,2,40,0x1ce28c0de8c1c6591c6e391ffe7e0719378fee9019103918f7f0f850177219785cc130dc0a07de901b20382ff61c407389e760dec620e56⟩)))
private def s8_18 : Table :=
  (.node 0x42d04857 (.page ⟨0x42c09a35,2,40,0x3df037e48881c89414f21f40d2fbb0fc0e7216b080f3ca40fb22403bf9201d409017225950901df0620f441f082d61147d67fb207fa3e14⟩)
    (.node 0x42e0187f (.page ⟨0x42d06d69,2,40,0x12541e7e4822550efc41f081bd89420f840cbc1f06bc451f58460c5c87e16647f3e02c59fc1c607f3e09c683e80671e110f816380f68c0c27c⟩)
    (.page ⟨0x42e01cfd,2,40,0x1103fd08834a0f807fe24a12750887c037d58901738f81201a79f0750880d2f422032606c4406c814e26fe431b2a04c125a⟩)))
private def s8_19 : Table :=
  (.node 0x43002cd9 (.page ⟨0x4300012b,2,36,0x110588c882dacf8079017b04bc85ac2076407301c0bb99a01b40d01722381a038d03c807fe20f440cf08a0b5c150d0⟩)
    (.node 0x4300bb0d (.page ⟨0x43003c2f,2,38,0x5ef0e1462e43f0e1462e43f261660bde4e34680671e110f81b382d183962e681b732e10981a019498f81332217844e0d0⟩)
    (.page ⟨0x432001af,2,39,0xc84050e507fe1073e10fea13b844282cfe039c99a0ca30242040f78181142108be34644f589790a78340307083df2b5c3de040db01c0e38⟩)))
private def s8_20 : Table :=
  (.node 0x43303c6b (.page ⟨0x433001af,2,39,0x2ee67f07103f325186c82e0a33470f83e01ac1f51af8184463b7858e20364079c6213d8b7e184456b871014247f06f460e54⟩)
    (.node 0x437004df (.page ⟨0x43303c6e,3,40,0x5b47c0280047ec6bc40b9f03ebbcd0ffe0317ff4803800482360840038012c909b93e4003801c823e40038004b833ba3e40069701906007b90e974001b5033d⟩)
    (.page ⟨0x437008d3,2,40,0x1f7e89549fc0e707ceded1391a30309f051d7c881d187ced12e0f8434bac0de83e4cdc8a03b80a770fa02a417825e44bf83ee173715e2d8061178ab80df84⟩)))
private def s8_21 : Table :=
  (.node 0x43d02c2f (.page ⟨0x4380187f,2,40,0x7f886772e704c3f039c890163080d901cc0901ea82afc3880e111ea81c4057e1096c3f559c07fccb322ffff1425834079e0a0ff711d91fc2fc090b92181c261b7c59887dd⟩)
    (.node 0x43f04cec (.page ⟨0x43d02c37,2,40,0x1e321e5fc7d103fd8fc1e417788602c603eb060ee3f01e4051f9201c40daa87100ffc7f1036c06838f03f9da562f2b840aba91681e5ee74064441684⟩)
    (.page ⟨0x43f06f61,2,40,0x12f220b18406c80f3843e2639f49ec0b100de839c081fdaf7b0770a3072d64509448af609792203ff856a0790147e1e4112a87fe0df48a0b5c4408fb5b160ee140c290⟩)))
private def s8_22 : Table :=
  (.node 0x44304965 (.page ⟨0x4420222b,2,40,0x1ef8f81e341f030cf0b460ff12d6e1dd83090ef016e01e7843d50b58079e3da41be8c1dc037d088fb5bf80ee301cb591f9f1bbf0fde901b205598fc78ddf8⟩)
    (.node 0x448044b3 (.page ⟨0x44600dbb,2,40,0xdf9e0c8dc1fe2785c30c0eda40b300f83cc20301e683efc7589bb23f838807700de88207f3b77c28177ee13028ef61843e3f61d4d8fc1e40d4f87901db46b683c81e38⟩)
    (.page ⟨0x44a0018f,2,39,0x89543fed2396520485c90c12f225fc2d507df92911fa84fe07380bf6bc741dc60397ae1843efde907b203f98fc887d5025e4280b184079e14030566838235c0f681af050⟩)))
private def s8_23 : Table :=
  (.node 0x45702cd9 (.page ⟨0x44f0186e,2,40,0x1105f8a326d7e2d603db2b94477839c0bfb63fa0ee302d6591f8f1bbf039c897f0b081ee83efc738a3723f85ae2281fe238b8ed3f0f3c141fee23b20f8f6c0ff73c261f7431⟩)
    (.node 0x47100dbb (.page ⟨0x45709a95,2,39,0x477839c0dff537225fc184b04841fdd772cc4497f1b1344aa8961faa5e0ff7e960c2fe1f21c25e44bf95ca23bc1ce0df7af7a1ff0c09fc1f37a0c3ff142132215ff067ba1ed20df439c03ee6fd00ee903fffa⟩)
    (.page ⟨0x4710187f,2,40,0xa1084204bf9ffde245c7ff7c5917d12fe76b04fe1febfa44bf9dac225847b9bec451863f23f8dfba2fa25fcae511de23fe96e2bf86111de24bf83eaa3bf477839c03ff537225fcff4b916520887c9790774f3fbc9e117d12fe⟩)))
private def layer8 : Table := (.node 0x41c030f7 (.node 0x40c014fb (.node 0x407004d9 (.node 0x13a0d7 s8_0 (.node 0x40400db9 s8_1 s8_2)) (.node 0x40900c37 s8_3 (.node 0x40a02656 s8_4 s8_5))) (.node 0x41201171 (.node 0x40e02a7e s8_6 (.node 0x41001c7d s8_7 s8_8)) (.node 0x418008d5 s8_9 (.node 0x41a008c7 s8_10 s8_11)))) (.node 0x42c098b5 (.node 0x42308ae8 (.node 0x41f01cfd s8_12 (.node 0x42202647 s8_13 s8_14)) (.node 0x42801cfd s8_15 (.node 0x42a0187f s8_16 s8_17))) (.node 0x438015db (.node 0x42e0b139 s8_18 (.node 0x4320bb89 s8_19 s8_20)) (.node 0x4420216f s8_21 (.node 0x44f011fc s8_22 s8_23)))))
private def s9_0 : Table :=
  (.node 0x1006df (.page ⟨0x1000bf,2,39,0x4210841d107c2070421701840840e084760c2d0604240702208ee160417084411dc⟩)
    (.node 0x1011ff (.page ⟨0x1006f5,2,37,0x1108877c210c662d10300f0828338ba0b842208ee061c5f83e140900e105c06180e101ee0c4⟩)
    (.page ⟨0x10127c,2,36,0x210782107a1301c31360f8500f08281f840c201e11be250881d0883c43e140211f821⟩)))
private def s9_1 : Table :=
  (.node 0x10236f (.page ⟨0x101a4f,2,38,0x1d08840f41f0a0480e01812088220780601bc04281a01bf841ff9480d901c20701184613908⟩)
    (.node 0x102b3b (.page ⟨0x1023a7,2,40,0x220730f850240211f423fa204220f13fc29c8fc2c0707907c281201c20b80e0d82310781f0846098⟩)
    (.page ⟨0x102b6d,2,40,0x11b03f818880c8880c46440e8442247f1e0210842309c4220b02110f81888⟩)))
private def s9_2 : Table :=
  (.node 0x103cbf (.page ⟨0x1031e7,2,39,0x60380601bc030806100d206220f2220f23f9102110f8374393090360636064c0c46c1c46c3c038⟩)
    (.node 0x1043b9 (.page ⟨0x103cef,2,39,0x1102f128441642817c281202230de230f23f93030fc41f0fe0f8502411020e0441083c10fc⟩)
    (.page ⟨0x1044bb,3,40,0x320c40721e204078186c0c0870180858087c12360840721e20407c0410300404040401b01c041c04⟩)))
private def s9_3 : Table :=
  (.node 0x1065eb (.page ⟨0x104c7e,2,40,0x477081df0882c87e1487e450885c87e0d201c4110231f06e263f1207f998391103a30f10847d08fe1⟩)
    (.node 0x106ff9 (.page ⟨0x1065ff,2,39,0x603b20726084ee1fc40c05090fc41f0fe0f83179208811fc0c2c41e883e10de207440f083e10f8⟩)
    (.page ⟨0x1070ef,2,40,0xb841088610fcad2fc1c0a7462bcc0c981a3074606f4616161d90481ec80d901c207841e01a3e88⟩)))
private def s9_4 : Table :=
  (.node 0x108e77 (.page ⟨0x1084df,2,40,0x4228fa203fb110191101a1103a11078061422033b110191101b110b807c2907c6818887c03e⟩)
    (.node 0x109fe9 (.page ⟨0x108eaf,2,39,0x7e20f879103a2072320f84471f02067e1090bc07c1d1843f1f0186130f0ec8240f6406c80c4e8⟩)
    (.page ⟨0x10a0f7,2,40,0x250881d18980a04832c441e4441642817c281204a110d80a0dd0e4c240db387c1c9c7939f01c3b27⟩)))
private def s9_5 : Table :=
  (.node 0x10b379 (.page ⟨0x10aa7d,2,40,0xc1c8885c83e1409033072221720f8500c2c4407c5a1107907c681647f1e41f1a0cb1103a313014090⟩)
    (.node 0x10c1ff (.page ⟨0x10b47f,2,36,0x4518981a04e58880f8525c03e1483e5508824170241d462e43f12068198391103a30f21f890⟩)
    (.page ⟨0x10c23f,2,39,0x464436161d90481be30f83d18fa33f0347746187883f107c479de21ab0606cc1c8882c87e1487e⟩)))
private def s9_6 : Table :=
  (.node 0x10f7b9 (.page ⟨0x10ddff,2,39,0x44064c2d0883c83e340902408443e0187661f0a04806df0c45f90c880c8880c46440e23220f0⟩)
    (.node 0x110be9 (.page ⟨0x10fcef,2,40,0xec8240f20f850240fc2060f8171260e4442e41f0a048220463e09b107a20f843e83e140903c030211f8⟩)
    (.page ⟨0x110cfd,2,39,0xf85024036f8627f7d5782e43f1201c40b2e31720f8502403881a120f83841201be1099f8881d18980a0481fc2231f0⟩)))
private def s9_7 : Table :=
  (.page ⟨0x11447f,2,34,0x3521024202e42029d228dfc90812100f2104518f80b1044203b628263e07f10f1f3bc1bfe0660e4440e8c3c83e14090⟩)
private def layer9 : Table := (.node 0x107fe5 (.node 0x1030ff (.node 0x1018ff s9_0 s9_1) (.node 0x104be5 s9_2 s9_3)) (.node 0x10dcff (.node 0x10a9ff s9_4 s9_5) (.node 0x113fec s9_6 s9_7)))
private def tab : Nat → Table
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | _ => .empty
open SharedSigned734.StockSymmetry734
private def scan := walk (orient symmetryMask) (compactSkip tab codec)
private theorem nonOverlap : symmetryMask &&& (symmetryMask >>> 1) = 0 := by decide +kernel
private theorem fixesGoal : cross symmetryMask M60 = M60 := by decide +kernel
private theorem fixesFull : cross symmetryMask M2 = M2 := by decide +kernel
private theorem rootCoverage : roots.all (fun s => reps.contains (orient symmetryMask s)) = true := by decide +kernel
private theorem ps4_0 : s4_0.proven codec (scan 3) = true := by decide +kernel
private theorem ps5_0 : s5_0.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_1 : s5_1.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_2 : s5_2.proven codec (scan 4) = true := by decide +kernel
private theorem ps5_3 : s5_3.proven codec (scan 4) = true := by decide +kernel
private theorem ps6_0 : s6_0.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_1 : s6_1.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_2 : s6_2.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_3 : s6_3.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_4 : s6_4.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_5 : s6_5.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_6 : s6_6.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_7 : s6_7.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_8 : s6_8.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_9 : s6_9.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_10 : s6_10.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_11 : s6_11.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_12 : s6_12.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_13 : s6_13.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_14 : s6_14.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_15 : s6_15.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_16 : s6_16.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_17 : s6_17.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_18 : s6_18.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_19 : s6_19.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_20 : s6_20.proven codec (scan 5) = true := by decide +kernel
private theorem ps6_21 : s6_21.proven codec (scan 5) = true := by decide +kernel
private theorem ps7_0 : s7_0.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_1 : s7_1.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_2 : s7_2.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_3 : s7_3.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_4 : s7_4.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_5 : s7_5.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_6 : s7_6.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_7 : s7_7.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_8 : s7_8.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_9 : s7_9.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_10 : s7_10.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_11 : s7_11.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_12 : s7_12.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_13 : s7_13.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_14 : s7_14.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_15 : s7_15.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_16 : s7_16.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_17 : s7_17.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_18 : s7_18.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_19 : s7_19.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_20 : s7_20.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_21 : s7_21.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_22 : s7_22.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_23 : s7_23.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_24 : s7_24.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_25 : s7_25.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_26 : s7_26.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_27 : s7_27.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_28 : s7_28.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_29 : s7_29.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_30 : s7_30.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_31 : s7_31.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_32 : s7_32.proven codec (scan 6) = true := by decide +kernel
private theorem ps7_33 : s7_33.proven codec (scan 6) = true := by decide +kernel
private theorem ps8_0 : s8_0.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_1 : s8_1.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_2 : s8_2.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_3 : s8_3.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_4 : s8_4.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_5 : s8_5.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_6 : s8_6.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_7 : s8_7.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_8 : s8_8.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_9 : s8_9.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_10 : s8_10.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_11 : s8_11.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_12 : s8_12.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_13 : s8_13.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_14 : s8_14.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_15 : s8_15.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_16 : s8_16.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_17 : s8_17.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_18 : s8_18.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_19 : s8_19.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_20 : s8_20.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_21 : s8_21.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_22 : s8_22.proven codec (scan 7) = true := by decide +kernel
private theorem ps8_23 : s8_23.proven codec (scan 7) = true := by decide +kernel
private theorem ps9_0 : s9_0.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_1 : s9_1.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_2 : s9_2.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_3 : s9_3.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_4 : s9_4.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_5 : s9_5.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_6 : s9_6.proven codec (scan 8) = true := by decide +kernel
private theorem ps9_7 : s9_7.proven codec (scan 8) = true := by decide +kernel
private theorem ready4 : (tab 4).proven codec (scan 3) = true := ps4_0
private theorem ready5 : (tab 5).proven codec (scan 4) = true := (atNode (atNode ps5_0 ps5_1) (atNode ps5_2 ps5_3))
private theorem ready6 : (tab 6).proven codec (scan 5) = true := (atNode (atNode (atNode (atNode ps6_0 ps6_1) (atNode ps6_2 (atNode ps6_3 ps6_4))) (atNode (atNode ps6_5 (atNode ps6_6 ps6_7)) (atNode ps6_8 (atNode ps6_9 ps6_10)))) (atNode (atNode (atNode ps6_11 ps6_12) (atNode ps6_13 (atNode ps6_14 ps6_15))) (atNode (atNode ps6_16 (atNode ps6_17 ps6_18)) (atNode ps6_19 (atNode ps6_20 ps6_21)))))
private theorem ready7 : (tab 7).proven codec (scan 6) = true := (atNode (atNode (atNode (atNode (atNode ps7_0 ps7_1) (atNode ps7_2 ps7_3)) (atNode (atNode ps7_4 ps7_5) (atNode ps7_6 ps7_7))) (atNode (atNode (atNode ps7_8 ps7_9) (atNode ps7_10 ps7_11)) (atNode (atNode ps7_12 ps7_13) (atNode ps7_14 (atNode ps7_15 ps7_16))))) (atNode (atNode (atNode (atNode ps7_17 ps7_18) (atNode ps7_19 ps7_20)) (atNode (atNode ps7_21 ps7_22) (atNode ps7_23 ps7_24))) (atNode (atNode (atNode ps7_25 ps7_26) (atNode ps7_27 ps7_28)) (atNode (atNode ps7_29 ps7_30) (atNode ps7_31 (atNode ps7_32 ps7_33))))))
private theorem ready8 : (tab 8).proven codec (scan 7) = true := (atNode (atNode (atNode (atNode ps8_0 (atNode ps8_1 ps8_2)) (atNode ps8_3 (atNode ps8_4 ps8_5))) (atNode (atNode ps8_6 (atNode ps8_7 ps8_8)) (atNode ps8_9 (atNode ps8_10 ps8_11)))) (atNode (atNode (atNode ps8_12 (atNode ps8_13 ps8_14)) (atNode ps8_15 (atNode ps8_16 ps8_17))) (atNode (atNode ps8_18 (atNode ps8_19 ps8_20)) (atNode ps8_21 (atNode ps8_22 ps8_23)))))
private theorem ready9 : (tab 9).proven codec (scan 8) = true := (atNode (atNode (atNode ps9_0 ps9_1) (atNode ps9_2 ps9_3)) (atNode (atNode ps9_4 ps9_5) (atNode ps9_6 ps9_7)))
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
  have h := rootsByCompactWalk symmetryMask nonOverlap fixesGoal fixesFull tab codec valid 9 roots reps rootCoverage work
  by_contra! b
  apply refuteSamplesLive 10 10 truth rows pins (by decide +kernel) _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h C _ (by omega) hr
  · intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    simp [oneRow,PEqualNP.Represents.oneEach]
  · intro g hg
    exact ⟨(hf g hg).1,(hf g hg).2,by simp [NT]⟩
end CompactOrbit3672369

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
    PEqualNP.Outside.V_meta_124734__k13.Masked734.lowerFromFourAndResidual PEqualNP.Outside.V_meta_124734__k13.SecondaryRows734.closed3679529 PEqualNP.Outside.V_meta_124734__k13.SecondaryRows734.closed3694953 PEqualNP.Outside.V_meta_124734__k13.CompactOrbit812129.floor PEqualNP.Outside.V_meta_124734__k13.CompactOrbit3672369.floor
      (PEqualNP.Outside.V_meta_124734__k13.Masked734.maskedResidualFromFace PEqualNP.Outside.V_meta_124734__k13.PairResidual734.floor) C fan rep⟩
