import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5259_aux

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 7 → Bool)) : Finset (Fin 7 → Bool) :=
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x)
    (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def pt (m : Nat) : Fin 7 → Bool := fun i => m.testBit i.val

def idx (p : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ i.val else 0

lemma idx_pt (m : Nat) (hm : m < 128) : idx (pt m) = m := by
  revert m hm; decide +kernel

lemma idx_lt (p : Fin 7 → Bool) : idx p < 128 := by
  have hle : idx p ≤ ∑ i : Fin 7, 2 ^ i.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 7, 2 ^ i.val) = 128 - 1 := by decide
  omega

lemma testBit_bitSum : ∀ (m : Nat) (f : Fin m → Bool) (i : Fin m),
    (∑ j : Fin m, if f j = true then 2 ^ j.val else 0).testBit i.val = f i := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro f i
    rw [Fin.sum_univ_succ]
    have hmul : (∑ j : Fin m, if f j.succ = true then 2 ^ (j.succ : Nat) else 0) =
        2 * (∑ j : Fin m, if f j.succ = true then 2 ^ j.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [pow_succ, mul_comm]
    rw [hmul]
    refine Fin.cases ?_ ?_ i
    · cases hf0 : f 0 <;> simp [Nat.testBit_zero]
    · intro j
      rw [Fin.val_succ, Nat.testBit_succ]
      simp only [Fin.val_zero, pow_zero]
      have hdiv : ((if f 0 = true then 1 else 0) + 2 * ∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0) / 2 =
          ∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0 := by
        generalize (∑ x : Fin m, if f x.succ = true then 2 ^ x.val else 0) = s
        cases f 0 <;> simp
        omega
      rw [hdiv]
      exact ih (fun x => f x.succ) j

lemma pt_idx (p : Fin 7 → Bool) : pt (idx p) = p := by
  funext i
  exact testBit_bitSum 7 p i

lemma mem_rel_iff (m : Nat) (hm : m < 128) :
    pt m ∈ rel ↔ (340282366920938463463374607431768211455 : Nat).testBit m = true := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  revert m hm
  decide +kernel

lemma pt_of_fn (x : Fin 7 → Bool) : ∃ m < 128, pt m = x :=
  ⟨idx x, idx_lt x, pt_idx x⟩

lemma inHull_of_mem {x : Fin 7 → Bool} (hx : x ∈ rel) : InHull 4 rel x := by
  classical
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [hx]
  · intro i; simp [hx]

lemma lin_preserve (w : Fin 7 → ZMod 4) (d : ZMod 4)
    (hw : ∀ p ∈ rel, (∑ i : Fin 7, w i * bit 4 (p i)) = d)
    {x : Fin 7 → Bool} (hx : InHull 4 rel x) :
    (∑ i : Fin 7, w i * bit 4 (x i)) = d := by
  rcases hx with ⟨c, hc1, hcx⟩
  calc (∑ i : Fin 7, w i * bit 4 (x i))
      = ∑ i : Fin 7, w i * (∑ p ∈ rel, c p * bit 4 (p i)) := by simp_rw [← hcx]
    _ = ∑ p ∈ rel, c p * (∑ i : Fin 7, w i * bit 4 (p i)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ p ∈ rel, c p * d := Finset.sum_congr rfl fun p hp => by rw [hw p hp]
    _ = (∑ p ∈ rel, c p) * d := by rw [← Finset.sum_mul]
    _ = d := by rw [hc1, one_mul]

lemma all_in (m : Nat) (hm : m < 128) : (340282366920938463463374607431768211455 : Nat).testBit m = true := by
  revert m hm; decide +kernel

lemma main : hull 4 rel = rel := by
  ext x
  rw [hull, @Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 4 rel x))]
  constructor
  · rintro ⟨_, hx⟩
    obtain ⟨m, hm, rfl⟩ := pt_of_fn x
    rw [mem_rel_iff m hm]
    exact all_in m hm
  · intro hx; exact ⟨Finset.mem_univ _, inHull_of_mem hx⟩

end PEqualNP.Outside.L_lib_5259_aux

theorem PEqualNP.Outside.L_lib_5259 :
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel
:=
  PEqualNP.Outside.L_lib_5259_aux.main.symm
