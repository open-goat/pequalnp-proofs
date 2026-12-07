import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_756

open PEqualNP.ProofComplexity

def step (a b : ZMod 3) : ℤ :=
  if b - a = 1 then 1 else -1

lemma step_antisymm (a b : ZMod 3) (h : a ≠ b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma step_four_cycle (a b c d : ZMod 3)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    step a b + step b c + step c d + step d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | contradiction | decide

lemma step_mod2 (a b : ZMod 3) : ((step a b : ℤ) : ZMod 2) = 1 := by
  fin_cases a <;> fin_cases b <;> decide

def vtx (r l : ℕ) (hl : l < r) (i : ZMod (2 * r + 1)) : Fin (r * (2 * r + 1) + 1) :=
  ⟨l * (2 * r + 1) + i.val, by
    have hmul : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) :=
      Nat.mul_le_mul_right (2 * r + 1) hl
    have hi : i.val < 2 * r + 1 := ZMod.val_lt i
    linarith⟩

def apex (r : ℕ) : Fin (r * (2 * r + 1) + 1) :=
  ⟨r * (2 * r + 1), by omega⟩

lemma cycleAdj_add_one {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    cycleAdj (2 * r + 1) i.val (i + (1 : ZMod (2 * r + 1))).val := by
  left
  have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]

lemma add_one_ne {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    i ≠ i + (1 : ZMod (2 * r + 1)) := by
  intro h
  have h0 : (0 : ZMod (2 * r + 1)) = 1 := by
    have := congrArg (fun x => x - i) h
    simpa using this
  have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_one] at hv
  omega

lemma adj_base {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r 0 hr i) (vtx r 0 hr (i + 1)) := by
  refine ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [vtx, zero_mul, zero_add] at hv
    exact add_one_ne hr i (ZMod.val_injective (2 * r + 1) hv)
  · simp only [vtx, zero_mul, zero_add]; exact ZMod.val_lt i
  · simp only [vtx, zero_mul, zero_add]; exact ZMod.val_lt (i + 1)
  · simp only [vtx, zero_mul, zero_add]; exact cycleAdj_add_one hr i

lemma adj_up_right {r l : ℕ} (hl : l + 1 < r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r l (by omega) i) (vtx r (l + 1) hl (i + 1)) := by
  have hr : 1 ≤ r := by omega
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi1 : i.val < 2 * r + 1 := ZMod.val_lt i
  have hi2 : (i + 1).val < 2 * r + 1 := ZMod.val_lt (i + 1)
  have hdiv1 : (vtx r l (by omega) i).val / (2 * r + 1) = l := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi1, add_zero]
  have hmod1 : (vtx r l (by omega) i).val % (2 * r + 1) = i.val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hdiv2 : (vtx r (l + 1) hl (i + 1)).val / (2 * r + 1) = l + 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi2, add_zero]
  have hmod2 : (vtx r (l + 1) hl (i + 1)).val % (2 * r + 1) = (i + 1).val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
  have hne : vtx r l (by omega) i ≠ vtx r (l + 1) hl (i + 1) := by
    intro h
    have := congrArg (fun x => x.val / (2 * r + 1)) h
    rw [hdiv1, hdiv2] at this
    omega
  refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
  · dsimp [vtx]
    have : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  · dsimp [vtx]
    have : (l + 2) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ hl
    linarith
  · left; rw [hdiv1, hdiv2]
  · rw [hmod1, hmod2]; exact cycleAdj_add_one hr i

lemma adj_up_left {r l : ℕ} (hl : l + 1 < r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r l (by omega) (i + 1)) (vtx r (l + 1) hl i) := by
  have hr : 1 ≤ r := by omega
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi1 : (i + 1).val < 2 * r + 1 := ZMod.val_lt (i + 1)
  have hi2 : i.val < 2 * r + 1 := ZMod.val_lt i
  have hdiv1 : (vtx r l (by omega) (i + 1)).val / (2 * r + 1) = l := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi1, add_zero]
  have hmod1 : (vtx r l (by omega) (i + 1)).val % (2 * r + 1) = (i + 1).val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1]
  have hdiv2 : (vtx r (l + 1) hl i).val / (2 * r + 1) = l + 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi2, add_zero]
  have hmod2 : (vtx r (l + 1) hl i).val % (2 * r + 1) = i.val := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
  have hne : vtx r l (by omega) (i + 1) ≠ vtx r (l + 1) hl i := by
    intro h
    have := congrArg (fun x => x.val / (2 * r + 1)) h
    rw [hdiv1, hdiv2] at this
    omega
  refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
  · dsimp [vtx]
    have : (l + 1) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  · dsimp [vtx]
    have : (l + 2) * (2 * r + 1) ≤ r * (2 * r + 1) := Nat.mul_le_mul_right _ hl
    linarith
  · left; rw [hdiv1, hdiv2]
  · rw [hmod1, hmod2]; exact Or.symm (cycleAdj_add_one hr i)

lemma adj_apex {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r + 1)) :
    (genMycielski (2 * r + 1) r).Adj
      (vtx r (r - 1) (by omega) i) (apex r) := by
  have hkpos : 0 < 2 * r + 1 := by omega
  have hi : i.val < 2 * r + 1 := ZMod.val_lt i
  have hlt : (vtx r (r - 1) (by omega) i).val < r * (2 * r + 1) := by
    dsimp [vtx]
    have : (r - 1 + 1) * (2 * r + 1) = r * (2 * r + 1) := by congr 1; omega
    linarith
  have hdiv : (vtx r (r - 1) (by omega) i).val / (2 * r + 1) = r - 1 := by
    dsimp [vtx]
    rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hi, add_zero]
  have hne : vtx r (r - 1) (by omega) i ≠ apex r := by
    intro h
    have hv := congrArg Fin.val h
    have ha : (apex r).val = r * (2 * r + 1) := rfl
    omega
  refine ⟨hne, Or.inr (Or.inr (Or.inr ⟨rfl, hlt, ?_⟩))⟩
  rw [hdiv]; omega

def wBase (r : ℕ) (hr : 1 ≤ r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) : ℤ :=
  ∑ i : ZMod (2 * r + 1), step (c (vtx r 0 hr i)) (c (vtx r 0 hr (i + 1)))

def wLev (r l : ℕ) (hl : l + 1 < r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) : ℤ :=
  ∑ i : ZMod (2 * r + 1),
    (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) hl (i + 1))) +
     step (c (vtx r (l + 1) hl (i + 1))) (c (vtx r l (by omega) (i + 2))))

lemma wBase_ne_zero (r : ℕ) (hr : 1 ≤ r) (c : Fin (r * (2 * r + 1) + 1) → ZMod 3) :
    wBase r hr c ≠ 0 := by
  intro h0
  have hz : ((wBase r hr c : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
  unfold wBase at hz
  rw [Int.cast_sum] at hz
  have hsum : (∑ i : ZMod (2 * r + 1),
      ((step (c (vtx r 0 hr i)) (c (vtx r 0 hr (i + 1))) : ℤ) : ZMod 2)) =
      ((2 * r + 1 : ℕ) : ZMod 2) := by
    simp [step_mod2, ZMod.card]
  rw [hsum] at hz
  have hodd : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hodd] at hz
  exact one_ne_zero hz

lemma wLev_zero {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r 0 (by omega) c = 2 * wBase r (by omega) c := by
  have hr1 : 1 ≤ r := by omega
  have hterm : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r 0 hr1 i)) (c (vtx r 1 (by omega) (i + 1))) +
      step (c (vtx r 1 (by omega) (i + 1))) (c (vtx r 0 hr1 (i + 2))) =
      step (c (vtx r 0 hr1 i)) (c (vtx r 0 hr1 (i + 1))) +
      step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2))) := by
    intro i
    have h1 : c (vtx r 0 hr1 i) ≠ c (vtx r 1 (by omega) (i + 1)) :=
      hc _ _ (adj_up_right (by omega) i)
    have h2 : c (vtx r 1 (by omega) (i + 1)) ≠ c (vtx r 0 hr1 (i + 2)) := by
      have ha := adj_up_left (r := r) (l := 0) (by omega) (i + 1)
      have heq : (i + 1) + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h3 : c (vtx r 0 hr1 (i + 2)) ≠ c (vtx r 0 hr1 (i + 1)) := by
      have ha := adj_base hr1 (i + 1)
      have heq : (i + 1) + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h4 : c (vtx r 0 hr1 (i + 1)) ≠ c (vtx r 0 hr1 i) :=
      (hc _ _ (adj_base hr1 i)).symm
    have hcyc := step_four_cycle _ _ _ _ h1 h2 h3 h4
    have ha3 := step_antisymm _ _ h3
    have ha4 := step_antisymm _ _ h4
    linarith
  unfold wLev
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have hshift :
      (∑ i : ZMod (2 * r + 1), step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2)))) =
      wBase r hr1 c := by
    unfold wBase
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r 0 hr1 j)) (c (vtx r 0 hr1 (j + 1)))))
    have heq : i + (2 : ZMod (2 * r + 1)) = (i + 1) + 1 := by ring
    change step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 (i + 2))) =
      step (c (vtx r 0 hr1 (i + 1))) (c (vtx r 0 hr1 ((i + 1) + 1)))
    rw [heq]
  rw [hshift]
  unfold wBase
  ring

lemma wLev_step {r l : ℕ} (hl2 : l + 2 < r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r l (by omega) c = wLev r (l + 1) hl2 c := by
  have hdia : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
      step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)) =
      step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
      step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))) := by
    intro i
    have h1 : c (vtx r l (by omega) i) ≠ c (vtx r (l + 1) (by omega) (i + 1)) :=
      hc _ _ (adj_up_right (by omega) i)
    have h2 : c (vtx r (l + 1) (by omega) (i + 1)) ≠ c (vtx r (l + 2) hl2 i) :=
      hc _ _ (adj_up_left hl2 i)
    have h3 : c (vtx r (l + 2) hl2 i) ≠ c (vtx r (l + 1) (by omega) (i - 1)) := by
      have ha := adj_up_right (r := r) (l := l + 1) hl2 (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have h4 : c (vtx r (l + 1) (by omega) (i - 1)) ≠ c (vtx r l (by omega) i) := by
      have ha := adj_up_left (r := r) (l := l) (by omega) (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      exact (hc _ _ ha).symm
    have hcyc := step_four_cycle _ _ _ _ h1 h2 h3 h4
    have ha2 := step_antisymm _ _ h2
    have ha3 := step_antisymm _ _ h3
    linarith
  have hsum :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
         step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)))) =
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
         step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))))) :=
    Finset.sum_congr rfl (fun i _ => hdia i)
  have hlhs :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r l (by omega) i)) (c (vtx r (l + 1) (by omega) (i + 1))) +
         step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r l (by omega) i)))) =
      wLev r l (by omega) c := by
    rw [Finset.sum_add_distrib]
    unfold wLev
    rw [Finset.sum_add_distrib]
    congr 1
    refine (Equiv.sum_comp (Equiv.addRight (2 : ZMod (2 * r + 1))) (fun j =>
      step (c (vtx r (l + 1) (by omega) (j - 1))) (c (vtx r l (by omega) j)))).symm.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heq : i + 2 - (1 : ZMod (2 * r + 1)) = i + 1 := by ring
    change step (c (vtx r (l + 1) (by omega) (i + 2 - 1))) (c (vtx r l (by omega) (i + 2))) = _
    rw [heq]
  have hrhs :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (l + 1) (by omega) (i - 1))) (c (vtx r (l + 2) hl2 i)) +
         step (c (vtx r (l + 2) hl2 i)) (c (vtx r (l + 1) (by omega) (i + 1))))) =
      wLev r (l + 1) hl2 c := by
    unfold wLev
    refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
      step (c (vtx r (l + 1) (by omega) (j - 1))) (c (vtx r (l + 2) hl2 j)) +
      step (c (vtx r (l + 2) hl2 j)) (c (vtx r (l + 1) (by omega) (j + 1))))).symm.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heq1 : i + 1 - (1 : ZMod (2 * r + 1)) = i := by ring
    have heq2 : i + 1 + (1 : ZMod (2 * r + 1)) = i + 2 := by ring
    change step (c (vtx r (l + 1) (by omega) (i + 1 - 1))) (c (vtx r (l + 2) hl2 (i + 1))) +
      step (c (vtx r (l + 2) hl2 (i + 1))) (c (vtx r (l + 1) (by omega) (i + 1 + 1))) = _
    rw [heq1, heq2]
  rw [← hlhs, ← hrhs]
  exact hsum

lemma wLev_const {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    ∀ l : ℕ, (hl : l + 1 < r) → wLev r l hl c = wLev r 0 (by omega) c := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ m ih =>
    intro hl
    rw [← wLev_step hl c hc, ih (by omega)]

lemma wLev_top {r : ℕ} (hr2 : 2 ≤ r)
    (c : Fin (r * (2 * r + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v) :
    wLev r (r - 2) (by omega) c = 0 := by
  have hr1 : 1 ≤ r := by omega
  have htop_eq : r - 2 + 1 = r - 1 := by omega
  have hcyc : ∀ i : ZMod (2 * r + 1),
      step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
      step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
      step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))) +
      step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)) = 0 := by
    intro i
    have h1 : c (vtx r (r - 2) (by omega) i) ≠ c (vtx r (r - 1) (by omega) (i + 1)) := by
      have ha := adj_up_right (r := r) (l := r - 2) (by omega) i
      simpa [vtx, htop_eq] using hc _ _ ha
    have h2 : c (vtx r (r - 1) (by omega) (i + 1)) ≠ c (apex r) :=
      hc _ _ (adj_apex hr1 (i + 1))
    have h3 : c (apex r) ≠ c (vtx r (r - 1) (by omega) (i - 1)) :=
      (hc _ _ (adj_apex hr1 (i - 1))).symm
    have h4 : c (vtx r (r - 1) (by omega) (i - 1)) ≠ c (vtx r (r - 2) (by omega) i) := by
      have ha := adj_up_left (r := r) (l := r - 2) (by omega) (i - 1)
      have heq : i - 1 + (1 : ZMod (2 * r + 1)) = i := by ring
      rw [heq] at ha
      simpa [vtx, htop_eq] using (hc _ _ ha).symm
    exact step_four_cycle _ _ _ _ h1 h2 h3 h4
  have hsum0 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
         step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)))) +
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
         step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    linarith [hcyc i]
  have hpart1 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1))) +
         step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i)))) =
      wLev r (r - 2) (by omega) c := by
    rw [Finset.sum_add_distrib]
    unfold wLev
    rw [Finset.sum_add_distrib]
    have h1eq :
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 1) (by omega) (i + 1)))) =
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2) (by omega) i)) (c (vtx r (r - 2 + 1) (by omega) (i + 1)))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [vtx, htop_eq]
    have h2eq :
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 1) (by omega) (i - 1))) (c (vtx r (r - 2) (by omega) i))) =
        (∑ i : ZMod (2 * r + 1),
          step (c (vtx r (r - 2 + 1) (by omega) (i + 1))) (c (vtx r (r - 2) (by omega) (i + 2)))) := by
      refine (Equiv.sum_comp (Equiv.addRight (2 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r (r - 1) (by omega) (j - 1))) (c (vtx r (r - 2) (by omega) j)))).symm.trans ?_
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have heq : i + 2 - (1 : ZMod (2 * r + 1)) = i + 1 := by ring
      change step (c (vtx r (r - 1) (by omega) (i + 2 - 1))) (c (vtx r (r - 2) (by omega) (i + 2))) = _
      rw [heq]
      simp [vtx, htop_eq]
    rw [h1eq, h2eq]
  have hpart2 :
      (∑ i : ZMod (2 * r + 1),
        (step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r)) +
         step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1))))) = 0 := by
    rw [Finset.sum_add_distrib]
    have hs1 :
        (∑ i : ZMod (2 * r + 1), step (c (vtx r (r - 1) (by omega) (i + 1))) (c (apex r))) =
        (∑ j : ZMod (2 * r + 1), step (c (vtx r (r - 1) (by omega) j)) (c (apex r))) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (vtx r (r - 1) (by omega) j)) (c (apex r)))
    have hs2 :
        (∑ i : ZMod (2 * r + 1), step (c (apex r)) (c (vtx r (r - 1) (by omega) (i - 1)))) =
        (∑ j : ZMod (2 * r + 1), step (c (apex r)) (c (vtx r (r - 1) (by omega) j))) :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 * r + 1))) (fun j =>
        step (c (apex r)) (c (vtx r (r - 1) (by omega) j)))
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    exact step_antisymm _ _ (hc _ _ (adj_apex hr1 j))
  linarith

lemma no_col_one (c : Fin (1 * (2 * 1 + 1) + 1) → ZMod 3)
    (hc : ∀ u v, (genMycielski (2 * 1 + 1) 1).Adj u v → c u ≠ c v) : False := by
  have h01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := hc _ _ (by decide)
  have h02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := hc _ _ (by decide)
  have h03 : c ⟨0, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  have h12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := hc _ _ (by decide)
  have h13 : c ⟨1, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  have h23 : c ⟨2, by omega⟩ ≠ c ⟨3, by omega⟩ := hc _ _ (by decide)
  generalize c ⟨0, by omega⟩ = a at h01 h02 h03
  generalize c ⟨1, by omega⟩ = b at h01 h12 h13
  generalize c ⟨2, by omega⟩ = d at h02 h12 h23
  generalize c ⟨3, by omega⟩ = e at h03 h13 h23
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    first | exact h01 rfl | exact h02 rfl | exact h03 rfl | exact h12 rfl | exact h13 rfl | exact h23 rfl

end PEqualNP.Outside.L_pcx_756

theorem PEqualNP.Outside.L_pcx_756 :
  ∀ r : ℕ, 1 ≤ r → ¬ ∃ c : Fin (r * (2 * r + 1) + 1) → ZMod 3, ∀ u v, (PEqualNP.ProofComplexity.genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v := by
  intro r hr ⟨c, hc⟩
  by_cases hr1 : r = 1
  · subst hr1
    exact PEqualNP.Outside.L_pcx_756.no_col_one c hc
  · have hr2 : 2 ≤ r := by omega
    have h0 := PEqualNP.Outside.L_pcx_756.wLev_zero hr2 c hc
    have hconst := PEqualNP.Outside.L_pcx_756.wLev_const hr2 c hc (r - 2) (by omega)
    have htop := PEqualNP.Outside.L_pcx_756.wLev_top hr2 c hc
    have hne := PEqualNP.Outside.L_pcx_756.wBase_ne_zero r hr c
    omega
