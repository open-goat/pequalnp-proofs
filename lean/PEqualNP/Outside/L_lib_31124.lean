import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31124_aux

private def N0 : List (List ℕ) :=
  [[3, 4], [23, 24], [33, 34], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [2, 30, 31], [0, 31, 32], [0, 2, 32], [0, 2], [0, 1, 34], [0, 1]]

private def wits : List (List ℕ × List ℕ) :=
  [([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28]), ([], []), ([], []), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28]), ([5, 7, 9, 11, 13, 15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([6, 8, 10, 12, 14, 16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([7, 9, 11, 13, 15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([8, 10, 12, 14, 16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([9, 11, 13, 15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([10, 12, 14, 16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([11, 13, 15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([12, 14, 16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([13, 15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([14, 16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([15, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([16, 17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([17, 18, 20, 22], [1, 2, 24, 26, 27, 34]), ([17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([17, 19, 20, 22], [1, 2, 24, 26, 27, 34]), ([17, 19, 21, 22], [1, 2, 24, 26, 27, 34]), ([], []), ([1, 2, 17, 24, 26, 28, 30, 32, 33], [0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23, 25, 27, 29, 31]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 26, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 29, 30]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 30]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 31]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 32]), ([1, 2, 17, 23, 34], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 33]), ([1, 2, 17, 23, 33], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 27, 28, 34])]

private def stepOk (w : ℕ) (S : List ℕ) : Bool :=
  S.all (fun u =>
    let nb := if u == 22 then w :: N0.getD 22 [] else N0.getD u []
    nb.any (fun v => S.contains v))

private def checkOne (w : ℕ) : Bool :=
  if w == 1 || w == 2 || w == 22 then true
  else
    let pr := wits.getD w ([], [])
    pr.1.contains 17 && pr.2.contains 27 &&
    pr.1.all (fun u => !pr.2.contains u) &&
    stepOk w pr.1 && stepOk w pr.2

private theorem all_w_ok : (List.range 35).all checkOne = true := by decide

private theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ)
    (hstep : ∀ u ∈ S, ∃ v ∈ M.getD u [], v ∈ S)
    (s : ℕ) (hs : s ∈ S) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ S := by
  classical
  choose f hf using hstep
  let nxt (x : { u // u ∈ S }) : { u // u ∈ S } := ⟨f x.1 x.2, (hf x.1 x.2).2⟩
  let r : ℕ → { u // u ∈ S } := Nat.rec ⟨s, hs⟩ (fun _ x => nxt x)
  exact ⟨fun i => (r i).1, rfl, fun i => (hf (r i).1 (r i).2).1, fun i => (r i).2⟩

private theorem step_of_stepOk (M : List (List ℕ)) (w : ℕ)
    (hbase : ∀ v < 35, ∀ y ∈ N0.getD v [], y ∈ M.getD v [])
    (hw : w ∈ M.getD 22 [])
    (S : List ℕ) (hS : stepOk w S = true) (hS35 : ∀ u ∈ S, u < 35) :
    ∀ u ∈ S, ∃ v ∈ M.getD u [], v ∈ S := by
  intro u hu
  have h1 := List.all_eq_true.mp hS u hu
  obtain ⟨v, hv_nb, hv_S⟩ := List.any_eq_true.mp h1
  refine ⟨v, ?_, List.contains_iff_mem.mp hv_S⟩
  by_cases hu22 : u = 22
  · subst u
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hv_nb
    rcases hv_nb with rfl | hbase_v
    · exact hw
    · exact hbase 22 (by decide) v hbase_v
  · have hbeq : (u == 22) = false := beq_false_of_ne hu22
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hv_nb
    exact hbase u (hS35 u hu) v hv_nb

private theorem all_lt35 : wits.all (fun pr => pr.1.all (fun u => decide (u < 35)) && pr.2.all (fun u => decide (u < 35))) = true := by decide

end PEqualNP.Outside.L_lib_31124_aux

theorem PEqualNP.Outside.L_lib_31124 : (
  let N : List (List ℕ) := [[3, 4], [23, 24], [33, 34], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [2, 30, 31], [0, 31, 32], [0, 2, 32], [0, 2], [0, 1, 34], [0, 1]]
  ∀ M : List (List ℕ), M.length = 35 →
    (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 27 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  classical
  intro N M _hMlen hM
  have hbase : ∀ v < 35, ∀ y ∈ L_lib_31124_aux.N0.getD v [], y ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  have h22 := hM 22 (by decide)
  have hnot_sub : ¬ (M.getD 22 []).toFinset ⊆ ({1, 2} : Finset ℕ) := by
    intro hsub
    have hc := Finset.card_le_card hsub
    have hc2 : ({1, 2} : Finset ℕ).card = 2 := by decide
    omega
  obtain ⟨w, hw_mem, hw_not⟩ := Finset.not_subset.mp hnot_sub
  have hwM : w ∈ M.getD 22 [] := List.mem_toFinset.mp hw_mem
  obtain ⟨hw35, hw22⟩ := h22.2.1 w hwM
  have hw1 : w ≠ 1 := fun h => hw_not (by simp [h])
  have hw2 : w ≠ 2 := fun h => hw_not (by simp [h])
  have hok := List.all_eq_true.mp L_lib_31124_aux.all_w_ok w (List.mem_range.mpr hw35)
  unfold L_lib_31124_aux.checkOne at hok
  have hcond : (w == 1 || w == 2 || w == 22) = false := by
    simp [beq_false_of_ne hw1, beq_false_of_ne hw2, beq_false_of_ne hw22]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h17, h27⟩, hdisj⟩, hstepA⟩, hstepB⟩ := hok
  let pr := L_lib_31124_aux.wits.getD w ([], [])
  have hpr_mem : pr ∈ L_lib_31124_aux.wits := by
    have hlen : L_lib_31124_aux.wits.length = 35 := by decide
    have : pr = L_lib_31124_aux.wits[w]'(by omega) := by
      simp [pr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w < L_lib_31124_aux.wits.length)]
    rw [this]; exact List.getElem_mem _
  have hlt := List.all_eq_true.mp L_lib_31124_aux.all_lt35 pr hpr_mem
  simp only [Bool.and_eq_true] at hlt
  have hA35 : ∀ u ∈ pr.1, u < 35 := fun u hu => of_decide_eq_true (List.all_eq_true.mp hlt.1 u hu)
  have hB35 : ∀ u ∈ pr.2, u < 35 := fun u hu => of_decide_eq_true (List.all_eq_true.mp hlt.2 u hu)
  obtain ⟨p, hp0, hp_edge, hp_mem⟩ := L_lib_31124_aux.walk_of_closed M pr.1
    (L_lib_31124_aux.step_of_stepOk M w hbase hwM pr.1 hstepA hA35) 17 (List.contains_iff_mem.mp h17)
  obtain ⟨q, hq0, hq_edge, hq_mem⟩ := L_lib_31124_aux.walk_of_closed M pr.2
    (L_lib_31124_aux.step_of_stepOk M w hbase hwM pr.2 hstepB hB35) 27 (List.contains_iff_mem.mp h27)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp_edge i, hq_edge i⟩, fun i j heq => ?_⟩
  have hnb := List.all_eq_true.mp hdisj (p i) (hp_mem i)
  simp only [Bool.not_eq_true'] at hnb
  have hmemB : pr.2.contains (p i) = true := List.contains_iff_mem.mpr (heq ▸ hq_mem j)
  rw [hmemB] at hnb
  contradiction
