import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27208_aux

theorem two_steps : ∀ a x y z : Fin 3, x ≠ a → y ≠ a → z ≠ a →
    x ≠ y → y ≠ z → x = z := by
  intro a x y z
  fin_cases a <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem odd_layers (k : ℕ) (base twin : Fin (2 * k + 1) → Fin 3) (apex : Fin 3)
    (h : ∀ i, base i ≠ base (i + 1) ∧ twin i ≠ base (i + 1) ∧
      base i ≠ twin (i + 1) ∧ twin i ≠ apex) : False := by
  let f (i : Fin (2 * k + 1)) := if base i = apex then twin i else base i
  have avoids (i) : f i ≠ apex := by
    by_cases hi : base i = apex
    · simpa [f, hi] using (h i).2.2.2
    · simp [f, hi]
  have proper (i) : f i ≠ f (i + 1) := by
    by_cases hi : base i = apex
    · have hj : base (i + 1) ≠ apex := fun e => (h i).1 (hi.trans e.symm)
      simpa [f, hi, hj] using (h i).2.1
    · by_cases hj : base (i + 1) = apex
      · simpa [f, hi, hj] using (h i).2.2.1
      · simpa [f, hi, hj] using (h i).1
  have repeats (i) : f i = f (i + 1 + 1) :=
    two_steps apex _ _ _ (avoids i) (avoids (i + 1)) (avoids (i + 1 + 1)) (proper i) (proper (i + 1))
  have nextIndex (j : ℕ) : Fin.ofNat (2 * k + 1) (j + 1) = Fin.ofNat (2 * k + 1) j + 1 := by
    apply Fin.ext
    exact Nat.add_mod j 1 (2 * k + 1)
  have evenIndex (m : ℕ) : f (Fin.ofNat (2 * k + 1) (2 * m)) = f 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, nextIndex, nextIndex, ← repeats, ih]
  have lastEdge := proper (Fin.ofNat (2 * k + 1) (2 * k))
  rw [← nextIndex, Fin.ofNat_self, evenIndex] at lastEdge
  exact lastEdge rfl

def edgePresent (E : List (ℕ × ℕ)) (u v : ℕ) : Bool := E.contains (u, v) || E.contains (v, u)

theorem deleted_edge (E : List (ℕ × ℕ)) (col : ℕ → Fin 3)
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) (k : ℕ) (base twin : Fin (2 * k + 1) → ℕ)
    (apex x y : ℕ)
    (h : ∀ i, edgePresent ((x, y) :: E) (base i) (base (i + 1)) ∧
      edgePresent ((x, y) :: E) (twin i) (base (i + 1)) ∧
      edgePresent ((x, y) :: E) (base i) (twin (i + 1)) ∧
      edgePresent ((x, y) :: E) (twin i) apex) : col x = col y := by
  by_contra hxy
  have augmented (e : ℕ × ℕ) (he : e ∈ (x, y) :: E) : col e.1 ≠ col e.2 := by
    rcases List.mem_cons.mp he with rfl | he
    · exact hxy
    · exact proper e he
  have diff {u v : ℕ} (he : edgePresent ((x, y) :: E) u v) : col u ≠ col v := by
    simp only [edgePresent, Bool.or_eq_true, List.contains_iff_mem] at he
    rcases he with he | he
    · exact augmented (u, v) he
    · exact (augmented (v, u) he).symm
  exact odd_layers k (fun i => col (base i)) (fun i => col (twin i)) (col apex) fun i =>
    ⟨diff (h i).1, diff (h i).2.1, diff (h i).2.2.1, diff (h i).2.2.2⟩

end PEqualNP.Outside.L_lib_27208_aux

theorem PEqualNP.Outside.L_lib_27208 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 14), (0, 17), (0, 20), (1, 5), (1, 13), (1, 18), (2, 7), (2, 13), (2, 18), (3, 10), (3, 13), (3, 15), (4, 7), (4, 13), (4, 19), (5, 9), (5, 16), (5, 19), (6, 13), (6, 16), (6, 19), (7, 10), (7, 17), (8, 11), (8, 17), (8, 20), (9, 10), (9, 13), (10, 19), (11, 15), (11, 20), (12, 13), (12, 15), (12, 16), (14, 15), (14, 20), (15, 18), (16, 18)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, proper⟩
  have triangle := PEqualNP.Outside.L_lib_27208_aux.deleted_edge _ col proper 1
    ![0, 8, 20] ![11, 14, 17] 15 15 17 (by intro i; fin_cases i <;> decide +kernel)
  have heptagon := PEqualNP.Outside.L_lib_27208_aux.deleted_edge _ col proper 3
    ![5, 16, 18, 15, 7, 10, 19] ![6, 1, 12, 2, 3, 4, 9] 13 15 7
    (by intro i; fin_cases i <;> decide +kernel)
  exact proper (7, 17) (by decide) (heptagon.symm.trans triangle)
