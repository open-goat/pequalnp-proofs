import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_887

theorem bool_off (a b c d : Bool) (h1 : a = true → c = true) (h2 : b = true → d = true)
    (h3 : a = true ∨ b = true) (h4 : ¬ (c = true ∧ d = true)) : a = c ∧ b = d := by
  revert h1 h2 h3 h4
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bool_mem (a b : Bool) (h : a = true ∨ b = true) :
    (a, b) ∈ ({(true, false), (false, true), (true, true)} : Finset (Bool × Bool)) := by
  revert h
  cases a <;> cases b <;> decide
end PEqualNP.Outside.L_clb_887

theorem PEqualNP.Outside.L_clb_887 : (
  ∀ (n e w k B : ℕ) (P Q : (Fin n → Bool) → Fin B → Bool),
    e + w ≤ n →
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + w →
      ∀ t : Fin B, (P x t = true → P y t = true) ∧ (Q x t = true → Q y t = true)) →
    (∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + w →
      (∀ t : Fin B, P x t = true ∨ Q x t = true) ∧
      (Finset.univ.filter (fun t : Fin B => P x t = true ∧ Q x t = true)).card ≤ k) →
    (∀ x y : Fin n → Bool,
      (Finset.univ.filter (fun i : Fin n => x i = true)).card = e →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card = e →
      P x = P y → Q x = Q y → x = y) →
    (e + w).choose w ≤ 3 ^ k
  ) := by
  intro n e w k B P Q hn hmono hcov hinj
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := e + w) (by simpa using hn)
  let ind : Finset (Fin n) → (Fin n → Bool) := fun s i => decide (i ∈ s)
  have hcard : ∀ s : Finset (Fin n),
      (Finset.univ.filter (fun i : Fin n => ind s i = true)).card = s.card := by
    intro s
    simp [ind]
  have hle : ∀ s ∈ Finset.powersetCard e A, ∀ t : Fin B,
      (P (ind s) t = true → P (ind A) t = true) ∧ (Q (ind s) t = true → Q (ind A) t = true) := by
    intro s hs t
    rw [Finset.mem_powersetCard] at hs
    refine hmono (ind s) (ind A) ?_ ?_ ?_ t
    · intro i hi
      simp only [ind, decide_eq_true_eq] at hi ⊢
      exact hs.1 hi
    · rw [hcard]; omega
    · rw [hcard]; omega
  obtain ⟨hc1, hc2⟩ := hcov (ind A) (by rw [hcard]; omega) (by rw [hcard]; omega)
  let D : Finset (Fin B) := Finset.univ.filter (fun t : Fin B => P (ind A) t = true ∧ Q (ind A) t = true)
  have hD : D.card ≤ k := hc2
  let T : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
  let g : Finset (Fin n) → (D → Bool × Bool) := fun s t => (P (ind s) t.1, Q (ind s) t.1)
  have hmaps : ∀ s ∈ Finset.powersetCard e A, g s ∈ Fintype.piFinset (fun _ : D => T) := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro t
    have hcv := hcov (ind s)
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨h1, h2⟩ := hcv (by rw [hcard]; omega) (by rw [hcard]; omega)
    exact PEqualNP.Outside.L_clb_887.bool_mem _ _ (h1 t.1)
  have hinjOn : Set.InjOn g (Finset.powersetCard e A : Set (Finset (Fin n))) := by
    intro s hs s' hs' hg
    have hs2 := hs; have hs'2 := hs'
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs2 hs'2
    have key : ∀ t : Fin B, P (ind s) t = P (ind s') t ∧ Q (ind s) t = Q (ind s') t := by
      intro t
      by_cases htD : t ∈ D
      · have := congrFun hg ⟨t, htD⟩
        simp only [g, Prod.mk.injEq] at this
        exact this
      · have hnot : ¬ (P (ind A) t = true ∧ Q (ind A) t = true) := by
          intro h; exact htD (by simp [D, h])
        have c1 := hcov (ind s) (by rw [hcard]; omega) (by rw [hcard]; omega)
        have c2 := hcov (ind s') (by rw [hcard]; omega) (by rw [hcard]; omega)
        have u1 := PEqualNP.Outside.L_clb_887.bool_off _ _ _ _ (hle s hs t).1 (hle s hs t).2 (c1.1 t) hnot
        have u2 := PEqualNP.Outside.L_clb_887.bool_off _ _ _ _ (hle s' hs' t).1 (hle s' hs' t).2 (c2.1 t) hnot
        exact ⟨u1.1.trans u2.1.symm, u1.2.trans u2.2.symm⟩
    have e1 : ind s = ind s' := by
      apply hinj
      · rw [hcard]; exact hs2.2
      · rw [hcard]; exact hs'2.2
      · funext t; exact (key t).1
      · funext t; exact (key t).2
    ext i
    have := congrFun e1 i
    simpa [ind] using this
  have h1 := Finset.card_le_card_of_injOn g hmaps hinjOn
  rw [Finset.card_powersetCard, hA, Fintype.card_piFinset] at h1
  have hT : T.card = 3 := by decide
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hT] at h1
  calc (e + w).choose w = (e + w).choose e := (Nat.choose_symm_add).symm
    _ ≤ 3 ^ D.card := h1
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hD
