import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29356_aux

def NN : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 15], [6, 16], [7, 18], [0, 8], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 17], [6, 7], [7, 19], [7, 8]]

theorem third (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ x ∈ l, x ≠ a ∧ x ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

theorem pick (x : ℕ) (P T : List ℕ) (Ns : List (List ℕ)) (e1 e2 e3 : ℕ) (hP : x ∈ P)
    (h1 : x ≠ e1) (h2 : x ≠ e2) (h3 : x ≠ e3) (hN : ∀ L ∈ Ns, x ∉ L)
    (hc : ∀ y ∈ P, y ≠ e1 → y ≠ e2 → y ≠ e3 → (∀ L ∈ Ns, y ∉ L) → y ∈ T) : x ∈ T :=
  hc x hP h1 h2 h3 hN

theorem walk (M : List (List ℕ)) (A : List ℕ) (st : ℕ) (hst : st ∈ A)
    (h : ∀ v ∈ A, ∃ w ∈ A, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = st ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ A := by
  classical
  let s : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (h v hv) else v
  have hs : ∀ v ∈ A, s v ∈ A ∧ s v ∈ M.getD v [] := by
    intro v hv
    have hc := Classical.choose_spec (h v hv)
    simp only [s, dif_pos hv]
    exact hc
  have hp : ∀ i, s^[i] st ∈ A := by
    intro i
    induction i with
    | zero => exact hst
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hs _ ih).1
  refine ⟨fun i => s^[i] st, rfl, fun i => ?_, hp⟩
  show s^[i + 1] st ∈ M.getD (s^[i] st) []
  rw [Function.iterate_succ_apply']
  exact (hs _ (hp i)).2

theorem side (M : List (List ℕ)) (A dA : List ℕ)
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hc : ∀ v ∈ A, v < 20 ∧ (v ∈ dA ∨ ∃ w ∈ NN.getD v [], w ∈ A))
    (hD : ∀ v ∈ dA, ∃ w ∈ A, w ∈ M.getD v []) :
    ∀ v ∈ A, ∃ w ∈ A, w ∈ M.getD v [] := by
  intro v hv
  obtain ⟨h20, h | ⟨w, hw, hwA⟩⟩ := hc v hv
  · exact hD v h
  · exact ⟨w, hwA, HN v h20 w hw⟩

theorem fin (M : List (List ℕ)) (A dA B dB : List ℕ)
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hc : 8 ∈ A ∧ 12 ∈ B ∧ (∀ a ∈ A, a ∉ B) ∧
      (∀ v ∈ A, v < 20 ∧ (v ∈ dA ∨ ∃ w ∈ NN.getD v [], w ∈ A)) ∧
      (∀ v ∈ B, v < 20 ∧ (v ∈ dB ∨ ∃ w ∈ NN.getD v [], w ∈ B)))
    (hDA : ∀ v ∈ dA, ∃ w ∈ A, w ∈ M.getD v [])
    (hDB : ∀ v ∈ dB, ∃ w ∈ B, w ∈ M.getD v []) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h8, h12, hd, hcA, hcB⟩ := hc
  obtain ⟨p, hp0, hp1, hp2⟩ := walk M A 8 h8 (side M A dA HN hcA hDA)
  obtain ⟨q, hq0, hq1, hq2⟩ := walk M B 12 h12 (side M B dB HN hcB hDB)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, fun i j hij => ?_⟩
  exact hd _ (hp2 i) (hij ▸ hq2 j)


def s1 : List ℕ := [0, 3, 5, 7, 9, 10, 11, 12, 14, 16, 17]
def s2 : List ℕ := [1, 2, 4, 6, 8, 13, 15, 18, 19]
def s3 : List ℕ := [0, 3, 5, 7, 9, 11, 12, 14, 16, 17]
def s4 : List ℕ := [1, 3, 5, 7, 10, 11, 12, 14, 16, 17]
def s5 : List ℕ := [0, 2, 4, 6, 8, 9, 13, 15, 18, 19]
def s6 : List ℕ := [2, 3, 5, 7, 11, 12, 14, 16, 17]
def s7 : List ℕ := [0, 4, 6, 8, 9, 10, 13, 15, 18, 19]
def s8 : List ℕ := [2, 4, 6, 8, 9, 10, 13, 15, 18, 19]
def s9 : List ℕ := [0, 1, 3, 5, 7, 11, 12, 14, 16, 17]
def s10 : List ℕ := [0, 3, 5, 7, 11, 12, 14, 16, 17]
def s11 : List ℕ := [1, 2, 4, 6, 8, 10, 13, 15, 18, 19]
def s12 : List ℕ := [1, 3, 5, 7, 9, 11, 12, 14, 16, 17]
def s13 : List ℕ := [0, 2, 4, 6, 8, 10, 13, 15, 18, 19]
def s14 : List ℕ := [1, 4, 6, 8, 11, 13, 15, 18, 19]
def s15 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 14, 16, 17]
def s16 : List ℕ := [1, 3, 5, 9, 11, 12, 14, 16, 17]
def s17 : List ℕ := [1, 3, 5, 10, 11, 12, 14, 16, 17]
def s18 : List ℕ := [2, 3, 5, 12, 14, 16, 17]
def s19 : List ℕ := [1, 4, 6, 8, 13, 15, 18, 19]
def s20 : List ℕ := [1, 3, 5, 10, 11, 12, 14, 16]
def s21 : List ℕ := [0, 2, 4, 6, 7, 8, 9, 13, 15, 18, 19]
def s22 : List ℕ := [1, 2, 3, 5, 12, 14, 16]
def s23 : List ℕ := [1, 3, 5, 9, 11, 12, 14, 16]
def s24 : List ℕ := [1, 3, 5, 11, 12, 14]
def s25 : List ℕ := [0, 2, 4, 6, 8, 9, 10, 13, 15, 18, 19]
def s26 : List ℕ := [2, 3, 5, 11, 12, 14]
def s27 : List ℕ := [1, 3, 10, 11, 12, 14]
def s28 : List ℕ := [1, 3, 10, 11, 12]
def s29 : List ℕ := [1, 2, 11, 12]
def s30 : List ℕ := [0, 4, 6, 8, 9, 10, 13, 15, 16, 18, 19]
def s31 : List ℕ := [3, 12, 13]
def s32 : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19]
def s33 : List ℕ := [1, 11, 12]
def s34 : List ℕ := [0, 2, 4, 5, 6, 8, 9, 10, 13, 18, 19]
def s35 : List ℕ := [0, 4, 6, 8, 9, 10, 15, 18, 19]
def s36 : List ℕ := [3, 5, 7, 11, 12, 13, 14, 16, 17]
def s37 : List ℕ := [2, 3, 5, 12, 13, 14, 16, 17]
def s38 : List ℕ := [2, 3, 5, 12, 13, 14, 16]
def s39 : List ℕ := [3, 5, 11, 12, 13, 14]
def s40 : List ℕ := [3, 12, 13, 14]
def s41 : List ℕ := [0, 6, 8, 9, 10, 18, 19]
def s42 : List ℕ := [2, 3, 4, 5, 7, 11, 12, 15, 16, 17]
def s43 : List ℕ := [2, 3, 4, 5, 12, 16, 17]
def s44 : List ℕ := [0, 6, 8, 9, 10, 15, 18, 19]
def s45 : List ℕ := [2, 4, 5, 12, 13, 16]
def s46 : List ℕ := [2, 3, 11, 12, 14]
def s47 : List ℕ := [0, 4, 5, 6, 8, 9, 10, 13, 18, 19]
def s48 : List ℕ := [2, 3, 11, 12, 13]
def s49 : List ℕ := [0, 5, 6, 8, 9, 10, 14, 18, 19]
def s50 : List ℕ := [2, 3, 4, 12, 13, 15]
def s51 : List ℕ := [2, 4, 12, 13, 14, 15]
def s52 : List ℕ := [2, 4, 11, 12, 13, 15]
def s53 : List ℕ := [0, 3, 5, 6, 8, 9, 10, 14, 18, 19]
def s54 : List ℕ := [2, 4, 11, 12, 13, 14]
def s55 : List ℕ := [0, 5, 6, 8, 9, 10, 18, 19]
def s56 : List ℕ := [2, 3, 4, 11, 12]
def s57 : List ℕ := [0, 8, 9, 10, 18, 19]
def s58 : List ℕ := [3, 4, 6, 7, 11, 12, 15]
def s59 : List ℕ := [0, 1, 2, 4, 6, 8, 9, 10, 11, 13, 15]
def s60 : List ℕ := [3, 5, 7, 12, 14, 16, 17, 18, 19]
def s61 : List ℕ := [3, 5, 6, 11, 12, 13, 14, 16]
def s62 : List ℕ := [2, 4, 6, 11, 12, 13, 15, 17]
def s63 : List ℕ := [0, 7, 8, 9, 10, 18, 19]
def s64 : List ℕ := [3, 5, 7, 12, 14, 16, 17, 18]
def s65 : List ℕ := [0, 1, 2, 4, 6, 8, 9, 10, 11, 13, 15, 19]
def s66 : List ℕ := [0, 8, 9, 10]
def s67 : List ℕ := [2, 3, 5, 6, 7, 11, 12, 14, 19]
def s68 : List ℕ := [0, 3, 5, 7, 9, 10, 11, 12, 14, 16, 17, 18]
def s69 : List ℕ := [1, 2, 4, 6, 8, 13, 15, 19]
def s70 : List ℕ := [3, 4, 5, 11, 12, 15, 16, 17]
def s71 : List ℕ := [0, 6, 7, 8, 9, 10, 19]
def s72 : List ℕ := [0, 2, 4, 8, 9, 10, 13, 15]
def s73 : List ℕ := [1, 3, 5, 7, 11, 12, 14, 16, 17, 19]
def s74 : List ℕ := [0, 1, 2, 4, 8, 13, 15]
def s75 : List ℕ := [3, 5, 7, 12, 14, 16, 17, 19]
def s76 : List ℕ := [0, 8, 9]
def s77 : List ℕ := [0, 3, 5, 7, 9, 11, 12, 14, 16, 17, 18]
def s78 : List ℕ := [0, 1, 8, 11]
def s79 : List ℕ := [2, 4, 6, 7, 12, 13, 15, 19]
def s80 : List ℕ := [1, 8, 9, 11]
def s81 : List ℕ := [1, 8, 10, 11]
def s82 : List ℕ := [0, 8]
def s83 : List ℕ := [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 19]
def s84 : List ℕ := [0, 3, 5, 7, 11, 12, 14, 16, 17, 18]
def s85 : List ℕ := [0, 1, 8, 10]
def s86 : List ℕ := [2, 4, 5, 6, 7, 11, 12, 13, 19]
def s87 : List ℕ := [2, 4, 6, 8, 10, 11, 13, 15, 18, 19]
def s88 : List ℕ := [0, 1, 3, 5, 7, 9, 12, 14, 16, 17]
def s89 : List ℕ := [1, 8, 9]
def s90 : List ℕ := [0, 2, 4, 6, 9, 10, 12, 13, 15, 18]
def s91 : List ℕ := [1, 3, 5, 7, 8, 11, 14, 16, 17, 19]
def s92 : List ℕ := [2, 3, 5, 6, 12, 13, 14, 16, 18]
def s93 : List ℕ := [0, 8, 9, 10, 19]
def s94 : List ℕ := [1, 2, 4, 6, 8, 11, 13, 15, 18]
def s95 : List ℕ := [2, 4, 6, 11, 12, 13, 15, 17, 18]
def s96 : List ℕ := [1, 2, 4, 8, 11, 13, 15, 18, 19]
def s97 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 14, 16, 17]
def s98 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 18, 19]
def s99 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13, 15, 16, 17]
def s100 : List ℕ := [1, 3, 5, 6, 8, 14, 18, 19]
def s101 : List ℕ := [1, 2, 4, 8, 13, 18, 19]
def s102 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 14]
def s103 : List ℕ := [2, 4, 5, 11, 12, 13, 15]
def s104 : List ℕ := [0, 6, 7, 8, 9, 10]
def s105 : List ℕ := [1, 3, 5, 6, 11, 12, 14, 18, 19]
def s106 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 15, 16, 17]
def s107 : List ℕ := [1, 3, 5, 6, 11, 12, 14, 18]
def s108 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 15, 16, 17, 19]
def s109 : List ℕ := [1, 2, 8, 18, 19]
def s110 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17]
def s111 : List ℕ := [1, 2, 8, 11, 13, 19]
def s112 : List ℕ := [0, 3, 4, 6, 7, 9, 10, 12, 15]
def s113 : List ℕ := [1, 2, 8, 13, 18, 19]
def s114 : List ℕ := [0, 3, 4, 5, 6, 7, 9, 10, 12, 16, 17]
def s115 : List ℕ := [0, 1, 8, 9, 11]
def s116 : List ℕ := [2, 4, 6, 7, 12, 13, 14, 15, 16, 17, 18]
def s117 : List ℕ := [1, 3, 5, 8, 11, 14, 16, 17, 18, 19]
def s118 : List ℕ := [0, 2, 4, 6, 7, 9, 10, 12, 13, 15]
def s119 : List ℕ := [2, 3, 5, 6, 7, 12, 13, 14, 18]
def s120 : List ℕ := [0, 1, 8, 11, 16, 17, 19]
def s121 : List ℕ := [0, 1, 8, 11, 16, 17]
def s122 : List ℕ := [3, 4, 6, 7, 12, 14, 15, 19]
def s123 : List ℕ := [3, 5, 6, 12, 14, 16, 18]
def s124 : List ℕ := [0, 1, 7, 8, 10, 11, 17]
def s125 : List ℕ := [0, 1, 8, 10, 11, 19]
def s126 : List ℕ := [2, 4, 6, 7, 12, 13, 14, 15, 18]
def s127 : List ℕ := [2, 4, 6, 9, 10, 12, 13, 15, 16, 17, 18, 19]
def s128 : List ℕ := [0, 1, 7, 8, 11]
def s129 : List ℕ := [1, 5, 7, 8, 11, 16, 17]
def s130 : List ℕ := [0, 2, 3, 4, 6, 9, 10, 12, 14, 15, 18, 19]
def s131 : List ℕ := [3, 4, 5, 7, 11, 12, 14, 16, 17]
def s132 : List ℕ := [3, 4, 5, 11, 12]
def s133 : List ℕ := [0, 6, 7, 8, 9, 10, 15]
def s134 : List ℕ := [1, 2, 6, 8, 18, 19]
def s135 : List ℕ := [0, 3, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17]
def s136 : List ℕ := [1, 2, 4, 6, 8, 13, 18, 19]
def s137 : List ℕ := [0, 5, 7, 8, 9, 10, 15, 16, 17]
def s138 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13, 16, 17]
def s139 : List ℕ := [0, 2, 4, 7, 9, 10, 11, 12, 13, 16, 17]
def s140 : List ℕ := [1, 3, 5, 6, 11, 12, 14, 15, 18, 19]
def s141 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 16, 17]
def s142 : List ℕ := [1, 2, 6, 8, 13, 18, 19]
def s143 : List ℕ := [1, 3, 5, 6, 11, 12, 14]
def s144 : List ℕ := [0, 1, 8, 10, 11]
def s145 : List ℕ := [2, 4, 6, 7, 12, 13, 15]
def s146 : List ℕ := [0, 2, 4, 6, 9, 10, 12, 13, 15]
def s147 : List ℕ := [1, 5, 7, 8, 11, 14, 16, 17]
def s148 : List ℕ := [2, 3, 4, 6, 12, 13, 14, 15, 18, 19]
def s149 : List ℕ := [0, 1, 5, 7, 8, 9, 11, 16, 17]
def s150 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13]
def s151 : List ℕ := [3, 5, 6, 11, 12, 14, 15, 16, 17, 18, 19]
def s152 : List ℕ := [0, 1, 6, 7, 8, 9, 18, 19]
def s153 : List ℕ := [2, 4, 5, 12, 13, 15, 16, 17]
def s154 : List ℕ := [0, 1, 8, 10, 18, 19]
def s155 : List ℕ := [3, 4, 5, 6, 7, 11, 12, 15]
def s156 : List ℕ := [0, 6, 8, 9, 18, 19]
def s157 : List ℕ := [1, 3, 5, 10, 11, 12, 13, 14, 15, 16, 17]
def s158 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 14, 18]
def s159 : List ℕ := [1, 4, 6, 8, 11, 15, 16, 17]
def s160 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 14, 19]
def s161 : List ℕ := [0, 2, 7, 9, 10, 12, 13]
def s162 : List ℕ := [1, 4, 6, 8, 11, 15, 16, 17, 18, 19]
def s163 : List ℕ := [0, 6, 8, 18, 19]
def s164 : List ℕ := [3, 4, 5, 12, 15, 16, 17]
def s165 : List ℕ := [0, 2, 3, 4, 6, 9, 10, 12, 13, 14, 15, 18]
def s166 : List ℕ := [1, 5, 7, 8, 11, 16, 17, 19]
def s167 : List ℕ := [3, 5, 6, 12, 14, 18]
def s168 : List ℕ := [1, 7, 8, 11, 16, 17]
def s169 : List ℕ := [6, 7, 8, 18, 19]
def s170 : List ℕ := [0, 1, 3, 4, 5, 9, 10, 11, 12, 13, 15, 16, 17]
def s171 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 13]
def s172 : List ℕ := [1, 5, 6, 8, 11, 14, 16, 17, 18, 19]
def s173 : List ℕ := [0, 1, 2, 8]
def s174 : List ℕ := [3, 5, 6, 12, 14, 16, 17, 18, 19]
def s175 : List ℕ := [1, 4, 8, 11, 15, 16, 17, 19]
def s176 : List ℕ := [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 18]
def s177 : List ℕ := [1, 6, 8, 11, 16, 18, 19]
def s178 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12, 14, 15, 17]
def s179 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 16, 19]
def s180 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13, 15, 18]
def s181 : List ℕ := [3, 5, 6, 12, 14, 16, 18, 19]
def s182 : List ℕ := [0, 1, 7, 8, 9, 11, 17]
def s183 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12, 15]
def s184 : List ℕ := [1, 5, 6, 8, 11, 14, 17, 18, 19]
def s185 : List ℕ := [3, 4, 12, 14, 15]
def s186 : List ℕ := [0, 1, 6, 8, 10, 11, 17, 18, 19]
def s187 : List ℕ := [1, 6, 8, 11, 17, 19]
def s188 : List ℕ := [0, 1, 2, 4, 6, 8, 9, 10, 11, 13, 18, 19]
def s189 : List ℕ := [3, 5, 7, 12, 14, 15, 16, 17]
def s190 : List ℕ := [3, 5, 6, 7, 11, 12, 14]
def s191 : List ℕ := [0, 2, 4, 8, 9, 10, 13, 19]
def s192 : List ℕ := [0, 2, 4, 8, 9, 10, 13, 17]
def s193 : List ℕ := [3, 5, 6, 7, 11, 12, 14, 15, 19]
def s194 : List ℕ := [1, 5, 6, 8, 11, 16, 18, 19]
def s195 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13]
def s196 : List ℕ := [1, 5, 6, 8, 11, 15, 17, 18, 19]
def s197 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12]
def s198 : List ℕ := [0, 2, 4, 5, 7, 9, 10, 12, 13]
def s199 : List ℕ := [1, 6, 8, 11, 16, 17, 18, 19]
def s200 : List ℕ := [3, 5, 6, 12, 14, 16, 17]
def s201 : List ℕ := [1, 2, 4, 7, 8, 9, 13, 18, 19]
def s202 : List ℕ := [0, 1, 2, 4, 8, 9, 11, 13, 15, 18, 19]
def s203 : List ℕ := [7, 8]
def s204 : List ℕ := [0, 1, 3, 5, 6, 9, 11, 12, 14, 16, 17]
def s205 : List ℕ := [1, 2, 5, 6, 8, 13, 18, 19]
def s206 : List ℕ := [0, 3, 4, 7, 9, 10, 11, 12, 14, 15, 16, 17]
def s207 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 17, 18, 19]
def s208 : List ℕ := [3, 5, 6, 12, 14, 16]
def s209 : List ℕ := [2, 3, 4, 6, 12, 13, 15, 17]
def s210 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13, 17]
def s211 : List ℕ := [2, 4, 5, 6, 11, 12, 13, 17]
def s212 : List ℕ := [1, 5, 6, 8, 16, 18, 19]
def s213 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12, 13, 17]
def s214 : List ℕ := [0, 1, 7, 8]
def s215 : List ℕ := [3, 4, 5, 6, 11, 12, 17]
def s216 : List ℕ := [0, 8, 9, 18, 19]
def s217 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 15]
def s218 : List ℕ := [3, 5, 6, 12, 14, 17]
def s219 : List ℕ := [0, 7, 8, 18, 19]
def s220 : List ℕ := [2, 4, 6, 9, 10, 11, 12, 13, 15, 17]
def s221 : List ℕ := [1, 8, 9, 11, 18, 19]
def s222 : List ℕ := [0, 2, 4, 6, 7, 10, 12, 13, 15]
def s223 : List ℕ := [5, 6, 8, 18, 19]
def s224 : List ℕ := [0, 1, 2, 4, 7, 9, 12, 13, 14, 15, 16, 17]
def s225 : List ℕ := [3, 5, 12, 14, 15, 16]
def s226 : List ℕ := [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19]
def s227 : List ℕ := [0, 2, 8, 9, 10]
def s228 : List ℕ := [1, 2, 5, 6, 8, 14, 18, 19]
def s229 : List ℕ := [0, 3, 4, 7, 9, 10, 12, 13, 15, 16, 17]
def s230 : List ℕ := [1, 2, 7, 8, 18, 19]
def s231 : List ℕ := [3, 4, 6, 11, 12, 13, 15, 17]
def s232 : List ℕ := [1, 3, 5, 6, 11, 12, 14, 15, 16, 18, 19]
def s233 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 17]
def s234 : List ℕ := [3, 5, 11, 12, 14, 15]
def s235 : List ℕ := [0, 2, 4, 6, 7, 8, 9, 10, 13, 17]
def s236 : List ℕ := [1, 3, 5, 9, 11, 12, 14]
def s237 : List ℕ := [0, 2, 4, 6, 7, 8, 10, 13, 15]
def s238 : List ℕ := [1, 3, 5, 10, 11, 12, 14]
def s239 : List ℕ := [0, 2, 4, 6, 7, 8, 9, 13, 15, 16, 17]
def s240 : List ℕ := [1, 8, 11, 17, 18, 19]
def s241 : List ℕ := [0, 3, 5, 7, 9, 10, 11, 12, 14, 15, 17]
def s242 : List ℕ := [1, 2, 4, 6, 8, 13, 16, 18, 19]
def s243 : List ℕ := [1, 2, 4, 8, 13, 16, 18, 19]
def s244 : List ℕ := [0, 3, 5, 6, 7, 9, 10, 12, 14, 15, 17]
def s245 : List ℕ := [3, 5, 8, 14, 18, 19]
def s246 : List ℕ := [0, 1, 2, 4, 6, 7, 12, 13, 15, 16, 17]
def s247 : List ℕ := [1, 6, 8, 11, 17, 18, 19]
def s248 : List ℕ := [0, 2, 3, 4, 5, 7, 9, 10, 12, 15, 16]
def s249 : List ℕ := [0, 3, 6, 7, 9, 10, 12, 14, 15, 17]
def s250 : List ℕ := [1, 2, 4, 5, 8, 13, 18, 19]
def s251 : List ℕ := [1, 6, 8, 17, 18, 19]
def s252 : List ℕ := [0, 2, 4, 5, 7, 9, 10, 12, 13, 15, 16]
def s253 : List ℕ := [0, 6, 7, 9, 10, 12, 15]
def s254 : List ℕ := [1, 2, 4, 5, 8, 11, 13, 18, 19]
def s255 : List ℕ := [3, 4, 6, 12, 15, 16]
def s256 : List ℕ := [1, 2, 6, 8, 13, 15, 18, 19]
def s257 : List ℕ := [0, 3, 4, 5, 7, 9, 10, 12, 16, 17]
def s258 : List ℕ := [1, 3, 4, 6, 8, 11, 15, 18, 19]
def s259 : List ℕ := [0, 2, 5, 7, 9, 10, 12, 13, 14, 16, 17]
def s260 : List ℕ := [1, 3, 4, 6, 8, 15, 18, 19]
def s261 : List ℕ := [1, 2, 6, 8, 15, 18, 19]
def s262 : List ℕ := [0, 3, 4, 5, 7, 9, 10, 11, 12, 16, 17]
def s263 : List ℕ := [0, 4, 5, 7, 8, 9, 10, 16, 17, 18]
def s264 : List ℕ := [0, 8, 9, 19]
def s265 : List ℕ := [2, 4, 6, 7, 12, 13, 15, 17, 18]
def s266 : List ℕ := [2, 4, 5, 11, 12, 13, 15, 16, 17]
def s267 : List ℕ := [0, 7, 8, 9, 19]
def s268 : List ℕ := [3, 5, 7, 11, 12, 14, 16, 17, 19]
def s269 : List ℕ := [0, 2, 8, 9, 10, 11, 13]
def s270 : List ℕ := [2, 3, 5, 6, 11, 12, 13, 14]
def s271 : List ℕ := [2, 4, 6, 11, 12, 13, 15, 16]
def s272 : List ℕ := [3, 4, 6, 8, 15, 18, 19]
def s273 : List ℕ := [0, 1, 2, 5, 7, 9, 12, 13, 14, 16, 17]
def s274 : List ℕ := [0, 2, 3, 4, 6, 9, 10, 12, 15, 18, 19]
def s275 : List ℕ := [3, 4, 6, 12, 13, 15, 18, 19]
def s276 : List ℕ := [0, 1, 5, 7, 8, 9, 11, 14, 16, 17]
def s277 : List ℕ := [1, 3, 5, 11, 12, 14, 16, 17, 18, 19]
def s278 : List ℕ := [0, 2, 4, 6, 7, 8, 9, 10, 13, 15]
def s279 : List ℕ := [0, 1, 2, 5, 8, 11, 13, 14, 16, 17]
def s280 : List ℕ := [3, 4, 6, 7, 12, 15, 19]
def s281 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 16, 18, 19]
def s282 : List ℕ := [0, 2, 4, 5, 9, 10, 12, 13, 16, 17]
def s283 : List ℕ := [1, 7, 8, 11]
def s284 : List ℕ := [0, 2, 9, 10, 12, 13]
def s285 : List ℕ := [1, 5, 8, 14, 16, 17, 19]
def s286 : List ℕ := [0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 15]
def s287 : List ℕ := [0, 2, 7, 8, 9, 10, 13, 16, 17]
def s288 : List ℕ := [1, 3, 4, 6, 8, 11, 14, 15, 18, 19]
def s289 : List ℕ := [0, 2, 5, 7, 9, 10, 12, 13, 16, 17]
def s290 : List ℕ := [0, 2, 5, 7, 9, 10, 12, 16, 17]
def s291 : List ℕ := [1, 4, 6, 8, 11, 14, 15, 18, 19]
def s292 : List ℕ := [1, 5, 8, 11, 14, 16, 18, 19]
def s293 : List ℕ := [0, 2, 3, 4, 6, 7, 9, 10, 12, 15]
def s294 : List ℕ := [1, 3, 6, 8, 11, 14, 15, 18, 19]
def s295 : List ℕ := [0, 2, 4, 5, 7, 9, 10, 12, 13, 16, 17]
def s296 : List ℕ := [1, 3, 6, 8, 11, 14, 17, 18, 19]
def s297 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 13, 16, 17]
def s298 : List ℕ := [1, 3, 4, 6, 11, 12, 15, 18]
def s299 : List ℕ := [0, 2, 5, 7, 8, 9, 10, 13, 14, 16, 17, 19]
def s300 : List ℕ := [3, 4, 6, 11, 12, 15, 18, 19]
def s301 : List ℕ := [1, 2, 5, 7, 8, 13, 14, 16, 17]
def s302 : List ℕ := [2, 4, 5, 6, 8, 13, 18, 19]
def s303 : List ℕ := [0, 1, 3, 7, 9, 11, 12, 14, 16, 17]
def s304 : List ℕ := [0, 4, 5, 7, 9, 10, 12, 13, 16, 17]
def s305 : List ℕ := [1, 2, 3, 6, 8, 15, 18, 19]
def s306 : List ℕ := [1, 3, 4, 6, 11, 12, 15]
def s307 : List ℕ := [0, 2, 5, 7, 8, 9, 10, 13, 14, 16, 17]
def s308 : List ℕ := [1, 3, 4, 11, 12, 15]
def s309 : List ℕ := [0, 2, 5, 6, 8, 9, 10, 13, 14, 18, 19]
def s310 : List ℕ := [1, 5, 8, 11, 14, 18, 19]
def s311 : List ℕ := [1, 5, 6, 8, 18, 19]
def s312 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 13, 14, 16, 17]
def s313 : List ℕ := [1, 3, 4, 11, 12]
def s314 : List ℕ := [0, 2, 5, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19]
def s315 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 13, 15, 16, 17]
def s316 : List ℕ := [1, 4, 6, 8, 11, 14, 18, 19]
def s317 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 15, 17, 19]
def s318 : List ℕ := [1, 3, 5, 6, 11, 12, 14, 17, 18]
def s319 : List ℕ := [0, 2, 4, 7, 8, 9, 10, 13, 15, 19]
def s320 : List ℕ := [0, 2, 4, 7, 9, 10, 12, 13, 15, 19]
def s321 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 16, 18]
def s322 : List ℕ := [0, 2, 3, 6, 7, 9, 10, 12, 19]
def s323 : List ℕ := [1, 4, 8, 11, 14, 15]
def s324 : List ℕ := [5, 7, 8, 16, 17, 18, 19]
def s325 : List ℕ := [0, 4, 6, 7, 9, 10, 12, 15]
def s326 : List ℕ := [1, 2, 3, 8, 11, 18, 19]
def s327 : List ℕ := [3, 4, 12, 13, 14, 15]
def s328 : List ℕ := [0, 1, 5, 6, 8, 18, 19]
def s329 : List ℕ := [0, 1, 8, 9, 11, 14, 19]
def s330 : List ℕ := [2, 3, 4, 6, 7, 12, 15, 17, 18]
def s331 : List ℕ := [3, 6, 7, 12, 14, 18, 19]
def s332 : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 15, 16, 17]
def s333 : List ℕ := [0, 2, 4, 5, 7, 9, 10, 12, 13, 17]
def s334 : List ℕ := [1, 3, 6, 8, 11, 14, 16, 18, 19]
def s335 : List ℕ := [1, 2, 6, 8, 13, 14, 16, 18, 19]
def s336 : List ℕ := [3, 4, 5, 12, 15]
def s337 : List ℕ := [3, 5, 12, 14, 15, 16, 17]
def s338 : List ℕ := [0, 3, 5, 7, 9, 11, 12, 14, 15, 16, 17]
def s339 : List ℕ := [1, 7, 8, 19]
def s340 : List ℕ := [0, 2, 4, 5, 9, 10, 12, 13, 14, 16, 17]
def s341 : List ℕ := [0, 3, 5, 7, 11, 12, 14, 15, 16, 17]
def s342 : List ℕ := [1, 3, 9, 11, 12, 14]
def s343 : List ℕ := [0, 2, 4, 5, 6, 8, 10, 13, 18, 19]
def s344 : List ℕ := [0, 1, 7, 8, 11, 14]
def s345 : List ℕ := [0, 6, 8, 9, 15, 18, 19]
def s346 : List ℕ := [3, 4, 12, 14]
def s347 : List ℕ := [1, 6, 8, 16, 18, 19]
def s348 : List ℕ := [0, 2, 3, 4, 9, 10, 12, 14]
def s349 : List ℕ := [1, 2, 4, 6, 8, 15, 18, 19]
def s350 : List ℕ := [0, 3, 5, 7, 9, 12, 13, 14, 16, 17]
def s351 : List ℕ := [0, 3, 5, 7, 11, 12, 13, 14, 16, 17]
def s352 : List ℕ := [3, 5, 7, 11, 12, 16, 17, 18]
def s353 : List ℕ := [0, 2, 4, 8, 9, 10, 13, 14]
def s354 : List ℕ := [5, 7, 11, 12, 14, 16, 17, 18, 19]
def s355 : List ℕ := [0, 2, 3, 8, 9, 10, 13]
def s356 : List ℕ := [3, 12, 14, 15, 16, 17]
def s357 : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 19]
def s358 : List ℕ := [1, 3, 9, 11, 12, 13, 14]
def s359 : List ℕ := [0, 4, 6, 8, 15, 18, 19]
def s360 : List ℕ := [1, 2, 4, 5, 6, 8, 13, 18, 19]
def s361 : List ℕ := [0, 3, 7, 11, 12, 14, 15, 16, 17]
def s362 : List ℕ := [1, 3, 4, 6, 11, 12, 15, 18, 19]
def s363 : List ℕ := [0, 2, 5, 7, 8, 9, 10, 14, 16, 17]
def s364 : List ℕ := [3, 4, 6, 12, 13, 14, 15]
def s365 : List ℕ := [0, 1, 5, 7, 8, 11, 16, 17, 19]
def s366 : List ℕ := [1, 5, 6, 8, 11, 18, 19]
def s367 : List ℕ := [0, 2, 7, 9, 10, 12, 13, 16, 17]
def s368 : List ℕ := [0, 2, 7, 9, 10, 12, 16, 17]
def s369 : List ℕ := [1, 5, 8, 11, 16, 18, 19]
def s370 : List ℕ := [0, 2, 4, 6, 7, 9, 10, 12, 13, 15, 17]
def s371 : List ℕ := [1, 4, 5, 6, 8, 11, 15, 18, 19]
def s372 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12, 13, 14, 15, 16, 17]
def s373 : List ℕ := [3, 5, 6, 7, 12, 14]
def s374 : List ℕ := [0, 1, 2, 4, 8, 11, 13, 15, 18, 19]
def s375 : List ℕ := [0, 2, 3, 5, 6, 9, 10, 12, 14, 18, 19]
def s376 : List ℕ := [0, 2, 3, 5, 6, 9, 10, 12, 14]
def s377 : List ℕ := [1, 7, 8, 11, 16, 17, 18, 19]
def s378 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 18]
def s379 : List ℕ := [5, 8, 14, 16, 19]
def s380 : List ℕ := [0, 2, 4, 6, 7, 9, 10, 11, 12, 13, 15, 18]
def s381 : List ℕ := [1, 4, 6, 8, 11, 15, 17, 19]
def s382 : List ℕ := [0, 2, 7, 9, 10, 12]
def s383 : List ℕ := [1, 4, 5, 6, 8, 11, 13, 17, 18, 19]
def s384 : List ℕ := [1, 2, 5, 8, 14, 16, 19]
def s385 : List ℕ := [0, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15]
def s386 : List ℕ := [0, 2, 3, 4, 7, 9, 10, 12, 13, 14, 18]
def s387 : List ℕ := [1, 6, 8, 11, 15, 17, 19]
def s388 : List ℕ := [1, 3, 5, 8, 14, 16, 19]
def s389 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 14]
def s390 : List ℕ := [1, 4, 6, 8, 11, 13, 15, 17, 18, 19]
def s391 : List ℕ := [0, 2, 7, 9, 10, 12, 13, 17]
def s392 : List ℕ := [1, 3, 4, 6, 8, 11, 14, 15, 16, 18, 19]
def s393 : List ℕ := [3, 5, 12, 14, 15]
def s394 : List ℕ := [0, 1, 6, 7, 8, 9, 11, 16]
def s395 : List ℕ := [0, 2, 3, 5, 7, 9, 10, 12, 14, 17]
def s396 : List ℕ := [1, 4, 6, 8, 11, 13, 15, 16, 18, 19]
def s397 : List ℕ := [5, 8, 14, 18, 19]
def s398 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 15, 16, 17]
def s399 : List ℕ := [0, 2, 7, 9, 10, 12, 17]
def s400 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 14, 17]
def s401 : List ℕ := [1, 6, 8, 11, 15, 16, 18, 19]
def s402 : List ℕ := [0, 1, 5, 6, 8, 9, 11, 16, 18, 19]
def s403 : List ℕ := [3, 4, 11, 12, 15]
def s404 : List ℕ := [0, 2, 5, 6, 8, 9, 10, 13, 14, 16, 18, 19]
def s405 : List ℕ := [1, 5, 8, 14, 18, 19]
def s406 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 13, 17]
def s407 : List ℕ := [1, 7, 8, 11, 19]
def s408 : List ℕ := [2, 4, 6, 12, 13, 15, 17, 18]
def s409 : List ℕ := [0, 1, 7, 8, 9, 11]
def s410 : List ℕ := [5, 8, 14, 16, 17, 18, 19]
def s411 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 15]
def s412 : List ℕ := [0, 2, 4, 5, 9, 10, 12, 13, 16]
def s413 : List ℕ := [0, 2, 4, 5, 9, 10, 12, 13, 14]
def s414 : List ℕ := [2, 3, 5, 6, 12, 13, 14, 16, 18, 19]
def s415 : List ℕ := [0, 2, 5, 7, 8, 9, 10, 13, 16, 17]
def s416 : List ℕ := [1, 3, 4, 6, 11, 12, 14, 15, 18, 19]
def s417 : List ℕ := [7, 8, 16, 17]
def s418 : List ℕ := [0, 1, 3, 5, 6, 10, 11, 12, 14, 18, 19]
def s419 : List ℕ := [1, 3, 5, 11, 12, 14, 16, 18, 19]
def s420 : List ℕ := [0, 3, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17]
def s421 : List ℕ := [0, 2, 5, 7, 9, 10, 12, 14, 16, 17]
def s422 : List ℕ := [0, 2, 5, 7, 9, 10, 11, 12, 14, 16, 17]
def s423 : List ℕ := [3, 4, 6, 11, 12, 13, 15, 18]
def s424 : List ℕ := [3, 5, 12, 14, 16, 17, 18, 19]
def s425 : List ℕ := [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15]
def s426 : List ℕ := [0, 2, 8, 9, 10, 17]
def s427 : List ℕ := [3, 4, 5, 6, 7, 11, 12, 16, 19]
def s428 : List ℕ := [3, 4, 6, 12, 14, 15, 17, 18]
def s429 : List ℕ := [1, 5, 6, 8, 11, 14, 15, 18, 19]
def s430 : List ℕ := [3, 5, 12, 13, 14, 16]
def s431 : List ℕ := [0, 4, 6, 8, 9, 15, 18, 19]
def s432 : List ℕ := [0, 1, 7, 8, 17]
def s433 : List ℕ := [3, 5, 6, 11, 12, 14, 16, 18]
def s434 : List ℕ := [0, 1, 2, 5, 7, 9, 12, 14, 16, 17]
def s435 : List ℕ := [0, 2, 3, 5, 9, 10, 12, 13, 14, 16, 17]
def s436 : List ℕ := [1, 3, 4, 11, 12, 13, 15]
def s437 : List ℕ := [0, 2, 5, 6, 7, 8, 9, 10, 14, 16]
def s438 : List ℕ := [2, 4, 6, 12, 13, 14, 15]
def s439 : List ℕ := [0, 1, 5, 7, 8, 9, 11, 16, 17, 19]
def s440 : List ℕ := [0, 2, 3, 9, 10, 12]
def s441 : List ℕ := [1, 4, 5, 7, 8, 11, 13, 16, 17, 19]
def s442 : List ℕ := [1, 8, 11, 16, 17]
def s443 : List ℕ := [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 19]
def s444 : List ℕ := [1, 7, 8, 11, 17, 18, 19]
def s445 : List ℕ := [3, 4, 6, 8, 14, 15, 18, 19]
def s446 : List ℕ := [0, 1, 2, 5, 7, 9, 12, 16, 17]
def s447 : List ℕ := [0, 2, 6, 8, 9, 10, 15, 17, 18, 19]
def s448 : List ℕ := [3, 4, 11, 12, 14, 15]
def s449 : List ℕ := [1, 2, 5, 7, 8, 16, 17, 19]
def s450 : List ℕ := [0, 2, 5, 6, 8, 9, 10, 17, 18, 19]
def s451 : List ℕ := [3, 5, 6, 7, 12, 14, 18]
def s452 : List ℕ := [0, 2, 4, 8, 9, 10, 13, 15, 16, 17, 19]
def s453 : List ℕ := [2, 4, 6, 11, 12, 13, 15, 17, 18, 19]
def s454 : List ℕ := [1, 7, 8, 11, 17]
def s455 : List ℕ := [0, 2, 7, 8, 9, 10, 11, 13]
def s456 : List ℕ := [3, 5, 6, 12, 14, 17, 18, 19]
def s457 : List ℕ := [0, 2, 7, 9, 10, 12, 13, 18]
def s458 : List ℕ := [1, 4, 6, 8, 11, 14, 15, 17, 19]
def s459 : List ℕ := [1, 2, 8, 9, 13]
def s460 : List ℕ := [3, 4, 6, 12, 14, 15, 17, 18, 19]
def s461 : List ℕ := [1, 6, 8, 11, 17]
def s462 : List ℕ := [0, 2, 4, 5, 7, 9, 10, 12, 13, 15, 16, 19]
def s463 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 17]
def s464 : List ℕ := [1, 4, 8, 11, 13, 15, 16, 17]
def s465 : List ℕ := [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 19]
def s466 : List ℕ := [1, 4, 8, 11, 13, 15, 17, 19]
def s467 : List ℕ := [0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 16]
def s468 : List ℕ := [0, 2, 3, 7, 9, 10, 12, 13, 14]
def s469 : List ℕ := [1, 3, 5, 6, 8, 11, 14, 16]
def s470 : List ℕ := [0, 2, 5, 6, 7, 8, 9, 10, 14]
def s471 : List ℕ := [0, 2, 5, 7, 9, 10, 12, 13, 15, 16, 17]
def s472 : List ℕ := [0, 1, 2, 5, 6, 8, 9, 11, 13, 16, 18, 19]
def s473 : List ℕ := [1, 5, 8, 11, 13, 14, 16, 17, 18, 19]
def s474 : List ℕ := [1, 5, 8, 11, 13, 14, 16]
def s475 : List ℕ := [0, 2, 3, 4, 6, 7, 9, 10, 12, 15, 19]
def s476 : List ℕ := [1, 8, 11, 13, 14]
def s477 : List ℕ := [0, 2, 3, 4, 5, 6, 7, 9, 10, 12]
def s478 : List ℕ := [0, 5, 7, 9, 10, 12, 13, 14, 16, 17]
def s479 : List ℕ := [1, 2, 3, 4, 6, 8, 15, 18, 19]
def s480 : List ℕ := [3, 5, 6, 11, 12, 13, 14, 15, 18, 19]
def s481 : List ℕ := [0, 1, 7, 8, 9, 10, 16, 17]
def s482 : List ℕ := [3, 4, 6, 7, 11, 12, 13, 15]
def s483 : List ℕ := [0, 2, 5, 8, 9, 10, 14, 16, 17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub1 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c30 : x7 ∉ s42)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∈ s35)
    (c29 : x10 ∈ s41)
    (c40 : x10 ∈ s57)
    (c8 : x11 ∉ s14)
    (c35 : x15 ∉ s50)
    (c36 : x15 ∉ s51)
    (c37 : x15 ∉ s52)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c31 : x17 ∉ s43) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c41 : x7 ∈ s58
  exact fin M s57 [10] s58 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c40, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c41, hx7⟩])
  by_cases c42 : x6 ∈ s59
  exact fin M s59 [6] s60 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c42, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s60 [s4, s6, s12, s36, s42, s58] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c43 : x6 ∈ s61
  exact fin M s57 [10] s61 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c40, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c43, hx6⟩])
  by_cases c44 : x6 ∈ s62
  exact fin M s63 [10] s62 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s57 s63 [s1] 10 1 2 c40 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c44, hx6⟩])
  by_cases c45 : x7 ∈ s64
  exact fin M s65 [6] s64 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s65 [s59, s61, s62] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c45, hx7⟩])
  by_cases c46 : x10 ∈ s66
  exact fin M s66 [10] s67 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c46, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s67 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c47 : x10 ∈ s68
  exact fin M s69 [6] s68 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s69 [s59, s61, s62] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c47, hx10⟩])
  by_cases c48 : x17 ∈ s70
  exact fin M s71 [10] s70 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s57 s71 [s1, s66, s68] 10 1 2 c40 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c48, hx17⟩])
  by_cases c49 : x15 ∈ s72
  exact fin M s72 [15] s73 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c49, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s73 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c50 : x15 ∈ s74
  exact fin M s74 [15] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c50, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c51 : x9 ∈ s76
  exact fin M s76 [9] s67 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c51, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s67 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c52 : x9 ∈ s77
  exact fin M s69 [6] s77 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s69 [s59, s61, s62] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c52, hx9⟩])
  by_cases c53 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c53, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c54 : x11 ∈ s80
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c54, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c55 : x11 ∈ s81
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c55, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c56 : x0 ∈ s82
  exact fin M s82 [0] s83 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c56, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s83 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c57 : x0 ∈ s84
  exact fin M s69 [6] s84 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s69 [s59, s61, s62] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c57, hx0⟩])
  by_cases c58 : x1 ∈ s85
  exact fin M s85 [1] s86 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c58, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s86 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c59 : x8 ∈ s87
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c59, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s88 [s19, s85] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩])
  by_cases c60 : x1 ∈ s89
  exact fin M s89 [1] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c60, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c61 : x18 ∈ s90
  exact fin M s91 [11] s90 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s91 [s14, s78, s80, s81] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c61, hx18⟩])
  by_cases c62 : x18 ∈ s92
  exact fin M s93 [10] s92 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s57 s93 [s1, s66, s68] 10 1 2 c40 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c62, hx18⟩])
  by_cases c63 : x18 ∈ s94
  exact fin M s94 [18] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c63, hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s58, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  exact fin M s93 [10] s95 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s57 s93 [s1, s66, s68] 10 1 2 c40 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s95 [s90, s92, s94] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub2 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c20 : x2 ∉ s29)
    (c38 : x4 ∉ s54)
    (c39 : x4 ∉ s56)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c30 : x7 ∉ s42)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∈ s35)
    (c29 : x10 ∈ s41)
    (c40 : x10 ∉ s57)
    (c8 : x11 ∉ s14)
    (c35 : x15 ∉ s50)
    (c36 : x15 ∉ s51)
    (c37 : x15 ∉ s52)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c31 : x17 ∉ s43) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c64 : x17 ∈ s70
  exact fin M s71 [10] s70 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s71 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c64, hx17⟩])
  by_cases c65 : x15 ∈ s96
  exact fin M s96 [15] s97 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c65, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s97 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c66 : x11 ∈ s98
  exact fin M s98 [11] s99 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c66, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s99 [s50, s51, s52, s96] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c67 : x1 ∈ s100
  exact fin M s100 [1] s99 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c67, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s99 [s50, s51, s52, s96] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c68 : x4 ∈ s101
  exact fin M s101 [4] s102 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c68, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s102 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c69 : x5 ∈ s103
  exact fin M s104 [10] s103 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s104 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c69, hx5⟩])
  by_cases c70 : x19 ∈ s105
  exact fin M s106 [15] s105 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s106 [s50, s51, s52, s96] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c70, hx19⟩])
  by_cases c71 : x18 ∈ s107
  exact fin M s108 [15] s107 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s108 [s50, s51, s52, s96] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c71, hx18⟩])
  by_cases c72 : x2 ∈ s109
  exact fin M s109 [2] s110 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c72, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s110 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c73 : x13 ∈ s111
  exact fin M s111 [13] s112 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c73, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s112 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c74 : x13 ∈ s113
  exact fin M s113 [13] s114 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c74, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s114 [s1, s57] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c75 : x11 ∈ s115
  by_cases c76 : x7 ∈ s116
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c75, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c76, hx7⟩])
  by_cases c77 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c77, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s36, s42, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s115 s80 [s14, s98, s78] 11 2 12 c75 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c78 : x11 ∈ s117
  by_cases c79 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, c78, hx11⟩, ⟨x17, c79, hx17⟩]) (by simp)
  by_cases c80 : x7 ∈ s119
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s117 s120 [s14, s98, s115] 11 2 12 c78 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s37, s43, s70, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c80, hx7⟩])
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s117 s121 [s14, s98, s115] 11 2 12 c78 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s121 [s16, s17, s18, s37, s43, s70, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s122 [s4, s6, s12, s36, s42, s119] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c81 : x18 ∈ s123
  exact fin M s124 [11] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s124 [s14, s98, s115, s117] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c81, hx18⟩])
  by_cases c82 : x11 ∈ s125
  by_cases c83 : x7 ∈ s126
  exact fin M s125 [11] s126 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c82, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c83, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s125 s81 [s14, s98, s115, s117] 11 2 12 c82 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s42, s126] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c84 : x19 ∈ s127
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s128 [s14, s98, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c84, hx19⟩])
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s98, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s130 [s105, s127] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub3 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c95 : x1 ∉ s100)
    (c20 : x2 ∉ s29)
    (c90 : x2 ∉ s134)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c98 : x3 ∉ s48)
    (c91 : x4 ∉ s136)
    (c92 : x4 ∉ s56)
    (c93 : x4 ∉ s54)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c89 : x5 ∉ s132)
    (c99 : x6 ∉ s143)
    (c100 : x6 ∈ s65)
    (c103 : x6 ∈ s59)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c87 : x7 ∉ s131)
    (c101 : x7 ∉ s64)
    (c104 : x7 ∉ s60)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c8 : x11 ∉ s14)
    (c94 : x11 ∉ s98)
    (c102 : x11 ∉ s78)
    (c85 : x13 ∉ s111)
    (c97 : x13 ∉ s142)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c88 : x17 ∉ s43)
    (c96 : x19 ∉ s140) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c105 : x11 ∈ s115
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c105, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s116 [s4, s6, s12, s36, s131, s64, s60] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c106 : x11 ∈ s144
  exact fin M s144 [11] s145 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c106, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s145 [s4, s6, s12, s36, s131, s64, s60] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c107 : x6 ∈ s146
  exact fin M s147 [11] s146 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s147 [s14, s98, s78, s115, s144] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c107, hx6⟩])
  by_cases c108 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s98, s78, s115, s144] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c108, hx19⟩])
  by_cases c109 : x19 ∈ s148
  exact fin M s149 [11] s148 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s149 [s14, s98, s78, s115, s144] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c109, hx19⟩])
  by_cases c110 : x4 ∈ s150
  exact fin M s150 [4] s151 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c110, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s151 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c111 : x11 ∈ s128
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c111, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s127 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c112 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s117 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c112, hx17⟩]) (by simp)
  by_cases c113 : x17 ∈ s121
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s121 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c113, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s122 [s4, s6, s12, s36, s131, s64, s60] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c114 : x1 ∈ s152
  exact fin M s152 [1] s153 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c114, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s153 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c115 : x1 ∈ s154
  exact fin M s154 [1] s155 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c115, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s155 [s4, s6, s12, s36, s131, s64, s60] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c116 : x9 ∈ s156
  exact fin M s156 [9] s157 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c116, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s157 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c117 : x5 ∈ s158
  exact fin M s159 [6, 11] s158 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s59 s159 [s143, s146] 6 7 18 c103 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s159 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c117, hx5⟩])
  by_cases c118 : x5 ∈ s160
  exact fin M s159 [6, 11] s160 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s59 s159 [s143, s146] 6 7 18 c103 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s159 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c118, hx5⟩])
  by_cases c119 : x13 ∈ s161
  exact fin M s162 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s162 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c119, hx13⟩])
  by_cases c120 : x0 ∈ s163
  exact fin M s163 [0] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c120, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c121 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s166 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c121, hx18⟩])
  by_cases c122 : x18 ∈ s167
  exact fin M s168 [11] s167 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s168 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c122, hx18⟩])
  by_cases c123 : x8 ∈ s87
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c123, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s88 [s19, s100, s152, s154] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩])
  by_cases c124 : x8 ∈ s169
  exact fin M s169 [8] s170 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c124, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s170 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c125 : x3 ∈ s171
  exact fin M s172 [11] s171 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s172 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c125, hx3⟩])
  by_cases c126 : x2 ∈ s173
  exact fin M s173 [2] s58 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c126, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s58 [s4, s6, s12, s36, s131, s64, s60] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c127 : x15 ∈ s72
  exact fin M s72 [15] s174 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c127, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s174 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c128 : x15 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s175 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, c128, hx15⟩, ⟨x17, (pick x17 (List.range 20) s175 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  by_cases c129 : x11 ∈ s177
  by_cases c130 : x15 ∈ s178
  exact fin M s177 [11] s178 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c129, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c130, hx15⟩])
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s59 s179 [s143, s146] 6 7 18 c103 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 s177 s179 [s14, s98, s78, s115, s144, s128] 11 2 12 c129 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s180 [s72, s175, s178] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c131 : x19 ∈ s181
  exact fin M s182 [11] s181 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s182 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c131, hx19⟩])
  by_cases c132 : x15 ∈ s183
  exact fin M s184 [11] s183 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s184 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c132, hx15⟩])
  by_cases c133 : x15 ∈ s185
  exact fin M s186 [11] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s186 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c133, hx15⟩])
  exact fin M s187 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s59 s187 [s143, s146] 6 7 18 c103 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s187 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s180 [s72, s175, s183, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub4 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c91 : x4 ∉ s136)
    (c92 : x4 ∉ s56)
    (c93 : x4 ∉ s54)
    (c136 : x4 ∈ s188)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c87 : x7 ∉ s131)
    (c101 : x7 ∉ s64)
    (c8 : x11 ∉ s14)
    (c94 : x11 ∉ s98)
    (c102 : x11 ∉ s78)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c88 : x17 ∉ s43)
    (c96 : x19 ∉ s140) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c137 : x7 ∈ s189
  exact fin M s188 [4] s189 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c136, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c137, hx7⟩])
  by_cases c138 : x7 ∈ s190
  exact fin M s191 [4] s190 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s188 s191 [s136, s56, s54] 4 5 15 c136 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c138, hx7⟩])
  by_cases c139 : x17 ∈ s192
  exact fin M s192 [4, 17] s193 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 s188 s192 [s136, s56, s54] 4 5 15 c136 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x17, c139, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s193 [s4, s6, s12, s36, s131, s64, s189, s190] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c140 : x11 ∈ s80
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c140, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s64, s189, s190] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c141 : x11 ∈ s81
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c141, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s64, s189, s190] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c142 : x11 ∈ s194
  exact fin M s194 [11] s195 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c142, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s188 s195 [s136, s56, s54] 4 5 15 c136 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c143 : x11 ∈ s196
  exact fin M s196 [11] s197 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c143, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s188 s197 [s136, s56, s54] 4 5 15 c136 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c144 : x19 ∈ s127
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s128 [s14, s98, s78, s80, s81, s194, s196] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c144, hx19⟩])
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s98, s78, s80, s81, s194, s196] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s130 [s140, s127] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub5 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c6 : x0 ∉ s10)
    (c135 : x0 ∉ s84)
    (c12 : x1 ∉ s19)
    (c95 : x1 ∉ s100)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c98 : x3 ∉ s48)
    (c91 : x4 ∉ s136)
    (c92 : x4 ∉ s56)
    (c93 : x4 ∉ s54)
    (c136 : x4 ∉ s188)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c89 : x5 ∉ s132)
    (c99 : x6 ∉ s143)
    (c100 : x6 ∈ s65)
    (c103 : x6 ∉ s59)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c87 : x7 ∉ s131)
    (c101 : x7 ∉ s64)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c134 : x9 ∉ s77)
    (c8 : x11 ∉ s14)
    (c94 : x11 ∉ s98)
    (c102 : x11 ∉ s78)
    (c85 : x13 ∉ s111)
    (c97 : x13 ∉ s142)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c88 : x17 ∉ s43)
    (c96 : x19 ∉ s140) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c145 : x11 ∈ s115
  by_cases c146 : x7 ∈ s116
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c145, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c146, hx7⟩])
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s115 s80 [s14, s98, s78] 11 2 12 c145 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s64, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c147 : x11 ∈ s144
  by_cases c148 : x7 ∈ s145
  exact fin M s144 [11] s145 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c147, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c148, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s144 s81 [s14, s98, s78, s115] 11 2 12 c147 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s64, s145] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c149 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s98, s78, s115, s144] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c149, hx19⟩])
  by_cases c150 : x19 ∈ s148
  exact fin M s149 [11] s148 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s149 [s14, s98, s78, s115, s144] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c150, hx19⟩])
  by_cases c151 : x4 ∈ s150
  exact fin M s150 [4] s151 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c151, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s151 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c152 : x11 ∈ s128
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c152, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s127 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c153 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s117 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c153, hx17⟩]) (by simp)
  by_cases c154 : x17 ∈ s121
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s121 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c154, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s122 [s4, s6, s12, s36, s131, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c155 : x1 ∈ s152
  exact fin M s152 [1] s153 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c155, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s153 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c156 : x9 ∈ s156
  exact fin M s156 [9] s157 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c156, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s157 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c157 : x13 ∈ s161
  exact fin M s162 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s162 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c157, hx13⟩])
  by_cases c158 : x0 ∈ s163
  exact fin M s163 [0] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c158, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c159 : x5 ∈ s198
  exact fin M s199 [11] s198 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s199 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c159, hx5⟩])
  by_cases c160 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s166 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c160, hx18⟩])
  by_cases c161 : x18 ∈ s167
  exact fin M s168 [11] s167 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s168 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c161, hx18⟩])
  by_cases c162 : x8 ∈ s169
  exact fin M s169 [8] s170 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c162, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s170 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c163 : x3 ∈ s171
  exact fin M s172 [11] s171 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s172 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c163, hx3⟩])
  by_cases c164 : x15 ∈ s72
  exact fin M s72 [15] s174 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c164, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s174 [s140, s130, s148] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c165 : x15 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s175 [s14, s98, s78, s115, s144, s128] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, c165, hx15⟩, ⟨x17, (pick x17 (List.range 20) s175 [s16, s17, s18, s37, s43, s117, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  by_cases c166 : x11 ∈ s177
  by_cases c167 : x15 ∈ s178
  exact fin M s177 [11] s178 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c166, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c167, hx15⟩])
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s65 s179 [s143, s59] 6 7 18 c100 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 s177 s179 [s14, s98, s78, s115, s144, s128] 11 2 12 c166 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s180 [s72, s175, s178] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c168 : x19 ∈ s181
  exact fin M s182 [11] s181 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s182 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c168, hx19⟩])
  by_cases c169 : x15 ∈ s183
  exact fin M s184 [11] s183 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s184 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c169, hx15⟩])
  by_cases c170 : x15 ∈ s185
  exact fin M s186 [11] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s186 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c170, hx15⟩])
  exact fin M s187 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s65 s187 [s143, s59] 6 7 18 c100 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s187 [s14, s98, s78, s115, s144, s128, s177] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s180 [s72, s175, s183, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub6 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c95 : x1 ∉ s100)
    (c20 : x2 ∉ s29)
    (c90 : x2 ∉ s134)
    (c91 : x4 ∉ s136)
    (c92 : x4 ∉ s56)
    (c93 : x4 ∉ s54)
    (c171 : x4 ∉ s191)
    (c172 : x4 ∉ s201)
    (c176 : x4 ∈ s207)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c89 : x5 ∉ s132)
    (c99 : x6 ∉ s143)
    (c100 : x6 ∉ s65)
    (c177 : x6 ∉ s208)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c87 : x7 ∉ s131)
    (c5 : x8 ∉ s8)
    (c174 : x8 ∉ s203)
    (c2 : x9 ∉ s3)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∈ s35)
    (c29 : x10 ∉ s41)
    (c86 : x10 ∈ s44)
    (c8 : x11 ∉ s14)
    (c94 : x11 ∉ s98)
    (c178 : x11 ∉ s128)
    (c173 : x15 ∉ s202)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c88 : x17 ∉ s43)
    (c96 : x19 ∉ s140) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c179 : x11 ∈ s194
  exact fin M s194 [11] s210 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c179, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s210 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c180 : x1 ∈ s154
  exact fin M s154 [1] s211 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c180, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s211 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c181 : x1 ∈ s212
  exact fin M s212 [1] s213 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c181, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s213 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c182 : x1 ∈ s214
  exact fin M s214 [1] s215 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c182, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s215 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c183 : x9 ∈ s216
  exact fin M s216 [9] s62 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c183, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s62 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c184 : x15 ∈ s217
  exact fin M s217 [15] s218 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c184, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s218 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c185 : x8 ∈ s87
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c185, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s88 [s19, s100, s154, s212, s214] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩])
  by_cases c186 : x0 ∈ s219
  exact fin M s219 [0] s220 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c186, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s220 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c187 : x11 ∈ s221
  exact fin M s221 [11] s222 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c187, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s222 [s10, s219] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩])
  by_cases c188 : x15 ∈ s185
  exact fin M s186 [11] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s186 [s14, s98, s128, s194, s221] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c188, hx15⟩])
  by_cases c189 : x8 ∈ s223
  exact fin M s223 [8] s224 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c189, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s224 [s202, s217, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c190 : x16 ∈ s225
  exact fin M s226 [4] s225 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s226 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c190, hx16⟩])
  by_cases c191 : x2 ∈ s227
  exact fin M s227 [2] s215 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c191, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s215 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c192 : x2 ∈ s228
  exact fin M s228 [2] s229 [10, 15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c192, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s44 s229 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x15, (pick x15 (List.range 20) s229 [s202, s217, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c193 : x2 ∈ s230
  exact fin M s230 [2] s231 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c193, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s231 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c194 : x19 ∈ s232
  exact fin M s233 [4] s232 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s233 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c194, hx19⟩])
  by_cases c195 : x5 ∈ s234
  exact fin M s235 [4] s234 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s235 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c195, hx5⟩])
  by_cases c196 : x5 ∈ s236
  exact fin M s237 [0] s236 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s237 [s10, s219] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c196, hx5⟩])
  by_cases c197 : x5 ∈ s238
  exact fin M s239 [9] s238 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s239 [s3, s216] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c197, hx5⟩])
  by_cases c198 : x18 ∈ s107
  exact fin M s108 [15] s107 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s108 [s202, s217, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c198, hx18⟩])
  by_cases c199 : x18 ∈ s123
  exact fin M s233 [4] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s207 s233 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c199, hx18⟩])
  by_cases c200 : x11 ∈ s125
  by_cases c201 : x7 ∈ s126
  exact fin M s125 [11] s126 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c200, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c201, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s125 s81 [s14, s98, s128, s194, s221] 11 2 12 c200 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s126] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c202 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s166 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c202, hx18⟩])
  by_cases c203 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c203, hx19⟩])
  by_cases c204 : x19 ∈ s148
  exact fin M s149 [11] s148 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s149 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c204, hx19⟩])
  by_cases c205 : x17 ∈ s240
  exact fin M s240 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s240 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c205, hx17⟩]) (by simp)
  by_cases c206 : x17 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s175 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s175 [s202, s217, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c206, hx17⟩]) (by simp)
  by_cases c207 : x7 ∈ s193
  exact fin M s192 [4, 17] s193 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 s207 s192 [s136, s56, s54, s191, s201] 4 5 15 c176 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x17, (pick x17 (List.range 20) s192 [s16, s17, s18, s37, s43, s240, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c207, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s120 [s14, s98, s128, s194, s221, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s37, s43, s240, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s36, s131, s193] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub7 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x12 : ℕ) (hx12 : x12 ∈ M.getD 12 []) (hb12 : x12 < 20 ∧ x12 ≠ 12) (hxa12 : x12 ≠ 2) (hxb12 : x12 ≠ 3)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c12 : x1 ∉ s19)
    (c95 : x1 ∉ s100)
    (c91 : x4 ∉ s136)
    (c92 : x4 ∉ s56)
    (c93 : x4 ∉ s54)
    (c171 : x4 ∉ s191)
    (c172 : x4 ∉ s201)
    (c176 : x4 ∉ s207)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c89 : x5 ∉ s132)
    (c99 : x6 ∉ s143)
    (c100 : x6 ∉ s65)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c87 : x7 ∉ s131)
    (c5 : x8 ∉ s8)
    (c174 : x8 ∉ s203)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∈ s35)
    (c29 : x10 ∉ s41)
    (c86 : x10 ∈ s44)
    (c8 : x11 ∉ s14)
    (c94 : x11 ∉ s98)
    (c22 : x12 ∉ s33)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c173 : x15 ∉ s202)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c88 : x17 ∉ s43) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c208 : x5 ∈ s241
  exact fin M s242 [4] s241 [5, 10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s242 [s136, s56, s54, s191, s201, s207] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, c208, hx5⟩, ⟨x10, (pick x10 s44 s241 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c209 : x16 ∈ s243
  exact fin M s243 [4, 16] s244 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 (List.range 20) s243 [s136, s56, s54, s191, s201, s207] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x16, c209, hx16⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s244 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c210 : x8 ∈ s245
  exact fin M s245 [5, 8] s246 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, (pick x5 (List.range 20) s245 [s24, s26, s39, s132, s241] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩, ⟨x8, c210, hx8⟩]) (by simp)
  by_cases c211 : x11 ∈ s247
  exact fin M s247 [11] s248 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c211, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s248 [s20, s22, s23, s38, s243] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c212 : x14 ∈ s249
  exact fin M s250 [5] s249 [10, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s250 [s24, s26, s39, s132, s241] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s44 s249 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x14, c212, hx14⟩])
  by_cases c213 : x1 ∈ s251
  exact fin M s251 [1] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c213, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s38, s243] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c214 : x12 ∈ s253
  exact fin M s254 [5] s253 [10, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s254 [s24, s26, s39, s132, s241] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s44 s253 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x12, c214, hx12⟩])
  by_cases c215 : x11 ∈ s182
  by_cases c216 : x6 ∈ s255
  exact fin M s182 [11] s255 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c215, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c216, hx6⟩])
  by_cases c217 : x11 ∈ s128
  exact fin M s128 [11] s209 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c217, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s209 [s143, s65, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c218 : x7 ∈ s116
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s182 s115 [s14, s98, s247, s128] 11 2 12 c215 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c218, hx7⟩])
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s182 s80 [s14, s98, s247, s128] 11 2 12 c215 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c219 : x11 ∈ s125
  by_cases c220 : x7 ∈ s126
  exact fin M s125 [11] s126 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c219, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c220, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s125 s81 [s14, s98, s247, s182] 11 2 12 c219 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s131, s126] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c221 : x15 ∈ s178
  exact fin M s177 [11] s178 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s177 [s14, s98, s247, s182, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c221, hx15⟩])
  by_cases c222 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s117 [s14, s98, s247, s182, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c222, hx17⟩]) (by simp)
  by_cases c223 : x17 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s175 [s14, s98, s247, s182, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s175 [s202, s178] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c223, hx17⟩]) (by simp)
  by_cases c224 : x7 ∈ s122
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s121 [s14, s98, s247, s182, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s121 [s16, s17, s18, s37, s43, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c224, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s120 [s14, s98, s247, s182, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s37, s43, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s36, s131, s122] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub8 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c231 : x9 ∈ s264)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c232 : x7 ∈ s265
  exact fin M s264 [9] s265 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c231, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c232, hx7⟩])
  by_cases c233 : x9 ∈ s76
  exact fin M s76 [9] s67 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c233, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s67 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c234 : x17 ∈ s266
  exact fin M s267 [9] s266 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s267 [s3, s76] 9 1 10 c231 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c234, hx17⟩])
  by_cases c235 : x2 ∈ s227
  exact fin M s227 [2] s268 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c235, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s268 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c236 : x13 ∈ s269
  exact fin M s269 [13] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c236, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c237 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c237, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c238 : x11 ∈ s80
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c238, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c239 : x11 ∈ s81
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c239, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c240 : x6 ∈ s59
  exact fin M s59 [6] s60 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c240, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s60 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c241 : x6 ∈ s270
  exact fin M s216 [9] s270 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c231 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c241, hx6⟩])
  by_cases c242 : x6 ∈ s271
  exact fin M s216 [9] s271 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c231 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c242, hx6⟩])
  by_cases c243 : x6 ∈ s62
  exact fin M s216 [9] s62 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c231 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c243, hx6⟩])
  by_cases c244 : x1 ∈ s85
  exact fin M s85 [1] s86 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c244, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s86 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c245 : x1 ∈ s89
  exact fin M s89 [1] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c245, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c246 : x8 ∈ s87
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c246, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s88 [s19, s260, s85, s89] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩])
  by_cases c247 : x8 ∈ s272
  exact fin M s272 [8] s273 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c247, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s273 [s111, s256, s269] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c248 : x19 ∈ s274
  exact fin M s147 [11] s274 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s147 [s14, s258, s78, s80, s81] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c248, hx19⟩])
  by_cases c249 : x19 ∈ s275
  exact fin M s276 [11] s275 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s276 [s14, s258, s78, s80, s81] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c249, hx19⟩])
  by_cases c250 : x17 ∈ s277
  exact fin M s278 [] s277 [17, 19] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x17, c250, hx17⟩, ⟨x19, (pick x19 (List.range 20) s277 [s274, s275] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c251 : x13 ∈ s279
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, c251, hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s37, s266, s277] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s280 [s4, s6, s12, s36, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c252 : x11 ∈ s281
  exact fin M s281 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c252, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s161 [s111, s256, s269, s279] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c253 : x11 ∈ s162
  exact fin M s162 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c253, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s161 [s111, s256, s269, s279] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c254 : x17 ∈ s282
  exact fin M s283 [11] s282 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s78, s80, s81, s281, s162] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c254, hx17⟩])
  by_cases c255 : x13 ∈ s284
  exact fin M s283 [11] s284 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s78, s80, s81, s281, s162] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c255, hx13⟩])
  by_cases c256 : x1 ∈ s285
  exact fin M s285 [1, 17] s286 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c256, hx1⟩, ⟨x17, (pick x17 (List.range 20) s285 [s16, s17, s18, s37, s266, s277, s282] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  by_cases c257 : x19 ∈ s105
  exact fin M s287 [13] s105 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s287 [s111, s256, s269, s279, s284] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c257, hx19⟩])
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s128 [s14, s258, s78, s80, s81, s281, s162] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s127 [s274, s275, s105] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub9 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∈ s115) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c259 : x7 ∈ s116
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c258, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c259, hx7⟩])
  by_cases c260 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c260, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s36, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s115 s80 [s14, s258, s78] 11 2 12 c258 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub10 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c268 : x6 ∉ s146)
    (c281 : x6 ∉ s306)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∈ s288)
    (c282 : x15 ∉ s99)
    (c283 : x15 ∉ s308)
    (c290 : x15 ∈ s202)
    (c266 : x18 ∉ s90)
    (c276 : x18 ∉ s298)
    (c264 : x19 ∉ s274)
    (c265 : x19 ∉ s275)
    (c277 : x19 ∉ s300) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c291 : x6 ∈ s200
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c290, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c291, hx6⟩])
  by_cases c292 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s146, s306, s200] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s117, s14, s179, s258, s288, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c292, hx15⟩])
  by_cases c293 : x18 ∈ s123
  exact fin M s317 [15] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s317 [s99, s308, s180] 15 5 6 c290 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c293, hx18⟩])
  by_cases c294 : x18 ∈ s318
  exact fin M s319 [15] s318 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s319 [s99, s308, s180] 15 5 6 c290 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c294, hx18⟩])
  by_cases c295 : x15 ∈ s320
  exact fin M s321 [11, 18] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s321, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x18, (pick x18 (List.range 20) s321 [s90, s298, s123, s318] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c295, hx15⟩])
  by_cases c296 : x19 ∈ s174
  exact fin M s72 [15] s174 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s72 [s99, s308, s180, s320] 15 5 6 c290 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c296, hx19⟩])
  exact fin M s106 [15] s105 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s106 [s99, s308, s180, s320] 15 5 6 c290 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s105 [s274, s275, s300, s174] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub11 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c285 : x1 ∉ s251)
    (c286 : x1 ∉ s311)
    (c301 : x1 ∉ s328)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c284 : x5 ∉ s310)
    (c302 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c5 : x8 ∉ s8)
    (c263 : x8 ∉ s169)
    (c278 : x8 ∉ s302)
    (c279 : x8 ∉ s272)
    (c298 : x8 ∉ s324)
    (c303 : x8 ∈ s87)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∈ s288)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c270 : x13 ∉ s289)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c273 : x14 ∉ s294)
    (c274 : x14 ∉ s296)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c304 : x1 ∈ s88
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c303, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c304, hx1⟩])
  by_cases c305 : x7 ∈ s86
  exact fin M s85 [1] s86 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s85 [s19, s260, s251, s311, s328, s88] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c305, hx7⟩])
  by_cases c306 : x7 ∈ s155
  exact fin M s154 [1] s155 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s154 [s19, s260, s251, s311, s328, s88] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c306, hx7⟩])
  by_cases c307 : x14 ∈ s329
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s329, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c307, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s36, s86, s155] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c308 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s332 [s16, s17, s18, s37, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s36, s86, s155] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c308, hx14⟩])
  by_cases c309 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c309, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub12 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c285 : x1 ∉ s251)
    (c286 : x1 ∉ s311)
    (c301 : x1 ∉ s328)
    (c287 : x4 ∉ s138)
    (c288 : x4 ∉ s313)
    (c310 : x4 ∈ s136)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c284 : x5 ∉ s310)
    (c302 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c2 : x9 ∉ s3)
    (c231 : x9 ∉ s264)
    (c300 : x9 ∉ s156)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∈ s288)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c270 : x13 ∉ s289)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c273 : x14 ∉ s294)
    (c274 : x14 ∉ s296)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c272 : x16 ∉ s292)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c311 : x17 ∈ s337
  exact fin M s136 [4] s337 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c310, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c311, hx17⟩])
  by_cases c312 : x9 ∈ s338
  exact fin M s136 [4] s338 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c310, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c312, hx9⟩])
  by_cases c313 : x16 ∈ s225
  exact fin M s226 [4] s225 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s136 s226 [s138, s313] 4 5 15 c310 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c313, hx16⟩])
  by_cases c314 : x7 ∈ s189
  exact fin M s188 [4] s189 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s136 s188 [s138, s313] 4 5 15 c310 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c314, hx7⟩])
  by_cases c315 : x1 ∈ s339
  exact fin M s339 [1] s340 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c315, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s340 [s16, s17, s18, s37, s117, s337] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c316 : x0 ∈ s341
  exact fin M s136 [4] s341 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c310, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c316, hx0⟩])
  by_cases c317 : x14 ∈ s342
  exact fin M s343 [0] s342 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s343 [s10, s341] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c317, hx14⟩])
  by_cases c318 : x17 ∈ s279
  by_cases c319 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, c318, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c319, hx7⟩])
  by_cases c320 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 s279 s332 [s16, s17, s18, s37, s117, s337] 17 6 7 c318 hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s36, s189, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c320, hx14⟩])
  by_cases c321 : x14 ∈ s329
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s329, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c321, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s36, s189, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c322 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s342, s331, s329] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c322, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s342, s331, s329] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c323 : x14 ∈ s344
  exact fin M s344 [11, 14] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s344, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c323, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s117, s337, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c324 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s342, s344] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c324, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s342, s344] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub13 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x12 : ℕ) (hx12 : x12 ∈ M.getD 12 []) (hb12 : x12 < 20 ∧ x12 ≠ 12) (hxa12 : x12 ≠ 2) (hxb12 : x12 ≠ 3)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c285 : x1 ∉ s251)
    (c286 : x1 ∉ s311)
    (c301 : x1 ∉ s328)
    (c326 : x1 ∉ s347)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c271 : x2 ∉ s290)
    (c327 : x2 ∈ s349)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c230 : x3 ∉ s48)
    (c267 : x3 ∉ s171)
    (c275 : x3 ∉ s297)
    (c289 : x3 ∉ s315)
    (c297 : x3 ∉ s322)
    (c287 : x4 ∉ s138)
    (c288 : x4 ∉ s313)
    (c310 : x4 ∉ s136)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c284 : x5 ∉ s310)
    (c302 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c2 : x9 ∉ s3)
    (c231 : x9 ∉ s264)
    (c300 : x9 ∉ s156)
    (c325 : x9 ∉ s345)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∈ s288)
    (c22 : x12 ∉ s33)
    (c280 : x12 ∉ s304)
    (c299 : x12 ∉ s325)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c270 : x13 ∉ s289)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c273 : x14 ∉ s294)
    (c274 : x14 ∉ s296)
    (c282 : x15 ∉ s99)
    (c283 : x15 ∉ s308)
    (c290 : x15 ∉ s202)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c328 : x9 ∈ s350
  exact fin M s349 [2] s350 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c327, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c328, hx9⟩])
  by_cases c329 : x0 ∈ s351
  exact fin M s349 [2] s351 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c327, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c329, hx0⟩])
  by_cases c330 : x17 ∈ s279
  by_cases c331 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, c330, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c331, hx7⟩])
  by_cases c332 : x3 ∈ s352
  exact fin M s353 [4] s352 [3, 7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s353 [s138, s313, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x3, c332, hx3⟩, ⟨x7, (pick x7 (List.range 20) s352 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c333 : x12 ∈ s354
  exact fin M s355 [3] s354 [7, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, (pick x3 (List.range 20) s355 [s28, s31, s48, s171, s297, s315, s322, s352] 3 4 14 (List.mem_range.2 hb3.1) hb3.2 hxa3 hxb3 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx3⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s354 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x12, c333, hx12⟩])
  by_cases c334 : x14 ∈ s329
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s329, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c334, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c335 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 s279 s332 [s16, s17, s18, s37, s117] 17 6 7 c330 hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c335, hx14⟩])
  by_cases c336 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c336, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c337 : x14 ∈ s344
  exact fin M s344 [11, 14] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s344, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c337, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c338 : x1 ∈ s152
  exact fin M s152 [1] s153 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c338, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s153 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c339 : x0 ∈ s163
  exact fin M s163 [0] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c339, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c340 : x5 ∈ s236
  exact fin M s237 [0] s236 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s237 [s10, s351, s163] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c340, hx5⟩])
  by_cases c341 : x0 ∈ s343
  by_cases c342 : x14 ∈ s342
  exact fin M s343 [0] s342 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c341, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c342, hx14⟩])
  by_cases c343 : x17 ∈ s356
  exact fin M s357 [] s356 [14, 15, 17] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x14, (pick x14 (List.range 20) s356 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩, ⟨x15, (pick x15 (List.range 20) s356 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c343, hx17⟩])
  by_cases c344 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c344, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s236, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c345 : x14 ∈ s358
  exact fin M s359 [0] s358 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s359 [s10, s351, s163, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c345, hx14⟩])
  exact fin M s360 [] s361 [0, 14, 15] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x0, (pick x0 (List.range 20) s361 [s10, s351, s163, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩, ⟨x14, (pick x14 (List.range 20) s361 [s27, s40, s46, s294, s296, s344, s358] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩, ⟨x15, (pick x15 (List.range 20) s361 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub14 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x12 : ℕ) (hx12 : x12 ∈ M.getD 12 []) (hb12 : x12 < 20 ∧ x12 ≠ 12) (hxa12 : x12 ≠ 2) (hxb12 : x12 ≠ 3)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c285 : x1 ∉ s251)
    (c286 : x1 ∉ s311)
    (c301 : x1 ∉ s328)
    (c326 : x1 ∉ s347)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c271 : x2 ∉ s290)
    (c327 : x2 ∉ s349)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c230 : x3 ∉ s48)
    (c267 : x3 ∉ s171)
    (c275 : x3 ∉ s297)
    (c289 : x3 ∉ s315)
    (c297 : x3 ∉ s322)
    (c287 : x4 ∉ s138)
    (c288 : x4 ∉ s313)
    (c310 : x4 ∉ s136)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c284 : x5 ∉ s310)
    (c302 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∈ s288)
    (c22 : x12 ∉ s33)
    (c280 : x12 ∉ s304)
    (c299 : x12 ∉ s325)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c270 : x13 ∉ s289)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c273 : x14 ∉ s294)
    (c274 : x14 ∉ s296)
    (c282 : x15 ∉ s99)
    (c283 : x15 ∉ s308)
    (c290 : x15 ∉ s202)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117)
    (c264 : x19 ∉ s274)
    (c265 : x19 ∉ s275)
    (c277 : x19 ∉ s300) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c346 : x19 ∈ s362
  exact fin M s363 [2] s362 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s363 [s29, s261, s290, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c346, hx19⟩])
  by_cases c347 : x17 ∈ s279
  by_cases c348 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, c347, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c348, hx7⟩])
  by_cases c349 : x3 ∈ s352
  exact fin M s353 [4] s352 [3, 7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s353 [s138, s313, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x3, c349, hx3⟩, ⟨x7, (pick x7 (List.range 20) s352 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c350 : x12 ∈ s354
  exact fin M s355 [3] s354 [7, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, (pick x3 (List.range 20) s355 [s28, s31, s48, s171, s297, s315, s322, s352] 3 4 14 (List.mem_range.2 hb3.1) hb3.2 hxa3 hxb3 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx3⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s354 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x12, c350, hx12⟩])
  by_cases c351 : x14 ∈ s329
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s329, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c351, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c352 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 s279 s332 [s16, s17, s18, s37, s117] 17 6 7 c347 hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c352, hx14⟩])
  by_cases c353 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c353, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c354 : x14 ∈ s344
  exact fin M s344 [11, 14] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s344, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c354, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c355 : x1 ∈ s152
  exact fin M s152 [1] s153 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c355, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s153 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c356 : x0 ∈ s163
  exact fin M s163 [0] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c356, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s164 [s16, s17, s18, s37, s117, s279] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c357 : x5 ∈ s236
  exact fin M s237 [0] s236 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s237 [s10, s163] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c357, hx5⟩])
  by_cases c358 : x0 ∈ s343
  by_cases c359 : x14 ∈ s342
  exact fin M s343 [0] s342 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c358, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c359, hx14⟩])
  by_cases c360 : x17 ∈ s356
  exact fin M s357 [] s356 [14, 15, 17] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x14, (pick x14 (List.range 20) s356 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩, ⟨x15, (pick x15 (List.range 20) s356 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c360, hx17⟩])
  by_cases c361 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s334, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c361, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s40, s46, s294, s296, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s39, s310, s238, s236, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c362 : x14 ∈ s358
  exact fin M s359 [0] s358 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s359 [s10, s163, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c362, hx14⟩])
  exact fin M s360 [] s361 [0, 14, 15] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x0, (pick x0 (List.range 20) s361 [s10, s163, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩, ⟨x14, (pick x14 (List.range 20) s361 [s27, s40, s46, s294, s296, s344, s358] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩, ⟨x15, (pick x15 (List.range 20) s361 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub15 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c268 : x6 ∉ s146)
    (c365 : x6 ∉ s364)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∉ s288)
    (c367 : x11 ∈ s366)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c266 : x18 ∉ s90)
    (c364 : x18 ∉ s165)
    (c264 : x19 ∉ s274)
    (c265 : x19 ∉ s275)
    (c363 : x19 ∉ s130) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c368 : x13 ∈ s367
  exact fin M s366 [11] s367 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c367, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c368, hx13⟩])
  by_cases c369 : x2 ∈ s368
  exact fin M s366 [11] s368 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c367, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c369, hx2⟩])
  by_cases c370 : x18 ∈ s298
  exact fin M s299 [13] s298 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s299 [s111, s256, s367] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c370, hx18⟩])
  by_cases c371 : x16 ∈ s369
  exact fin M s369 [11, 16] s370 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s366 s369 [s14, s258, s115, s288] 11 2 12 c367 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x16, c371, hx16⟩]) (by simp)
  by_cases c372 : x19 ∈ s300
  exact fin M s301 [13] s300 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s301 [s111, s256, s367] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c372, hx19⟩])
  by_cases c373 : x14 ∈ s312
  exact fin M s371 [11] s312 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s366 s371 [s14, s258, s115, s288] 11 2 12 c367 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c373, hx14⟩])
  by_cases c374 : x15 ∈ s372
  exact fin M s366 [11] s372 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c367, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c374, hx15⟩])
  by_cases c375 : x15 ∈ s308
  exact fin M s309 [13] s308 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s309 [s111, s256, s367] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c375, hx15⟩])
  by_cases c376 : x7 ∈ s373
  exact fin M s374 [15] s373 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s374 [s372, s308] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c376, hx7⟩])
  by_cases c377 : x6 ∈ s200
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s202 [s372, s308] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c377, hx6⟩])
  by_cases c378 : x6 ∈ s306
  exact fin M s307 [13] s306 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s307 [s111, s256, s367] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c378, hx6⟩])
  by_cases c379 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s146, s364, s200, s306] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 s366 s179 [s14, s258, s115, s288] 11 2 12 c367 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c379, hx15⟩])
  by_cases c380 : x18 ∈ s123
  exact fin M s317 [15] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s317 [s372, s308, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c380, hx18⟩])
  by_cases c381 : x18 ∈ s318
  exact fin M s319 [15] s318 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s319 [s372, s308, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c381, hx18⟩])
  by_cases c382 : x15 ∈ s320
  exact fin M s321 [11, 18] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s366 s321 [s14, s258, s115, s288] 11 2 12 c367 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x18, (pick x18 (List.range 20) s321 [s90, s165, s298, s123, s318] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c382, hx15⟩])
  by_cases c383 : x19 ∈ s174
  exact fin M s72 [15] s174 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s72 [s372, s308, s180, s320] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c383, hx19⟩])
  exact fin M s106 [15] s105 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s106 [s372, s308, s180, s320] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s105 [s274, s275, s130, s300, s174] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub16 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c366 : x4 ∉ s346)
    (c393 : x4 ∉ s313)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c391 : x5 ∉ s198)
    (c268 : x6 ∉ s146)
    (c365 : x6 ∉ s364)
    (c389 : x6 ∉ s306)
    (c390 : x6 ∉ s376)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c5 : x8 ∉ s8)
    (c263 : x8 ∉ s169)
    (c392 : x8 ∉ s272)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∈ s35)
    (c29 : x10 ∉ s41)
    (c86 : x10 ∉ s44)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∉ s288)
    (c367 : x11 ∉ s366)
    (c394 : x11 ∈ s182)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c385 : x13 ∉ s161)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117)
    (c266 : x18 ∉ s90)
    (c364 : x18 ∉ s165)
    (c387 : x18 ∉ s298)
    (c388 : x18 ∉ s167)
    (c264 : x19 ∉ s274)
    (c265 : x19 ∉ s275)
    (c363 : x19 ∉ s130)
    (c384 : x19 ∉ s375)
    (c386 : x19 ∉ s300) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c395 : x19 ∈ s181
  exact fin M s182 [11] s181 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c394, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c395, hx19⟩])
  by_cases c396 : x18 ∈ s123
  exact fin M s124 [11] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s182 s124 [s14, s258, s115, s288, s366] 11 2 12 c394 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c396, hx18⟩])
  by_cases c397 : x6 ∈ s255
  exact fin M s182 [11] s255 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c394, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c397, hx6⟩])
  by_cases c398 : x16 ∈ s248
  exact fin M s247 [11] s248 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s182, s247, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c398, hx16⟩])
  by_cases c399 : x16 ∈ s378
  exact fin M s187 [6, 11] s378 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s187 [s146, s364, s306, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s117, s14, s182, s187, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c399, hx16⟩])
  by_cases c400 : x8 ∈ s379
  exact fin M s379 [8, 16] s380 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x8, c400, hx8⟩, ⟨x16, (pick x16 (List.range 20) s379 [s20, s22, s23, s38, s248, s378] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by simp)
  by_cases c401 : x5 ∈ s158
  exact fin M s381 [6, 11] s158 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s381 [s146, s364, s306, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s117, s14, s182, s258, s288, s366, s381, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c401, hx5⟩])
  by_cases c402 : x2 ∈ s382
  exact fin M s383 [11] s382 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s182, s258, s288, s366, s383, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c402, hx2⟩])
  by_cases c403 : x2 ∈ s384
  exact fin M s384 [2, 16] s385 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x2, c403, hx2⟩, ⟨x16, (pick x16 (List.range 20) s384 [s20, s22, s23, s38, s248, s378] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s385 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c404 : x4 ∈ s386
  exact fin M s387 [6, 11] s386 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s387 [s146, s364, s306, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s117, s14, s182, s258, s288, s366, s387, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c404, hx4⟩])
  by_cases c405 : x1 ∈ s388
  exact fin M s388 [1, 16] s370 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c405, hx1⟩, ⟨x16, (pick x16 (List.range 20) s388 [s20, s22, s23, s38, s248, s378] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by simp)
  by_cases c406 : x14 ∈ s389
  exact fin M s390 [11] s389 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s182, s258, s288, s366, s390, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c406, hx14⟩])
  by_cases c407 : x15 ∈ s180
  exact fin M s187 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s187 [s146, s364, s306, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s117, s14, s182, s187, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c407, hx15⟩])
  by_cases c408 : x15 ∈ s185
  exact fin M s186 [11] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s182, s186, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c408, hx15⟩])
  by_cases c409 : x17 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s175, s182, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x15, (pick x15 (List.range 20) s175 [s180, s185] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c409, hx17⟩]) (by simp)
  by_cases c410 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s37, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c410, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s120, s14, s182, s258, s288, s366, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 c367 c394 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s37, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub17 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c230 : x3 ∉ s48)
    (c267 : x3 ∉ s171)
    (c366 : x4 ∉ s346)
    (c393 : x4 ∉ s313)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c391 : x5 ∉ s198)
    (c268 : x6 ∉ s146)
    (c365 : x6 ∉ s364)
    (c389 : x6 ∉ s306)
    (c390 : x6 ∉ s376)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c5 : x8 ∉ s8)
    (c263 : x8 ∉ s169)
    (c392 : x8 ∉ s272)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∈ s117)
    (c269 : x11 ∉ s288)
    (c367 : x11 ∉ s366)
    (c394 : x11 ∉ s182)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c385 : x13 ∉ s161)
    (c18 : x14 ∉ s27)
    (c28 : x14 ∉ s40)
    (c229 : x14 ∉ s46)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c262 : x17 ∉ s117) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c411 : x13 ∈ s391
  exact fin M s392 [11] s391 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s392 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c411, hx13⟩])
  by_cases c412 : x5 ∈ s393
  exact fin M s394 [11] s393 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s394 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c412, hx5⟩])
  by_cases c413 : x5 ∈ s395
  exact fin M s396 [11] s395 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s396 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c413, hx5⟩])
  by_cases c414 : x8 ∈ s397
  exact fin M s397 [5, 8] s398 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, (pick x5 (List.range 20) s397 [s24, s26, s39, s198, s393, s395] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩, ⟨x8, c414, hx8⟩]) (by simp)
  by_cases c415 : x16 ∈ s369
  exact fin M s369 [11, 16] s370 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s117 s369 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x16, c415, hx16⟩]) (by simp)
  by_cases c416 : x2 ∈ s399
  exact fin M s177 [11] s399 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s177 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c416, hx2⟩])
  by_cases c417 : x4 ∈ s210
  exact fin M s194 [11] s210 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s194 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c417, hx4⟩])
  by_cases c418 : x14 ∈ s400
  exact fin M s401 [11] s400 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s401 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c418, hx14⟩])
  by_cases c419 : x15 ∈ s178
  exact fin M s177 [11] s178 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s177 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c419, hx15⟩])
  by_cases c420 : x15 ∈ s327
  exact fin M s402 [11] s327 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s402 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c420, hx15⟩])
  by_cases c421 : x15 ∈ s403
  exact fin M s404 [13] s403 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s404 [s111, s256, s161, s391] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c421, hx15⟩])
  by_cases c422 : x1 ∈ s405
  exact fin M s405 [1, 5] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c422, hx1⟩, ⟨x5, (pick x5 (List.range 20) s405 [s24, s26, s39, s198, s393, s395] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩]) (by simp)
  by_cases c423 : x1 ∈ s251
  exact fin M s251 [1] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c423, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s38, s369] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c424 : x3 ∈ s406
  exact fin M s177 [11] s406 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s177 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c424, hx3⟩])
  by_cases c425 : x15 ∈ s175
  by_cases c426 : x17 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 s117 s175 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, c425, hx15⟩, ⟨x17, c426, hx17⟩]) (by simp)
  by_cases c427 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s161, s391] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s37, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c427, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s117 s120 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s37, s117, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s36, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c428 : x6 ∈ s179
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, c428, hx6⟩, ⟨x11, (pick x11 s117 s179 [s14, s258, s115, s288, s366, s182] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s180 [s178, s327, s403, s175] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s202 [s178, s327, s403, s175] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s200 [s146, s364, s306, s376, s179] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub18 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∉ s117)
    (c430 : x11 ∈ s125) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c431 : x7 ∈ s126
  exact fin M s125 [11] s126 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c430, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c431, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s125 s81 [s14, s258, s115, s117] 11 2 12 c430 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s36, s126] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub19 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c227 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c228 : x2 ∉ s261)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c27 : x5 ∉ s39)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c24 : x7 ∉ s36)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c231 : x9 ∉ s264)
    (c8 : x11 ∉ s14)
    (c226 : x11 ∉ s258)
    (c258 : x11 ∉ s115)
    (c261 : x11 ∉ s117)
    (c430 : x11 ∉ s125)
    (c85 : x13 ∉ s111)
    (c225 : x13 ∉ s256)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c26 : x16 ∉ s38)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c25 : x17 ∉ s37)
    (c429 : x18 ∉ s123) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c432 : x17 ∈ s282
  exact fin M s283 [11] s282 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c432, hx17⟩])
  by_cases c433 : x17 ∈ s164
  exact fin M s407 [11] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s407 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c433, hx17⟩])
  by_cases c434 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s166 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c434, hx18⟩])
  by_cases c435 : x18 ∈ s408
  exact fin M s409 [11] s408 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s409 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c435, hx18⟩])
  by_cases c436 : x7 ∈ s75
  exact fin M s94 [18] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s94 [s123, s165, s408] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c436, hx7⟩])
  by_cases c437 : x8 ∈ s410
  exact fin M s410 [8, 17] s411 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x8, c437, hx8⟩, ⟨x17, (pick x17 (List.range 20) s410 [s16, s17, s18, s37, s282, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  by_cases c438 : x16 ∈ s412
  exact fin M s283 [11] s412 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c438, hx16⟩])
  by_cases c439 : x13 ∈ s284
  exact fin M s283 [11] s284 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c439, hx13⟩])
  by_cases c440 : x18 ∈ s298
  exact fin M s299 [13] s298 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s299 [s111, s256, s284] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c440, hx18⟩])
  by_cases c441 : x8 ∈ s272
  exact fin M s272 [8] s273 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c441, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s273 [s111, s256, s284] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c442 : x5 ∈ s413
  exact fin M s283 [11] s413 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c442, hx5⟩])
  by_cases c443 : x5 ∈ s393
  exact fin M s394 [11] s393 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s394 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c443, hx5⟩])
  by_cases c444 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s129 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c444, hx19⟩])
  by_cases c445 : x19 ∈ s414
  exact fin M s409 [11] s414 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s409 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c445, hx19⟩])
  by_cases c446 : x17 ∈ s277
  exact fin M s278 [] s277 [17, 19] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x17, c446, hx17⟩, ⟨x19, (pick x19 (List.range 20) s277 [s130, s414] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c447 : x19 ∈ s127
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s128 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c447, hx19⟩])
  by_cases c448 : x2 ∈ s363
  exact fin M s363 [2] s362 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c448, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s362 [s130, s414, s127] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c449 : x13 ∈ s415
  exact fin M s415 [13] s416 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c449, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s416 [s130, s414, s127] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c450 : x19 ∈ s300
  exact fin M s301 [13] s300 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s301 [s111, s256, s284, s415] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c450, hx19⟩])
  by_cases c451 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s111, s256, s284, s415] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s37, s282, s164, s277] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c451, hx7⟩])
  by_cases c452 : x8 ∈ s417
  exact fin M s417 [8] s418 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c452, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s418 [s130, s414, s127, s300] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c453 : x16 ∈ s419
  exact fin M s278 [] s419 [16, 19] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x16, c453, hx16⟩, ⟨x19, (pick x19 (List.range 20) s419 [s130, s414, s127, s300] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c454 : x1 ∈ s285
  exact fin M s285 [1, 17] s286 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c454, hx1⟩, ⟨x17, (pick x17 (List.range 20) s285 [s16, s17, s18, s37, s282, s164, s277] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  by_cases c455 : x1 ∈ s89
  exact fin M s89 [1] s64 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c455, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s64 [s4, s6, s12, s36, s75, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c456 : x9 ∈ s350
  exact fin M s349 [2] s350 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s349 [s29, s261, s363] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c456, hx9⟩])
  by_cases c457 : x6 ∈ s65
  exact fin M s65 [6] s64 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c457, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s64 [s4, s6, s12, s36, s75, s280] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c458 : x6 ∈ s376
  exact fin M s283 [11] s376 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s283 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c458, hx6⟩])
  by_cases c459 : x6 ∈ s209
  exact fin M s128 [11] s209 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s128 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c459, hx6⟩])
  exact fin M s182 [11] s255 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s182 [s14, s258, s115, s117, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s255 [s65, s376, s209] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub20 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c462 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c460 : x2 ∉ s349)
    (c465 : x6 ∉ s306)
    (c471 : x6 ∉ s59)
    (c472 : x6 ∉ s270)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c468 : x7 ∉ s265)
    (c5 : x8 ∉ s8)
    (c2 : x9 ∉ s3)
    (c467 : x9 ∈ s264)
    (c469 : x9 ∉ s76)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c470 : x17 ∉ s266)
    (c464 : x18 ∉ s423)
    (c463 : x19 ∉ s362) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c473 : x6 ∈ s271
  exact fin M s216 [9] s271 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c473, hx6⟩])
  by_cases c474 : x6 ∈ s62
  exact fin M s216 [9] s62 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c474, hx6⟩])
  by_cases c475 : x2 ∈ s227
  exact fin M s227 [2] s268 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c475, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s268 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c476 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c476, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c477 : x11 ∈ s80
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c477, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c478 : x11 ∈ s81
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c478, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c479 : x19 ∈ s274
  exact fin M s147 [11] s274 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s147 [s14, s258, s78, s80, s81] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c479, hx19⟩])
  by_cases c480 : x19 ∈ s275
  exact fin M s276 [11] s275 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s276 [s14, s258, s78, s80, s81] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c480, hx19⟩])
  by_cases c481 : x17 ∈ s424
  exact fin M s425 [] s424 [17, 19] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x17, c481, hx17⟩, ⟨x19, (pick x19 (List.range 20) s424 [s362, s274, s275] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c482 : x11 ∈ s121
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, c482, hx11⟩, ⟨x17, (pick x17 (List.range 20) s121 [s16, s17, s18, s266, s424] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s122 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c483 : x2 ∈ s426
  exact fin M s426 [2, 17] s427 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x2, c483, hx2⟩, ⟨x17, (pick x17 (List.range 20) s426 [s16, s17, s18, s266, s424] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s427 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c484 : x18 ∈ s90
  exact fin M s91 [11] s90 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s91 [s14, s258, s78, s80, s81, s121] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c484, hx18⟩])
  by_cases c485 : x18 ∈ s94
  exact fin M s94 [18] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c485, hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c486 : x18 ∈ s428
  exact fin M s264 [9] s428 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c467, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c486, hx18⟩])
  by_cases c487 : x11 ∈ s124
  exact fin M s124 [11] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c487, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s123 [s423, s90, s94, s428] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])
  by_cases c488 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s117 [s14, s258, s78, s80, s81, s121, s124] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c488, hx17⟩]) (by simp)
  by_cases c489 : x2 ∈ s368
  exact fin M s429 [11] s368 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s429 [s14, s258, s78, s80, s81, s121, s124] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c489, hx2⟩])
  by_cases c490 : x16 ∈ s292
  exact fin M s292 [11, 16] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s292 [s14, s258, s78, s80, s81, s121, s124] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x16, c490, hx16⟩]) (by simp)
  by_cases c491 : x16 ∈ s430
  exact fin M s431 [9] s430 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s431 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c491, hx16⟩])
  by_cases c492 : x1 ∈ s432
  exact fin M s432 [1] s433 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c492, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s433 [s423, s90, s94, s428] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])
  by_cases c493 : x1 ∈ s85
  exact fin M s85 [1] s86 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c493, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s86 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c494 : x1 ∈ s89
  exact fin M s89 [1] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c494, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c495 : x8 ∈ s87
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c495, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s88 [s19, s260, s432, s85, s89] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩])
  by_cases c496 : x8 ∈ s272
  exact fin M s272 [8] s434 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c496, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s434 [s29, s349, s227, s426, s368] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩])
  by_cases c497 : x8 ∈ s169
  exact fin M s169 [8] s435 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c497, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s435 [s16, s17, s18, s266, s424, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c498 : x15 ∈ s99
  exact fin M s98 [11] s99 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s98 [s14, s258, s78, s80, s81, s121, s124] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c498, hx15⟩])
  by_cases c499 : x15 ∈ s436
  exact fin M s437 [2] s436 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s437 [s29, s349, s227, s426, s368] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c499, hx15⟩])
  by_cases c500 : x15 ∈ s317
  exact fin M s317 [15] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c500, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s123 [s423, s90, s94, s428] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])
  by_cases c501 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s306, s59, s270, s271, s62] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s179 [s14, s258, s78, s80, s81, s121, s124] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c501, hx15⟩])
  exact fin M s156 [9] s327 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s156 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s327 [s99, s436, s317, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub21 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∈ s115) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c503 : x7 ∈ s116
  exact fin M s115 [11] s116 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c502, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c503, hx7⟩])
  by_cases c504 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c504, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  exact fin M s80 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s115 s80 [s14, s258, s78] 11 2 12 c502 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s116] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub22 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∈ s125) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c506 : x7 ∈ s126
  exact fin M s125 [11] s126 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c505, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c506, hx7⟩])
  exact fin M s81 [11] s75 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s125 s81 [s14, s258, s115] 11 2 12 c505 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s75 [s4, s6, s12, s126] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub23 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c462 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c460 : x2 ∉ s349)
    (c536 : x2 ∉ s382)
    (c512 : x4 ∉ s150)
    (c518 : x4 ∉ s346)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c526 : x5 ∉ s198)
    (c465 : x6 ∉ s306)
    (c511 : x6 ∉ s146)
    (c517 : x6 ∉ s438)
    (c523 : x6 ∉ s376)
    (c532 : x6 ∉ s255)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c5 : x8 ∉ s8)
    (c527 : x8 ∉ s169)
    (c2 : x9 ∉ s3)
    (c467 : x9 ∉ s264)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∉ s35)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∈ s129)
    (c520 : x11 ∈ s168)
    (c522 : x11 ∉ s128)
    (c530 : x11 ∈ s182)
    (c529 : x13 ∉ s161)
    (c18 : x14 ∉ s27)
    (c466 : x14 ∉ s46)
    (c513 : x15 ∉ s72)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c534 : x16 ∉ s378)
    (c535 : x16 ∉ s412)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c509 : x17 ∉ s424)
    (c524 : x17 ∉ s442)
    (c464 : x18 ∉ s423)
    (c510 : x18 ∉ s90)
    (c516 : x18 ∉ s165)
    (c525 : x18 ∉ s167)
    (c533 : x18 ∉ s123)
    (c463 : x19 ∉ s362)
    (c507 : x19 ∉ s274)
    (c508 : x19 ∉ s275)
    (c515 : x19 ∉ s130)
    (c521 : x19 ∉ s375)
    (c531 : x19 ∉ s181) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c537 : x2 ∈ s384
  exact fin M s384 [2, 16] s385 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x2, c537, hx2⟩, ⟨x16, (pick x16 (List.range 20) s384 [s20, s22, s23, s378, s412] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s385 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c538 : x8 ∈ s379
  exact fin M s379 [8, 16] s380 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x8, c538, hx8⟩, ⟨x16, (pick x16 (List.range 20) s379 [s20, s22, s23, s378, s412] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by simp)
  by_cases c539 : x8 ∈ s445
  exact fin M s445 [8] s446 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c539, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s446 [s29, s349, s382, s384] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩])
  by_cases c540 : x5 ∈ s158
  exact fin M s381 [6, 11] s158 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s381 [s306, s146, s438, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s381, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c540, hx5⟩])
  by_cases c541 : x4 ∈ s313
  exact fin M s447 [2] s313 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s447 [s29, s349, s382, s384] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c541, hx4⟩])
  by_cases c542 : x4 ∈ s386
  exact fin M s387 [6, 11] s386 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s387 [s306, s146, s438, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s387, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c542, hx4⟩])
  by_cases c543 : x15 ∈ s448
  exact fin M s449 [2] s448 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s449 [s29, s349, s382, s384] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c543, hx15⟩])
  by_cases c544 : x15 ∈ s180
  exact fin M s187 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s187 [s306, s146, s438, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s187, s258, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c544, hx15⟩])
  by_cases c545 : x17 ∈ s175
  exact fin M s175 [11, 15, 17] s176 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 s168 s175 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s175 [s72, s448, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c545, hx17⟩]) (by simp)
  by_cases c546 : x15 ∈ s308
  exact fin M s450 [2] s308 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s450 [s29, s349, s382, s384] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c546, hx15⟩])
  by_cases c547 : x18 ∈ s107
  exact fin M s108 [15] s107 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s108 [s72, s448, s180, s308] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c547, hx18⟩])
  by_cases c548 : x7 ∈ s451
  exact fin M s452 [15, 17] s451 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x15, (pick x15 (List.range 20) s452 [s72, s448, s180, s308] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, (pick x17 (List.range 20) s452 [s16, s17, s18, s424, s442, s175] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c548, hx7⟩])
  by_cases c549 : x1 ∈ s388
  exact fin M s388 [1, 16] s370 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c549, hx1⟩, ⟨x16, (pick x16 (List.range 20) s388 [s20, s22, s23, s378, s412] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩]) (by simp)
  by_cases c550 : x1 ∈ s214
  exact fin M s214 [1] s453 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c550, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s453 [s362, s274, s275, s130, s375, s181] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c551 : x14 ∈ s389
  exact fin M s390 [11] s389 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s390, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c551, hx14⟩])
  by_cases c552 : x14 ∈ s40
  exact fin M s454 [11] s40 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s454, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c552, hx14⟩])
  by_cases c553 : x13 ∈ s455
  exact fin M s455 [13] s456 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c553, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s456 [s362, s274, s275, s130, s375, s181] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c554 : x13 ∈ s457
  exact fin M s458 [6, 11] s457 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s458 [s306, s146, s438, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s458, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c554, hx13⟩])
  by_cases c555 : x13 ∈ s459
  exact fin M s459 [13] s460 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c555, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s460 [s362, s274, s275, s130, s375, s181] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c556 : x6 ∈ s461
  by_cases c557 : x16 ∈ s462
  exact fin M s461 [6, 11] s462 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, c556, hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s461, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c557, hx16⟩])
  by_cases c558 : x15 ∈ s320
  exact fin M s463 [6, 11] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 s461 s463 [s306, s146, s438, s376, s255] 6 7 18 c556 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s463, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c558, hx15⟩])
  by_cases c559 : x17 ∈ s464
  exact fin M s464 [11, 15, 17] s465 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 s168 s464 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s464 [s72, s448, s180, s308, s320] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c559, hx17⟩]) (by simp)
  by_cases c560 : x7 ∈ s122
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s121 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s121 [s16, s17, s18, s424, s442, s175, s464] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c560, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s120 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s424, s442, s175, s464] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s451, s122] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c561 : x9 ∈ s77
  exact fin M s69 [6] s77 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s69 [s306, s146, s438, s376, s255, s461] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c561, hx9⟩])
  by_cases c562 : x0 ∈ s84
  exact fin M s69 [6] s84 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s69 [s306, s146, s438, s376, s255, s461] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c562, hx0⟩])
  by_cases c563 : x17 ∈ s121
  by_cases c564 : x7 ∈ s122
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s121 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c563, hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c564, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s120 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 s121 s120 [s16, s17, s18, s424, s442, s175] 17 6 7 c563 hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s451, s122] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c565 : x15 ∈ s464
  exact fin M s464 [11, 15, 17] s465 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 s168 s464 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, c565, hx15⟩, ⟨x17, (pick x17 (List.range 20) s464 [s16, s17, s18, s424, s442, s175, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)
  exact fin M s466 [11, 15, 17] s467 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s466, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x15, (pick x15 (List.range 20) s466 [s72, s448, s180, s308, s464] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, (pick x17 (List.range 20) s466 [s16, s17, s18, s424, s442, s175, s121] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub24 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x10 : ℕ) (hx10 : x10 ∈ M.getD 10 []) (hb10 : x10 < 20 ∧ x10 ≠ 10) (hxa10 : x10 ≠ 1) (hxb10 : x10 ≠ 2)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (c12 : x1 ∉ s19)
    (c462 : x1 ∉ s260)
    (c20 : x2 ∉ s29)
    (c460 : x2 ∉ s349)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c519 : x3 ∉ s440)
    (c528 : x3 ∉ s171)
    (c512 : x4 ∉ s150)
    (c518 : x4 ∉ s346)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c526 : x5 ∉ s198)
    (c465 : x6 ∉ s306)
    (c511 : x6 ∉ s146)
    (c517 : x6 ∉ s438)
    (c523 : x6 ∉ s376)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c5 : x8 ∉ s8)
    (c527 : x8 ∉ s169)
    (c1 : x10 ∉ s1)
    (c23 : x10 ∉ s35)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∈ s129)
    (c520 : x11 ∈ s168)
    (c522 : x11 ∉ s128)
    (c530 : x11 ∉ s182)
    (c529 : x13 ∉ s161)
    (c18 : x14 ∉ s27)
    (c466 : x14 ∉ s46)
    (c513 : x15 ∉ s72)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c509 : x17 ∉ s424)
    (c524 : x17 ∉ s442)
    (c464 : x18 ∉ s423)
    (c510 : x18 ∉ s90)
    (c516 : x18 ∉ s165)
    (c525 : x18 ∉ s167) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c566 : x2 ∈ s399
  exact fin M s177 [11] s399 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s177 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c566, hx2⟩])
  by_cases c567 : x5 ∈ s393
  exact fin M s394 [11] s393 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s394 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c567, hx5⟩])
  by_cases c568 : x5 ∈ s395
  exact fin M s396 [11] s395 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s396 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c568, hx5⟩])
  by_cases c569 : x8 ∈ s245
  exact fin M s245 [5, 8] s246 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, (pick x5 (List.range 20) s245 [s24, s26, s198, s393, s395] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩, ⟨x8, c569, hx8⟩]) (by simp)
  by_cases c570 : x15 ∈ s178
  exact fin M s177 [11] s178 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s177 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c570, hx15⟩])
  by_cases c571 : x15 ∈ s436
  exact fin M s437 [2] s436 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s437 [s29, s349, s399] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c571, hx15⟩])
  by_cases c572 : x16 ∈ s369
  exact fin M s369 [11, 16] s370 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s369 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x16, c572, hx16⟩]) (by simp)
  by_cases c573 : x4 ∈ s210
  exact fin M s194 [11] s210 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s194 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c573, hx4⟩])
  by_cases c574 : x14 ∈ s468
  exact fin M s177 [11] s468 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s177 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c574, hx14⟩])
  by_cases c575 : x14 ∈ s400
  exact fin M s401 [11] s400 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s401 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c575, hx14⟩])
  by_cases c576 : x1 ∈ s405
  exact fin M s405 [1, 5] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x1, c576, hx1⟩, ⟨x5, (pick x5 (List.range 20) s405 [s24, s26, s198, s393, s395] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩]) (by simp)
  by_cases c577 : x1 ∈ s251
  exact fin M s251 [1] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c577, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s369] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c578 : x3 ∈ s406
  exact fin M s177 [11] s406 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s177 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c578, hx3⟩])
  by_cases c579 : x13 ∈ s391
  exact fin M s392 [11] s391 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s392 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c579, hx13⟩])
  by_cases c580 : x15 ∈ s202
  by_cases c581 : x6 ∈ s200
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c580, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c581, hx6⟩])
  by_cases c582 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s306, s146, s438, s376, s200] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 s168 s179 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c582, hx15⟩])
  by_cases c583 : x6 ∈ s469
  exact fin M s469 [6, 11] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, c583, hx6⟩, ⟨x11, (pick x11 s168 s469 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s320 [s72, s178, s436, s180] 15 5 6 c580 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c584 : x18 ∈ s321
  exact fin M s321 [11, 18] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s321 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x18, c584, hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s320 [s72, s178, s436, s180] 15 5 6 c580 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  exact fin M s319 [15] s318 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s319 [s72, s178, s436, s180] 15 5 6 c580 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s318 [s423, s90, s165, s167, s321] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])
  by_cases c585 : x2 ∈ s228
  exact fin M s228 [2] s229 [10, 15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c585, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 (List.range 20) s229 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x15, (pick x15 (List.range 20) s229 [s72, s178, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c586 : x17 ∈ s464
  exact fin M s464 [11, 15, 17] s465 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 s168 s464 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s464 [s72, s178, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩, ⟨x17, c586, hx17⟩]) (by simp)
  by_cases c587 : x7 ∈ s122
  exact fin M s121 [11, 17] s122 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s121 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s121 [s16, s17, s18, s424, s442, s464] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c587, hx7⟩])
  exact fin M s120 [11, 17] s119 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s120 [s14, s258, s115, s125, s128, s182] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, (pick x17 (List.range 20) s120 [s16, s17, s18, s424, s442, s464] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s119 [s4, s6, s12, s122] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub25 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (c20 : x2 ∉ s29)
    (c460 : x2 ∉ s349)
    (c465 : x6 ∉ s306)
    (c511 : x6 ∉ s146)
    (c517 : x6 ∉ s438)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∈ s129)
    (c520 : x11 ∉ s168)
    (c513 : x15 ∉ s72)
    (c464 : x18 ∉ s423)
    (c510 : x18 ∉ s90)
    (c516 : x18 ∉ s165) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c588 : x2 ∈ s368
  exact fin M s366 [11] s368 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s366 [s14, s258, s115, s125, s168] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c588, hx2⟩])
  by_cases c589 : x15 ∈ s372
  exact fin M s366 [11] s372 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s366 [s14, s258, s115, s125, s168] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c589, hx15⟩])
  by_cases c590 : x6 ∈ s200
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s202 [s72, s372] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c590, hx6⟩])
  by_cases c591 : x15 ∈ s436
  exact fin M s437 [2] s436 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s437 [s29, s349, s368] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c591, hx15⟩])
  by_cases c592 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s306, s146, s438, s200] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 s129 s179 [s14, s258, s115, s125, s168] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c592, hx15⟩])
  by_cases c593 : x6 ∈ s469
  exact fin M s469 [6, 11] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, c593, hx6⟩, ⟨x11, (pick x11 s129 s469 [s14, s258, s115, s125, s168] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s320 [s72, s372, s436, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c594 : x18 ∈ s321
  exact fin M s321 [11, 18] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s129 s321 [s14, s258, s115, s125, s168] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x18, c594, hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s320 [s72, s372, s436, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  exact fin M s319 [15] s318 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s319 [s72, s372, s436, s180] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s318 [s423, s90, s165, s321] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub26 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x6 : ℕ) (hx6 : x6 ∈ M.getD 6 []) (hb6 : x6 < 20 ∧ x6 ≠ 6) (hxa6 : x6 ≠ 7) (hxb6 : x6 ≠ 18)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x18 : ℕ) (hx18 : x18 ∈ M.getD 18 []) (hb18 : x18 < 20 ∧ x18 ≠ 18) (hxa18 : x18 ≠ 7) (hxb18 : x18 ≠ 19)
    (c465 : x6 ∉ s306)
    (c511 : x6 ∉ s146)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∉ s129)
    (c513 : x15 ∉ s72)
    (c599 : x15 ∉ s229)
    (c600 : x15 ∉ s436)
    (c613 : x15 ∈ s202)
    (c464 : x18 ∉ s423)
    (c510 : x18 ∉ s90) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c614 : x6 ∈ s200
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c613, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c614, hx6⟩])
  by_cases c615 : x15 ∈ s180
  exact fin M s179 [6, 11] s180 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s179 [s306, s146, s200] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (pick x11 (List.range 20) s179 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c615, hx15⟩])
  by_cases c616 : x6 ∈ s469
  exact fin M s469 [6, 11] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, c616, hx6⟩, ⟨x11, (pick x11 (List.range 20) s469 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s320 [s72, s229, s436, s180] 15 5 6 c613 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c617 : x18 ∈ s321
  exact fin M s321 [11, 18] s320 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s321 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x18, c617, hx18⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s320 [s72, s229, s436, s180] 15 5 6 c613 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  exact fin M s319 [15] s318 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 s202 s319 [s72, s229, s436, s180] 15 5 6 c613 hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, (pick x18 (List.range 20) s318 [s423, s90, s321] 18 7 19 (List.mem_range.2 hb18.1) hb18.2 hxa18 hxb18 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx18⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub27 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x8 : ℕ) (hx8 : x8 ∈ M.getD 8 []) (hb8 : x8 < 20 ∧ x8 ≠ 8) (hxa8 : x8 ≠ 0) (hxb8 : x8 ≠ 1)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (x19 : ℕ) (hx19 : x19 ∈ M.getD 19 []) (hb19 : x19 < 20 ∧ x19 ≠ 19) (hxa19 : x19 ≠ 7) (hxb19 : x19 ≠ 8)
    (c12 : x1 ∉ s19)
    (c462 : x1 ∉ s260)
    (c611 : x1 ∉ s251)
    (c612 : x1 ∉ s311)
    (c627 : x1 ∉ s328)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c610 : x5 ∉ s310)
    (c628 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c5 : x8 ∉ s8)
    (c607 : x8 ∉ s272)
    (c608 : x8 ∉ s169)
    (c620 : x8 ∉ s324)
    (c629 : x8 ∈ s87)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∉ s129)
    (c609 : x13 ∉ s471)
    (c618 : x13 ∉ s472)
    (c18 : x14 ∉ s27)
    (c466 : x14 ∉ s46)
    (c601 : x14 ∉ s294)
    (c602 : x14 ∉ s296)
    (c624 : x14 ∉ s476)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c509 : x17 ∉ s424)
    (c596 : x17 ∉ s117)
    (c621 : x17 ∉ s473)
    (c463 : x19 ∉ s362)
    (c507 : x19 ∉ s274)
    (c508 : x19 ∉ s275) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c630 : x1 ∈ s88
  exact fin M s87 [8] s88 [1] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c629, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c630, hx1⟩])
  by_cases c631 : x7 ∈ s86
  exact fin M s85 [1] s86 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s85 [s19, s260, s251, s311, s328, s88] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c631, hx7⟩])
  by_cases c632 : x7 ∈ s155
  exact fin M s154 [1] s155 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s154 [s19, s260, s251, s311, s328, s88] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c632, hx7⟩])
  by_cases c633 : x19 ∈ s480
  exact fin M s481 [1] s480 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, (pick x1 (List.range 20) s481 [s19, s260, s251, s311, s328, s88] 1 2 11 (List.mem_range.2 hb1.1) hb1.2 hxa1 hxb1 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c633, hx19⟩])
  by_cases c634 : x14 ∈ s329
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s329 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, c634, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s86, s155] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c635 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s332 [s16, s17, s18, s424, s117, s473] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s86, s155] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c635, hx14⟩])
  by_cases c636 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s334 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s46, s294, s296, s476, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c636, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s46, s294, s296, s476, s329, s331] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sub28 (M : List (List ℕ))
    (HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (x0 : ℕ) (hx0 : x0 ∈ M.getD 0 []) (hb0 : x0 < 20 ∧ x0 ≠ 0) (hxa0 : x0 ≠ 1) (hxb0 : x0 ≠ 9)
    (x1 : ℕ) (hx1 : x1 ∈ M.getD 1 []) (hb1 : x1 < 20 ∧ x1 ≠ 1) (hxa1 : x1 ≠ 2) (hxb1 : x1 ≠ 11)
    (x2 : ℕ) (hx2 : x2 ∈ M.getD 2 []) (hb2 : x2 < 20 ∧ x2 ≠ 2) (hxa2 : x2 ≠ 3) (hxb2 : x2 ≠ 13)
    (x3 : ℕ) (hx3 : x3 ∈ M.getD 3 []) (hb3 : x3 < 20 ∧ x3 ≠ 3) (hxa3 : x3 ≠ 4) (hxb3 : x3 ≠ 14)
    (x4 : ℕ) (hx4 : x4 ∈ M.getD 4 []) (hb4 : x4 < 20 ∧ x4 ≠ 4) (hxa4 : x4 ≠ 5) (hxb4 : x4 ≠ 15)
    (x5 : ℕ) (hx5 : x5 ∈ M.getD 5 []) (hb5 : x5 < 20 ∧ x5 ≠ 5) (hxa5 : x5 ≠ 6) (hxb5 : x5 ≠ 16)
    (x7 : ℕ) (hx7 : x7 ∈ M.getD 7 []) (hb7 : x7 < 20 ∧ x7 ≠ 7) (hxa7 : x7 ≠ 0) (hxb7 : x7 ≠ 8)
    (x9 : ℕ) (hx9 : x9 ∈ M.getD 9 []) (hb9 : x9 < 20 ∧ x9 ≠ 9) (hxa9 : x9 ≠ 1) (hxb9 : x9 ≠ 10)
    (x11 : ℕ) (hx11 : x11 ∈ M.getD 11 []) (hb11 : x11 < 20 ∧ x11 ≠ 11) (hxa11 : x11 ≠ 2) (hxb11 : x11 ≠ 12)
    (x13 : ℕ) (hx13 : x13 ∈ M.getD 13 []) (hb13 : x13 < 20 ∧ x13 ≠ 13) (hxa13 : x13 ≠ 3) (hxb13 : x13 ≠ 4)
    (x14 : ℕ) (hx14 : x14 ∈ M.getD 14 []) (hb14 : x14 < 20 ∧ x14 ≠ 14) (hxa14 : x14 ≠ 4) (hxb14 : x14 ≠ 5)
    (x15 : ℕ) (hx15 : x15 ∈ M.getD 15 []) (hb15 : x15 < 20 ∧ x15 ≠ 15) (hxa15 : x15 ≠ 5) (hxb15 : x15 ≠ 6)
    (x16 : ℕ) (hx16 : x16 ∈ M.getD 16 []) (hb16 : x16 < 20 ∧ x16 ≠ 16) (hxa16 : x16 ≠ 6) (hxb16 : x16 ≠ 17)
    (x17 : ℕ) (hx17 : x17 ∈ M.getD 17 []) (hb17 : x17 < 20 ∧ x17 ≠ 17) (hxa17 : x17 ≠ 6) (hxb17 : x17 ≠ 7)
    (c6 : x0 ∉ s10)
    (c12 : x1 ∉ s19)
    (c462 : x1 ∉ s260)
    (c611 : x1 ∉ s251)
    (c612 : x1 ∉ s311)
    (c627 : x1 ∉ s328)
    (c20 : x2 ∉ s29)
    (c460 : x2 ∉ s349)
    (c595 : x2 ∉ s290)
    (c19 : x3 ∉ s28)
    (c21 : x3 ∉ s31)
    (c597 : x3 ∉ s297)
    (c605 : x3 ∉ s315)
    (c619 : x3 ∉ s322)
    (c512 : x4 ∉ s150)
    (c603 : x4 ∉ s313)
    (c604 : x4 ∉ s138)
    (c16 : x5 ∉ s24)
    (c17 : x5 ∉ s26)
    (c610 : x5 ∉ s310)
    (c628 : x5 ∉ s238)
    (c3 : x7 ∉ s4)
    (c4 : x7 ∉ s6)
    (c7 : x7 ∉ s12)
    (c2 : x9 ∉ s3)
    (c467 : x9 ∉ s264)
    (c622 : x9 ∉ s156)
    (c8 : x11 ∉ s14)
    (c461 : x11 ∉ s258)
    (c502 : x11 ∉ s115)
    (c505 : x11 ∉ s125)
    (c514 : x11 ∉ s129)
    (c609 : x13 ∉ s471)
    (c618 : x13 ∉ s472)
    (c18 : x14 ∉ s27)
    (c466 : x14 ∉ s46)
    (c601 : x14 ∉ s294)
    (c602 : x14 ∉ s296)
    (c624 : x14 ∉ s476)
    (c513 : x15 ∉ s72)
    (c599 : x15 ∉ s229)
    (c600 : x15 ∉ s436)
    (c613 : x15 ∉ s202)
    (c13 : x16 ∉ s20)
    (c14 : x16 ∉ s22)
    (c15 : x16 ∉ s23)
    (c598 : x16 ∉ s292)
    (c623 : x16 ∉ s474)
    (c9 : x17 ∉ s16)
    (c10 : x17 ∉ s17)
    (c11 : x17 ∉ s18)
    (c509 : x17 ∉ s424)
    (c596 : x17 ∉ s117)
    (c621 : x17 ∉ s473) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧ (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧ (∀ i j : ℕ, p i ≠ q j) := by
  by_cases c637 : x4 ∈ s136
  by_cases c638 : x17 ∈ s337
  exact fin M s136 [4] s337 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c637, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c638, hx17⟩])
  by_cases c639 : x9 ∈ s338
  exact fin M s136 [4] s338 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c637, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c639, hx9⟩])
  by_cases c640 : x16 ∈ s225
  exact fin M s226 [4] s225 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s136 s226 [s150, s313, s138] 4 5 15 c637 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c640, hx16⟩])
  by_cases c641 : x7 ∈ s189
  exact fin M s188 [4] s189 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 s136 s188 [s150, s313, s138] 4 5 15 c637 hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c641, hx7⟩])
  by_cases c642 : x1 ∈ s339
  exact fin M s339 [1] s340 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c642, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s340 [s16, s17, s18, s424, s117, s473, s337] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c643 : x0 ∈ s341
  exact fin M s136 [4] s341 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c637, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c643, hx0⟩])
  by_cases c644 : x14 ∈ s342
  exact fin M s343 [0] s342 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s343 [s10, s341] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c644, hx14⟩])
  by_cases c645 : x14 ∈ s344
  by_cases c646 : x17 ∈ s164
  exact fin M s344 [11, 14] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s344 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, c645, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c646, hx17⟩])
  by_cases c647 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s424, s117, s473, s337, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c647, hx7⟩])
  by_cases c648 : x7 ∈ s482
  exact fin M s483 [2, 17] s482 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x2, (pick x2 (List.range 20) s483 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩, ⟨x17, (pick x17 (List.range 20) s483 [s16, s17, s18, s424, s117, s473, s337, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c648, hx7⟩])
  by_cases c649 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s332 [s16, s17, s18, s424, s117, s473, s337, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s189, s280, s482] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c649, hx14⟩])
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s329 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, (pick x14 s344 s329 [s27, s46, s294, s296, s476, s342, s331] 14 4 5 c645 hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s189, s280, s482] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c650 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s334 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s46, s294, s296, s476, s342, s344] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c650, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s46, s294, s296, s476, s342, s344] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c651 : x9 ∈ s345
  exact fin M s345 [9] s346 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c651, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s346 [s150, s313, s138, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c652 : x1 ∈ s347
  exact fin M s347 [1] s348 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c652, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s348 [s150, s313, s138, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c653 : x14 ∈ s344
  by_cases c654 : x17 ∈ s164
  exact fin M s344 [11, 14] s164 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s344 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, c653, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c654, hx17⟩])
  by_cases c655 : x7 ∈ s280
  exact fin M s279 [13, 17] s280 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s279 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, (pick x17 (List.range 20) s279 [s16, s17, s18, s424, s117, s473, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c655, hx7⟩])
  by_cases c656 : x7 ∈ s482
  exact fin M s483 [2, 17] s482 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x2, (pick x2 (List.range 20) s483 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩, ⟨x17, (pick x17 (List.range 20) s483 [s16, s17, s18, s424, s117, s473, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c656, hx7⟩])
  by_cases c657 : x3 ∈ s352
  exact fin M s353 [4] s352 [3, 7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s353 [s150, s313, s138, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x3, c657, hx3⟩, ⟨x7, (pick x7 (List.range 20) s352 [s4, s6, s12, s280, s482] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c658 : x14 ∈ s331
  exact fin M s332 [17] s331 [7, 14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s332 [s16, s17, s18, s424, s117, s473, s164] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x7, (pick x7 (List.range 20) s331 [s4, s6, s12, s280, s482] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩, ⟨x14, c658, hx14⟩])
  exact fin M s329 [11, 14] s330 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s329 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, (pick x14 s344 s329 [s27, s46, s294, s296, s476, s331] 14 4 5 c653 hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s330 [s4, s6, s12, s280, s482] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c659 : x0 ∈ s343
  by_cases c660 : x14 ∈ s342
  exact fin M s343 [0] s342 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c659, hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c660, hx14⟩])
  by_cases c661 : x5 ∈ s333
  exact fin M s334 [11, 14] s333 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s334 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, (pick x14 (List.range 20) s334 [s27, s46, s294, s296, s476, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c661, hx5⟩])
  exact fin M s335 [13, 14] s336 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x13, (pick x13 (List.range 20) s335 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, (pick x14 (List.range 20) s335 [s27, s46, s294, s296, s476, s344, s342] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, (pick x5 (List.range 20) s336 [s24, s26, s310, s238, s333] 5 6 16 (List.mem_range.2 hb5.1) hb5.2 hxa5 hxb5 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx5⟩])
  by_cases c662 : x14 ∈ s358
  exact fin M s359 [0] s358 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s359 [s10, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c662, hx14⟩])
  exact fin M s360 [] s361 [0, 14, 15] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x0, (pick x0 (List.range 20) s361 [s10, s343] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx0⟩, ⟨x14, (pick x14 (List.range 20) s361 [s27, s46, s294, s296, s476, s344, s358] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩, ⟨x15, (pick x15 (List.range 20) s361 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])

end PEqualNP.Outside.L_lib_29356_aux

open PEqualNP.Outside.L_lib_29356_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29356 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 15], [6, 16], [7, 18], [0, 8], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 17], [6, 7], [7, 19], [7, 8]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hM H
  have HN : ∀ v : ℕ, v < 20 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (H v hv).1
  obtain ⟨x0, hx0, hxa0, hxb0⟩ := third _ 1 9 (H 0 (by norm_num)).2.2
  have hb0 := (H 0 (by norm_num)).2.1 x0 hx0
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := third _ 2 11 (H 1 (by norm_num)).2.2
  have hb1 := (H 1 (by norm_num)).2.1 x1 hx1
  obtain ⟨x2, hx2, hxa2, hxb2⟩ := third _ 3 13 (H 2 (by norm_num)).2.2
  have hb2 := (H 2 (by norm_num)).2.1 x2 hx2
  obtain ⟨x3, hx3, hxa3, hxb3⟩ := third _ 4 14 (H 3 (by norm_num)).2.2
  have hb3 := (H 3 (by norm_num)).2.1 x3 hx3
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := third _ 5 15 (H 4 (by norm_num)).2.2
  have hb4 := (H 4 (by norm_num)).2.1 x4 hx4
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := third _ 6 16 (H 5 (by norm_num)).2.2
  have hb5 := (H 5 (by norm_num)).2.1 x5 hx5
  obtain ⟨x6, hx6, hxa6, hxb6⟩ := third _ 7 18 (H 6 (by norm_num)).2.2
  have hb6 := (H 6 (by norm_num)).2.1 x6 hx6
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := third _ 0 8 (H 7 (by norm_num)).2.2
  have hb7 := (H 7 (by norm_num)).2.1 x7 hx7
  obtain ⟨x8, hx8, hxa8, hxb8⟩ := third _ 0 1 (H 8 (by norm_num)).2.2
  have hb8 := (H 8 (by norm_num)).2.1 x8 hx8
  obtain ⟨x9, hx9, hxa9, hxb9⟩ := third _ 1 10 (H 9 (by norm_num)).2.2
  have hb9 := (H 9 (by norm_num)).2.1 x9 hx9
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := third _ 1 2 (H 10 (by norm_num)).2.2
  have hb10 := (H 10 (by norm_num)).2.1 x10 hx10
  obtain ⟨x11, hx11, hxa11, hxb11⟩ := third _ 2 12 (H 11 (by norm_num)).2.2
  have hb11 := (H 11 (by norm_num)).2.1 x11 hx11
  obtain ⟨x12, hx12, hxa12, hxb12⟩ := third _ 2 3 (H 12 (by norm_num)).2.2
  have hb12 := (H 12 (by norm_num)).2.1 x12 hx12
  obtain ⟨x13, hx13, hxa13, hxb13⟩ := third _ 3 4 (H 13 (by norm_num)).2.2
  have hb13 := (H 13 (by norm_num)).2.1 x13 hx13
  obtain ⟨x14, hx14, hxa14, hxb14⟩ := third _ 4 5 (H 14 (by norm_num)).2.2
  have hb14 := (H 14 (by norm_num)).2.1 x14 hx14
  obtain ⟨x15, hx15, hxa15, hxb15⟩ := third _ 5 6 (H 15 (by norm_num)).2.2
  have hb15 := (H 15 (by norm_num)).2.1 x15 hx15
  obtain ⟨x16, hx16, hxa16, hxb16⟩ := third _ 6 17 (H 16 (by norm_num)).2.2
  have hb16 := (H 16 (by norm_num)).2.1 x16 hx16
  obtain ⟨x17, hx17, hxa17, hxb17⟩ := third _ 6 7 (H 17 (by norm_num)).2.2
  have hb17 := (H 17 (by norm_num)).2.1 x17 hx17
  obtain ⟨x18, hx18, hxa18, hxb18⟩ := third _ 7 19 (H 18 (by norm_num)).2.2
  have hb18 := (H 18 (by norm_num)).2.1 x18 hx18
  obtain ⟨x19, hx19, hxa19, hxb19⟩ := third _ 7 8 (H 19 (by norm_num)).2.2
  have hb19 := (H 19 (by norm_num)).2.1 x19 hx19
  by_cases c1 : x10 ∈ s1
  exact fin M s2 [] s1 [10] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c1, hx10⟩])
  by_cases c2 : x9 ∈ s3
  exact fin M s2 [] s3 [9] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c2, hx9⟩])
  by_cases c3 : x7 ∈ s4
  exact fin M s5 [9] s4 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s5 [s3] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c3, hx7⟩])
  by_cases c4 : x7 ∈ s6
  exact fin M s7 [10] s6 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s7 [s1] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c4, hx7⟩])
  by_cases c5 : x8 ∈ s8
  exact fin M s8 [8] s9 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c5, hx8⟩]) (by simp)
  by_cases c6 : x0 ∈ s10
  exact fin M s11 [] s10 [0] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c6, hx0⟩])
  by_cases c7 : x7 ∈ s12
  exact fin M s13 [0] s12 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s13 [s10] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c7, hx7⟩])
  by_cases c8 : x11 ∈ s14
  exact fin M s14 [11] s15 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c8, hx11⟩]) (by simp)
  by_cases c9 : x17 ∈ s16
  exact fin M s13 [0] s16 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s13 [s10] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c9, hx17⟩])
  by_cases c10 : x17 ∈ s17
  exact fin M s5 [9] s17 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s5 [s3] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c10, hx17⟩])
  by_cases c11 : x17 ∈ s18
  exact fin M s7 [10] s18 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s7 [s1] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c11, hx17⟩])
  by_cases c12 : x1 ∈ s19
  exact fin M s19 [1] s15 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c12, hx1⟩]) (by simp)
  by_cases c13 : x16 ∈ s20
  exact fin M s21 [9] s20 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s21 [s3] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c13, hx16⟩])
  by_cases c14 : x16 ∈ s22
  exact fin M s7 [10] s22 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s7 [s1] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c14, hx16⟩])
  by_cases c15 : x16 ∈ s23
  exact fin M s13 [0] s23 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, (pick x0 (List.range 20) s13 [s10] 0 1 9 (List.mem_range.2 hb0.1) hb0.2 hxa0 hxb0 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx0⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c15, hx16⟩])
  by_cases c16 : x5 ∈ s24
  exact fin M s25 [] s24 [5] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c16, hx5⟩])
  by_cases c17 : x5 ∈ s26
  exact fin M s7 [10] s26 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s7 [s1] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c17, hx5⟩])
  by_cases c18 : x14 ∈ s27
  exact fin M s5 [9] s27 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s5 [s3] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c18, hx14⟩])
  by_cases c19 : x3 ∈ s28
  exact fin M s5 [9] s28 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s5 [s3] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c19, hx3⟩])
  by_cases c20 : x2 ∈ s29
  exact fin M s30 [10] s29 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s30 [s1] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c20, hx2⟩])
  by_cases c21 : x3 ∈ s31
  exact fin M s32 [2] s31 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s32 [s29] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c21, hx3⟩])
  by_cases c22 : x12 ∈ s33
  exact fin M s34 [] s33 [12] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x12, c22, hx12⟩])
  by_cases c23 : x10 ∈ s35
  by_cases c24 : x7 ∈ s36
  exact fin M s35 [10] s36 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c23, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c24, hx7⟩])
  by_cases c25 : x17 ∈ s37
  exact fin M s35 [10] s37 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c23, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c25, hx17⟩])
  by_cases c26 : x16 ∈ s38
  exact fin M s35 [10] s38 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c23, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c26, hx16⟩])
  by_cases c27 : x5 ∈ s39
  exact fin M s35 [10] s39 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c23, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c27, hx5⟩])
  by_cases c28 : x14 ∈ s40
  exact fin M s35 [10] s40 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c23, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c28, hx14⟩])
  by_cases c29 : x10 ∈ s41
  by_cases c30 : x7 ∈ s42
  exact fin M s41 [10] s42 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c29, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c30, hx7⟩])
  by_cases c31 : x17 ∈ s43
  exact fin M s44 [10] s43 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s44 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c31, hx17⟩])
  by_cases c32 : x16 ∈ s45
  exact fin M s41 [10] s45 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c29, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c32, hx16⟩])
  by_cases c33 : x14 ∈ s46
  exact fin M s47 [10] s46 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s47 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c33, hx14⟩])
  by_cases c34 : x3 ∈ s48
  exact fin M s49 [10] s48 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s49 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c34, hx3⟩])
  by_cases c35 : x15 ∈ s50
  exact fin M s41 [10] s50 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c29, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c35, hx15⟩])
  by_cases c36 : x15 ∈ s51
  exact fin M s41 [10] s51 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c29, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c36, hx15⟩])
  by_cases c37 : x15 ∈ s52
  exact fin M s53 [10] s52 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s53 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c37, hx15⟩])
  by_cases c38 : x4 ∈ s54
  exact fin M s55 [10] s54 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s55 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c38, hx4⟩])
  by_cases c39 : x4 ∈ s56
  exact fin M s44 [10] s56 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s41 s44 [s1] 10 1 2 c29 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c39, hx4⟩])
  by_cases c40 : x10 ∈ s57
  exact sub1 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 c6 c12 c3 c4 c7 c24 c30 c5 c2 c1 c23 c29 c40 c8 c35 c36 c37 c9 c10 c11 c25 c31
  exact sub2 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c12 c20 c38 c39 c16 c17 c27 c3 c4 c7 c24 c30 c1 c23 c29 c40 c8 c35 c36 c37 c9 c10 c11 c25 c31
  by_cases c85 : x13 ∈ s111
  exact fin M s111 [13] s112 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c85, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s112 [s1, s41] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c86 : x10 ∈ s44
  by_cases c87 : x7 ∈ s131
  exact fin M s44 [10] s131 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c86, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c87, hx7⟩])
  by_cases c88 : x17 ∈ s43
  exact fin M s44 [10] s43 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c86, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c88, hx17⟩])
  by_cases c89 : x5 ∈ s132
  exact fin M s133 [10] s132 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s133 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c89, hx5⟩])
  by_cases c90 : x2 ∈ s134
  exact fin M s134 [2] s135 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c90, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s135 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c91 : x4 ∈ s136
  exact fin M s136 [4] s135 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c91, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s135 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c92 : x4 ∈ s56
  exact fin M s44 [10] s56 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c86, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c92, hx4⟩])
  by_cases c93 : x4 ∈ s54
  exact fin M s137 [10] s54 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s137 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c93, hx4⟩])
  by_cases c94 : x11 ∈ s98
  exact fin M s98 [11] s138 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c94, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s138 [s136, s56, s54] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c95 : x1 ∈ s100
  exact fin M s100 [1] s139 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c95, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s139 [s136, s56, s54] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c96 : x19 ∈ s140
  exact fin M s141 [4] s140 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s141 [s136, s56, s54] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c96, hx19⟩])
  by_cases c97 : x13 ∈ s142
  exact fin M s142 [13] s135 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c97, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s44 s135 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c98 : x3 ∈ s48
  exact fin M s44 [10] s48 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, c86, hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c98, hx3⟩])
  by_cases c99 : x6 ∈ s143
  exact fin M s141 [4] s143 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s141 [s136, s56, s54] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c99, hx6⟩])
  by_cases c100 : x6 ∈ s65
  by_cases c101 : x7 ∈ s64
  exact fin M s65 [6] s64 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c100, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c101, hx7⟩])
  by_cases c102 : x11 ∈ s78
  exact fin M s78 [11] s79 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c102, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s79 [s4, s6, s12, s36, s131, s64] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c103 : x6 ∈ s59
  by_cases c104 : x7 ∈ s60
  exact fin M s59 [6] s60 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c103, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c104, hx7⟩])
  exact sub3 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c6 c12 c95 c20 c90 c19 c21 c98 c91 c92 c93 c16 c17 c27 c89 c99 c100 c103 c3 c4 c7 c24 c87 c101 c104 c5 c2 c8 c94 c102 c85 c97 c9 c10 c11 c25 c88 c96
  by_cases c134 : x9 ∈ s77
  exact fin M s69 [6] s77 [9] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 s65 s69 [s143, s59] 6 7 18 c100 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c134, hx9⟩])
  by_cases c135 : x0 ∈ s84
  exact fin M s69 [6] s84 [0] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 s65 s69 [s143, s59] 6 7 18 c100 hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x0, c135, hx0⟩])
  by_cases c136 : x4 ∈ s188
  exact sub4 M HN x4 hx4 hb4 hxa4 hxb4 x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 x17 hx17 hb17 hxa17 hxb17 x19 hx19 hb19 hxa19 hxb19 c91 c92 c93 c136 c3 c4 c7 c24 c87 c101 c8 c94 c102 c9 c10 c11 c25 c88 c96
  exact sub5 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c6 c135 c12 c95 c19 c21 c98 c91 c92 c93 c136 c16 c17 c27 c89 c99 c100 c103 c3 c4 c7 c24 c87 c101 c5 c2 c134 c8 c94 c102 c85 c97 c9 c10 c11 c25 c88 c96
  by_cases c171 : x4 ∈ s191
  exact fin M s191 [4] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c171, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s200 [s143, s65] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c172 : x4 ∈ s201
  exact fin M s201 [4] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c172, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s200 [s143, s65] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c173 : x15 ∈ s202
  exact fin M s202 [15] s200 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c173, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s200 [s143, s65] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c174 : x8 ∈ s203
  exact fin M s203 [8] s204 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c174, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s204 [s143, s65] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  by_cases c175 : x13 ∈ s205
  exact fin M s205 [13] s206 [10, 15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c175, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s44 s206 [s1, s41] 10 1 2 c86 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x15, (pick x15 (List.range 20) s206 [s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c176 : x4 ∈ s207
  by_cases c177 : x6 ∈ s208
  exact fin M s207 [4] s208 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c176, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c177, hx6⟩])
  by_cases c178 : x11 ∈ s128
  exact fin M s128 [11] s209 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c178, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, (pick x6 (List.range 20) s209 [s143, s65, s208] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩])
  exact sub6 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c6 c12 c95 c20 c90 c91 c92 c93 c171 c172 c176 c16 c17 c27 c89 c99 c100 c177 c3 c4 c7 c24 c87 c5 c174 c2 c1 c23 c29 c86 c8 c94 c178 c173 c13 c14 c15 c26 c9 c10 c11 c25 c88 c96
  exact sub7 M HN x1 hx1 hb1 hxa1 hxb1 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x12 hx12 hb12 hxa12 hxb12 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 c12 c95 c91 c92 c93 c171 c172 c176 c16 c17 c27 c89 c99 c100 c3 c4 c7 c24 c87 c5 c174 c1 c23 c29 c86 c8 c94 c22 c18 c28 c173 c13 c14 c15 c26 c9 c10 c11 c25 c88
  by_cases c225 : x13 ∈ s256
  exact fin M s256 [13] s257 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c225, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s257 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c226 : x11 ∈ s258
  exact fin M s258 [11] s259 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c226, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s259 [s111, s256] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c227 : x1 ∈ s260
  exact fin M s260 [1] s259 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c227, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s259 [s111, s256] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c228 : x2 ∈ s261
  exact fin M s261 [2] s262 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c228, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s262 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c229 : x14 ∈ s46
  exact fin M s47 [10] s46 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s47 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c229, hx14⟩])
  by_cases c230 : x3 ∈ s48
  exact fin M s263 [10] s48 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 s35 s263 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c230, hx3⟩])
  by_cases c231 : x9 ∈ s264
  exact sub8 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x17 hx17 hb17 hxa17 hxb17 x19 hx19 hb19 hxa19 hxb19 c12 c227 c20 c228 c3 c4 c7 c24 c5 c2 c231 c8 c226 c85 c225 c9 c10 c11 c25
  by_cases c258 : x11 ∈ s115
  exact sub9 M HN x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 c3 c4 c7 c24 c8 c226 c258
  by_cases c261 : x11 ∈ s117
  by_cases c262 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, c261, hx11⟩, ⟨x17, c262, hx17⟩]) (by simp)
  by_cases c263 : x8 ∈ s169
  exact fin M s169 [8] s170 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c263, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s170 [s16, s17, s18, s37, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c264 : x19 ∈ s274
  exact fin M s147 [11] s274 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s147 [s14, s258, s115] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c264, hx19⟩])
  by_cases c265 : x19 ∈ s275
  exact fin M s276 [11] s275 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s276 [s14, s258, s115] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c265, hx19⟩])
  by_cases c266 : x18 ∈ s90
  exact fin M s91 [11] s90 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s91 [s14, s258, s115] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c266, hx18⟩])
  by_cases c267 : x3 ∈ s171
  exact fin M s172 [11] s171 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s172 [s14, s258, s115] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c267, hx3⟩])
  by_cases c268 : x6 ∈ s146
  exact fin M s147 [11] s146 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s147 [s14, s258, s115] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c268, hx6⟩])
  by_cases c269 : x11 ∈ s288
  by_cases c270 : x13 ∈ s289
  exact fin M s288 [11] s289 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c269, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c270, hx13⟩])
  by_cases c271 : x2 ∈ s290
  exact fin M s291 [11] s290 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s291, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c271, hx2⟩])
  by_cases c272 : x16 ∈ s292
  exact fin M s292 [11, 16] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s292, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x16, c272, hx16⟩]) (by simp)
  by_cases c273 : x14 ∈ s294
  exact fin M s294 [11, 14] s295 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s294, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c273, hx14⟩]) (by simp)
  by_cases c274 : x14 ∈ s296
  exact fin M s296 [11, 14] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s296, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x14, c274, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s38, s292] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c275 : x3 ∈ s297
  exact fin M s291 [11] s297 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s291, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c275, hx3⟩])
  by_cases c276 : x18 ∈ s298
  exact fin M s299 [13] s298 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s299 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c276, hx18⟩])
  by_cases c277 : x19 ∈ s300
  exact fin M s301 [13] s300 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s301 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c277, hx19⟩])
  by_cases c278 : x8 ∈ s302
  exact fin M s302 [8] s303 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c278, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, (pick x14 (List.range 20) s303 [s27, s40, s46, s294, s296] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩])
  by_cases c279 : x8 ∈ s272
  exact fin M s272 [8] s273 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c279, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s273 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c280 : x12 ∈ s304
  exact fin M s305 [3] s304 [10, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, (pick x3 (List.range 20) s305 [s28, s31, s48, s171, s297] 3 4 14 (List.mem_range.2 hb3.1) hb3.2 hxa3 hxb3 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx3⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s35 s304 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x12, c280, hx12⟩])
  by_cases c281 : x6 ∈ s306
  exact fin M s307 [13] s306 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s307 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c281, hx6⟩])
  by_cases c282 : x15 ∈ s99
  exact fin M s98 [11] s99 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s98, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c282, hx15⟩])
  by_cases c283 : x15 ∈ s308
  exact fin M s309 [13] s308 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s309 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c283, hx15⟩])
  by_cases c284 : x5 ∈ s310
  exact fin M s310 [5, 11] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, c284, hx5⟩, ⟨x11, (by simp only [s115, s117, s14, s258, s288, s310, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by simp)
  by_cases c285 : x1 ∈ s251
  exact fin M s251 [1] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c285, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s38, s292] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c286 : x1 ∈ s311
  exact fin M s311 [1] s312 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c286, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, (pick x14 (List.range 20) s312 [s27, s40, s46, s294, s296] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩])
  by_cases c287 : x4 ∈ s138
  exact fin M s98 [11] s138 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s98, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c287, hx4⟩])
  by_cases c288 : x4 ∈ s313
  exact fin M s314 [13] s313 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s314 [s111, s256, s289] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c288, hx4⟩])
  by_cases c289 : x3 ∈ s315
  exact fin M s316 [4, 11] s315 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 (List.range 20) s316 [s138, s313] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x11, (by simp only [s115, s117, s14, s258, s288, s316, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c289, hx3⟩])
  by_cases c290 : x15 ∈ s202
  exact sub10 M HN x6 hx6 hb6 hxa6 hxb6 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c268 c281 c8 c226 c258 c261 c269 c282 c283 c290 c266 c276 c264 c265 c277
  by_cases c297 : x3 ∈ s322
  exact fin M s323 [11, 15] s322 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (by simp only [s115, s117, s14, s258, s288, s323, List.mem_cons, List.mem_nil_iff, or_false] at c8 c226 c258 c261 c269 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩, ⟨x15, (pick x15 (List.range 20) s323 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c297, hx3⟩])
  by_cases c298 : x8 ∈ s324
  exact fin M s324 [8] s51 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c298, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s51 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c299 : x12 ∈ s325
  exact fin M s326 [3] s325 [10, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, (pick x3 (List.range 20) s326 [s28, s31, s48, s171, s297, s315, s322] 3 4 14 (List.mem_range.2 hb3.1) hb3.2 hxa3 hxb3 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx3⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 s35 s325 [s1, s41, s44] 10 1 2 c23 hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x12, c299, hx12⟩])
  by_cases c300 : x9 ∈ s156
  exact fin M s156 [9] s327 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c300, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s327 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c301 : x1 ∈ s328
  exact fin M s328 [1] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c301, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s185 [s99, s308, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c302 : x5 ∈ s238
  exact fin M s239 [9] s238 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s239 [s3, s264, s156] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c302, hx5⟩])
  by_cases c303 : x8 ∈ s87
  exact sub11 M HN x1 hx1 hb1 hxa1 hxb1 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x17 hx17 hb17 hxa17 hxb17 c12 c227 c285 c286 c301 c16 c17 c27 c284 c302 c3 c4 c7 c24 c5 c263 c278 c279 c298 c303 c8 c226 c258 c261 c269 c85 c225 c270 c18 c28 c229 c273 c274 c9 c10 c11 c25 c262
  by_cases c310 : x4 ∈ s136
  exact sub12 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 c6 c12 c227 c285 c286 c301 c287 c288 c310 c16 c17 c27 c284 c302 c3 c4 c7 c24 c2 c231 c300 c8 c226 c258 c261 c269 c85 c225 c270 c18 c28 c229 c273 c274 c13 c14 c15 c26 c272 c9 c10 c11 c25 c262
  by_cases c325 : x9 ∈ s345
  exact fin M s345 [9] s346 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c325, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s346 [s138, s313, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c326 : x1 ∈ s347
  exact fin M s347 [1] s348 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c326, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, (pick x4 (List.range 20) s348 [s138, s313, s136] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩])
  by_cases c327 : x2 ∈ s349
  exact sub13 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x12 hx12 hb12 hxa12 hxb12 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 c6 c12 c227 c285 c286 c301 c326 c20 c228 c271 c327 c19 c21 c230 c267 c275 c289 c297 c287 c288 c310 c16 c17 c27 c284 c302 c3 c4 c7 c24 c2 c231 c300 c325 c8 c226 c258 c261 c269 c22 c280 c299 c85 c225 c270 c18 c28 c229 c273 c274 c282 c283 c290 c9 c10 c11 c25 c262
  exact sub14 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 x12 hx12 hb12 hxa12 hxb12 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x17 hx17 hb17 hxa17 hxb17 x19 hx19 hb19 hxa19 hxb19 c6 c12 c227 c285 c286 c301 c326 c20 c228 c271 c327 c19 c21 c230 c267 c275 c289 c297 c287 c288 c310 c16 c17 c27 c284 c302 c3 c4 c7 c24 c8 c226 c258 c261 c269 c22 c280 c299 c85 c225 c270 c18 c28 c229 c273 c274 c282 c283 c290 c9 c10 c11 c25 c262 c264 c265 c277
  by_cases c363 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s129 [s14, s258, s115, s288] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c363, hx19⟩])
  by_cases c364 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s166 [s14, s258, s115, s288] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c364, hx18⟩])
  by_cases c365 : x6 ∈ s364
  exact fin M s365 [11] s364 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s365 [s14, s258, s115, s288] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c365, hx6⟩])
  by_cases c366 : x4 ∈ s346
  exact fin M s149 [11] s346 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s149 [s14, s258, s115, s288] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c366, hx4⟩])
  by_cases c367 : x11 ∈ s366
  exact sub15 M HN x2 hx2 hb2 hxa2 hxb2 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c20 c228 c268 c365 c3 c4 c7 c24 c8 c226 c258 c261 c269 c367 c85 c225 c18 c28 c229 c13 c14 c15 c26 c266 c364 c264 c265 c363
  by_cases c384 : x19 ∈ s375
  exact fin M s168 [11] s375 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s168 [s14, s258, s115, s288, s366] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c384, hx19⟩])
  by_cases c385 : x13 ∈ s161
  exact fin M s162 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s162 [s14, s258, s115, s288, s366] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c385, hx13⟩])
  by_cases c386 : x19 ∈ s300
  exact fin M s301 [13] s300 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s301 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c386, hx19⟩])
  by_cases c387 : x18 ∈ s298
  exact fin M s299 [13] s298 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s299 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c387, hx18⟩])
  by_cases c388 : x18 ∈ s167
  exact fin M s168 [11] s167 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s168 [s14, s258, s115, s288, s366] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c388, hx18⟩])
  by_cases c389 : x6 ∈ s306
  exact fin M s307 [13] s306 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s307 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c389, hx6⟩])
  by_cases c390 : x6 ∈ s376
  exact fin M s377 [11] s376 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s377 [s14, s258, s115, s288, s366] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c390, hx6⟩])
  by_cases c391 : x5 ∈ s198
  exact fin M s199 [11] s198 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s117 s199 [s14, s258, s115, s288, s366] 11 2 12 c261 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c391, hx5⟩])
  by_cases c392 : x8 ∈ s272
  exact fin M s272 [8] s273 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c392, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s273 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c393 : x4 ∈ s313
  exact fin M s314 [13] s313 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s314 [s111, s256, s161] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c393, hx4⟩])
  by_cases c394 : x11 ∈ s182
  exact sub16 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c12 c227 c20 c228 c366 c393 c16 c17 c27 c391 c268 c365 c389 c390 c3 c4 c7 c24 c5 c263 c392 c1 c23 c29 c86 c8 c226 c258 c261 c269 c367 c394 c85 c225 c385 c18 c28 c229 c13 c14 c15 c26 c9 c10 c11 c25 c262 c266 c364 c387 c388 c264 c265 c363 c384 c386
  exact sub17 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 c12 c227 c20 c228 c19 c21 c230 c267 c366 c393 c16 c17 c27 c391 c268 c365 c389 c390 c3 c4 c7 c24 c5 c263 c392 c8 c226 c258 c261 c269 c367 c394 c85 c225 c385 c18 c28 c229 c13 c14 c15 c26 c9 c10 c11 c25 c262
  by_cases c429 : x18 ∈ s123
  exact fin M s124 [11] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s124 [s14, s258, s115, s117] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c429, hx18⟩])
  by_cases c430 : x11 ∈ s125
  exact sub18 M HN x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 c3 c4 c7 c24 c8 c226 c258 c261 c430
  exact sub19 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c12 c227 c20 c228 c16 c17 c27 c3 c4 c7 c24 c5 c2 c231 c8 c226 c258 c261 c430 c85 c225 c13 c14 c15 c26 c9 c10 c11 c25 c429
  by_cases c460 : x2 ∈ s349
  exact fin M s349 [2] s420 [10] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c460, hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s420 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩])
  by_cases c461 : x11 ∈ s258
  exact fin M s258 [11] s421 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c461, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s421 [s29, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩])
  by_cases c462 : x1 ∈ s260
  exact fin M s260 [1] s422 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c462, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s422 [s29, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩])
  by_cases c463 : x19 ∈ s362
  exact fin M s363 [2] s362 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s363 [s29, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c463, hx19⟩])
  by_cases c464 : x18 ∈ s423
  exact fin M s363 [2] s423 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s363 [s29, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c464, hx18⟩])
  by_cases c465 : x6 ∈ s306
  exact fin M s363 [2] s306 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s363 [s29, s349] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c465, hx6⟩])
  by_cases c466 : x14 ∈ s46
  exact fin M s47 [10] s46 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x10, (pick x10 (List.range 20) s47 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, c466, hx14⟩])
  by_cases c467 : x9 ∈ s264
  by_cases c468 : x7 ∈ s265
  exact fin M s264 [9] s265 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c467, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, c468, hx7⟩])
  by_cases c469 : x9 ∈ s76
  exact fin M s76 [9] s67 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c469, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s67 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c470 : x17 ∈ s266
  exact fin M s267 [9] s266 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s267 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, c470, hx17⟩])
  by_cases c471 : x6 ∈ s59
  exact fin M s59 [6] s60 [7] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c471, hx6⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x7, (pick x7 (List.range 20) s60 [s4, s6, s12, s265] 7 0 8 (List.mem_range.2 hb7.1) hb7.2 hxa7 hxb7 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx7⟩])
  by_cases c472 : x6 ∈ s270
  exact fin M s216 [9] s270 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 s264 s216 [s3, s76] 9 1 10 c467 hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c472, hx6⟩])
  exact sub20 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c12 c462 c20 c460 c465 c471 c472 c3 c4 c7 c468 c5 c2 c467 c469 c8 c461 c13 c14 c15 c9 c10 c11 c470 c464 c463
  by_cases c502 : x11 ∈ s115
  exact sub21 M HN x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 c3 c4 c7 c8 c461 c502
  by_cases c505 : x11 ∈ s125
  exact sub22 M HN x7 hx7 hb7 hxa7 hxb7 x11 hx11 hb11 hxa11 hxb11 c3 c4 c7 c8 c461 c502 c505
  by_cases c507 : x19 ∈ s274
  exact fin M s147 [11] s274 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s147 [s14, s258, s115, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c507, hx19⟩])
  by_cases c508 : x19 ∈ s275
  exact fin M s276 [11] s275 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s276 [s14, s258, s115, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c508, hx19⟩])
  by_cases c509 : x17 ∈ s424
  exact fin M s425 [] s424 [17, 19] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x17, c509, hx17⟩, ⟨x19, (pick x19 (List.range 20) s424 [s362, s274, s275] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c510 : x18 ∈ s90
  exact fin M s91 [11] s90 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s91 [s14, s258, s115, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c510, hx18⟩])
  by_cases c511 : x6 ∈ s146
  exact fin M s147 [11] s146 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s147 [s14, s258, s115, s125] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c511, hx6⟩])
  by_cases c512 : x4 ∈ s150
  exact fin M s150 [4] s151 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c512, hx4⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s151 [s362, s274, s275] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c513 : x15 ∈ s72
  exact fin M s72 [15] s174 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c513, hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s174 [s362, s274, s275] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c514 : x11 ∈ s129
  by_cases c515 : x19 ∈ s130
  exact fin M s129 [11] s130 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c514, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c515, hx19⟩])
  by_cases c516 : x18 ∈ s165
  exact fin M s166 [11] s165 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s166 [s14, s258, s115, s125] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c516, hx18⟩])
  by_cases c517 : x6 ∈ s438
  exact fin M s439 [11] s438 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s439 [s14, s258, s115, s125] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c517, hx6⟩])
  by_cases c518 : x4 ∈ s346
  exact fin M s149 [11] s346 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s149 [s14, s258, s115, s125] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c518, hx4⟩])
  by_cases c519 : x3 ∈ s440
  exact fin M s441 [11] s440 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s129 s441 [s14, s258, s115, s125] 11 2 12 c514 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c519, hx3⟩])
  by_cases c520 : x11 ∈ s168
  by_cases c521 : x19 ∈ s375
  exact fin M s168 [11] s375 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c520, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c521, hx19⟩])
  by_cases c522 : x11 ∈ s128
  exact fin M s128 [11] s127 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c522, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, (pick x19 (List.range 20) s127 [s362, s274, s275, s130, s375] 19 7 8 (List.mem_range.2 hb19.1) hb19.2 hxa19 hxb19 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx19⟩])
  by_cases c523 : x6 ∈ s376
  exact fin M s377 [11] s376 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s377 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c523, hx6⟩])
  by_cases c524 : x17 ∈ s442
  exact fin M s442 [11, 17] s443 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 s168 s442 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c524, hx17⟩]) (by simp)
  by_cases c525 : x18 ∈ s167
  exact fin M s168 [11] s167 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c520, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c525, hx18⟩])
  by_cases c526 : x5 ∈ s198
  exact fin M s199 [11] s198 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s199 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c526, hx5⟩])
  by_cases c527 : x8 ∈ s169
  exact fin M s169 [8] s170 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c527, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s170 [s16, s17, s18, s424, s442] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c528 : x3 ∈ s171
  exact fin M s172 [11] s171 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s172 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c528, hx3⟩])
  by_cases c529 : x13 ∈ s161
  exact fin M s162 [11] s161 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 s168 s162 [s14, s258, s115, s125, s128] 11 2 12 c520 hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c529, hx13⟩])
  by_cases c530 : x11 ∈ s182
  by_cases c531 : x19 ∈ s181
  exact fin M s182 [11] s181 [19] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c530, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x19, c531, hx19⟩])
  by_cases c532 : x6 ∈ s255
  exact fin M s182 [11] s255 [6] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, c530, hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x6, c532, hx6⟩])
  by_cases c533 : x18 ∈ s123
  exact fin M s124 [11] s123 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s124, s125, s128, s129, s14, s168, s182, s258, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c533, hx18⟩])
  by_cases c534 : x16 ∈ s378
  exact fin M s187 [6, 11] s378 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x6, (pick x6 (List.range 20) s187 [s306, s146, s438, s376, s255] 6 7 18 (List.mem_range.2 hb6.1) hb6.2 hxa6 hxb6 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx6⟩, ⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s187, s258, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c534, hx16⟩])
  by_cases c535 : x16 ∈ s412
  exact fin M s444 [11] s412 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s444, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, c535, hx16⟩])
  by_cases c536 : x2 ∈ s382
  exact fin M s383 [11] s382 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (by simp only [s115, s125, s128, s129, s14, s168, s182, s258, s383, List.mem_cons, List.mem_nil_iff, or_false] at c8 c461 c502 c505 c514 c520 c522 c530 ⊢; have := hb11.1; have := hb11.2; have := hxa11; have := hxb11; omega), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c536, hx2⟩])
  exact sub23 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x9 hx9 hb9 hxa9 hxb9 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 x19 hx19 hb19 hxa19 hxb19 c6 c12 c462 c20 c460 c536 c512 c518 c16 c17 c526 c465 c511 c517 c523 c532 c3 c4 c7 c5 c527 c2 c467 c1 c23 c8 c461 c502 c505 c514 c520 c522 c530 c529 c18 c466 c513 c13 c14 c15 c534 c535 c9 c10 c11 c509 c524 c464 c510 c516 c525 c533 c463 c507 c508 c515 c521 c531
  exact sub24 M HN x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x6 hx6 hb6 hxa6 hxb6 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x10 hx10 hb10 hxa10 hxb10 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 x18 hx18 hb18 hxa18 hxb18 c12 c462 c20 c460 c19 c21 c519 c528 c512 c518 c16 c17 c526 c465 c511 c517 c523 c3 c4 c7 c5 c527 c1 c23 c8 c461 c502 c505 c514 c520 c522 c530 c529 c18 c466 c513 c13 c14 c15 c9 c10 c11 c509 c524 c464 c510 c516 c525
  exact sub25 M HN x2 hx2 hb2 hxa2 hxb2 x6 hx6 hb6 hxa6 hxb6 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x18 hx18 hb18 hxa18 hxb18 c20 c460 c465 c511 c517 c8 c461 c502 c505 c514 c520 c513 c464 c510 c516
  by_cases c595 : x2 ∈ s290
  exact fin M s291 [11] s290 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s291 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, c595, hx2⟩])
  by_cases c596 : x17 ∈ s117
  exact fin M s117 [11, 17] s118 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s117 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x17, c596, hx17⟩]) (by simp)
  by_cases c597 : x3 ∈ s297
  exact fin M s291 [11] s297 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s291 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c597, hx3⟩])
  by_cases c598 : x16 ∈ s292
  exact fin M s292 [11, 16] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s292 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x16, c598, hx16⟩]) (by simp)
  by_cases c599 : x15 ∈ s229
  exact fin M s228 [2] s229 [10, 15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s228 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 (List.range 20) s229 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x15, c599, hx15⟩])
  by_cases c600 : x15 ∈ s436
  exact fin M s437 [2] s436 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s437 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, c600, hx15⟩])
  by_cases c601 : x14 ∈ s294
  exact fin M s294 [11, 14] s295 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s294 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, c601, hx14⟩]) (by simp)
  by_cases c602 : x14 ∈ s296
  exact fin M s296 [11, 14] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s296 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x14, c602, hx14⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s292] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c603 : x4 ∈ s313
  exact fin M s470 [2] s313 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s470 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c603, hx4⟩])
  by_cases c604 : x4 ∈ s138
  exact fin M s98 [11] s138 [4] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x11, (pick x11 (List.range 20) s98 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x4, c604, hx4⟩])
  by_cases c605 : x3 ∈ s315
  exact fin M s316 [4, 11] s315 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 (List.range 20) s316 [s150, s313, s138] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x11, (pick x11 (List.range 20) s316 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c605, hx3⟩])
  by_cases c606 : x12 ∈ s304
  exact fin M s305 [3] s304 [10, 12] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, (pick x3 (List.range 20) s305 [s28, s31, s297, s315] 3 4 14 (List.mem_range.2 hb3.1) hb3.2 hxa3 hxb3 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx3⟩]) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x10, (pick x10 (List.range 20) s304 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x12, c606, hx12⟩])
  by_cases c607 : x8 ∈ s272
  exact fin M s272 [8] s434 [2] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c607, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x2, (pick x2 (List.range 20) s434 [s29, s349, s290] 2 3 13 (List.mem_range.2 hb2.1) hb2.2 hxa2 hxb2 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx2⟩])
  by_cases c608 : x8 ∈ s169
  exact fin M s169 [8] s170 [17] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c608, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x17, (pick x17 (List.range 20) s170 [s16, s17, s18, s424, s117] 17 6 7 (List.mem_range.2 hb17.1) hb17.2 hxa17 hxb17 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx17⟩])
  by_cases c609 : x13 ∈ s471
  exact fin M s316 [4, 11] s471 [13] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x4, (pick x4 (List.range 20) s316 [s150, s313, s138] 4 5 15 (List.mem_range.2 hb4.1) hb4.2 hxa4 hxb4 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx4⟩, ⟨x11, (pick x11 (List.range 20) s316 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c609, hx13⟩])
  by_cases c610 : x5 ∈ s310
  exact fin M s310 [5, 11] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x5, c610, hx5⟩, ⟨x11, (pick x11 (List.range 20) s310 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩]) (by simp)
  by_cases c611 : x1 ∈ s251
  exact fin M s251 [1] s252 [16] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c611, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x16, (pick x16 (List.range 20) s252 [s20, s22, s23, s292] 16 6 17 (List.mem_range.2 hb16.1) hb16.2 hxa16 hxb16 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx16⟩])
  by_cases c612 : x1 ∈ s311
  exact fin M s311 [1] s312 [14] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c612, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x14, (pick x14 (List.range 20) s312 [s27, s46, s294, s296] 14 4 5 (List.mem_range.2 hb14.1) hb14.2 hxa14 hxb14 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx14⟩])
  by_cases c613 : x15 ∈ s202
  exact sub26 M HN x6 hx6 hb6 hxa6 hxb6 x11 hx11 hb11 hxa11 hxb11 x15 hx15 hb15 hxa15 hxb15 x18 hx18 hb18 hxa18 hxb18 c465 c511 c8 c461 c502 c505 c514 c513 c599 c600 c613 c464 c510
  by_cases c618 : x13 ∈ s472
  exact fin M s472 [13] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, c618, hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s185 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c619 : x3 ∈ s322
  exact fin M s323 [11, 15] s322 [3] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s323 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x15, (pick x15 (List.range 20) s323 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x3, c619, hx3⟩])
  by_cases c620 : x8 ∈ s324
  exact fin M s324 [8] s51 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x8, c620, hx8⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s51 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c621 : x17 ∈ s473
  exact fin M s473 [11, 13, 17] s293 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s473 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x13, (pick x13 (List.range 20) s473 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x17, c621, hx17⟩]) (by simp)
  by_cases c622 : x9 ∈ s156
  exact fin M s156 [9] s327 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, c622, hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s327 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c623 : x16 ∈ s474
  exact fin M s474 [11, 13, 16] s475 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s474 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x13, (pick x13 (List.range 20) s474 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x16, c623, hx16⟩]) (by simp)
  by_cases c624 : x14 ∈ s476
  exact fin M s476 [11, 13, 14] s477 [] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x11, (pick x11 (List.range 20) s476 [s14, s258, s115, s125, s129] 11 2 12 (List.mem_range.2 hb11.1) hb11.2 hxa11 hxb11 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx11⟩, ⟨x13, (pick x13 (List.range 20) s476 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩, ⟨x14, c624, hx14⟩]) (by simp)
  by_cases c625 : x18 ∈ s298
  exact fin M s299 [13] s298 [18] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x13, (pick x13 (List.range 20) s299 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x18, c625, hx18⟩])
  by_cases c626 : x12 ∈ s478
  exact fin M s479 [] s478 [10, 12, 13] HN (by decide +kernel) (by simp) (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl; exacts [⟨x10, (pick x10 (List.range 20) s478 [s1, s35] 10 1 2 (List.mem_range.2 hb10.1) hb10.2 hxa10 hxb10 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx10⟩, ⟨x12, c626, hx12⟩, ⟨x13, (pick x13 (List.range 20) s478 [s471, s472] 13 3 4 (List.mem_range.2 hb13.1) hb13.2 hxa13 hxb13 (by intro L hL; simp at hL; rcases hL with rfl | rfl <;> assumption) (by decide +kernel)), hx13⟩])
  by_cases c627 : x1 ∈ s328
  exact fin M s328 [1] s185 [15] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x1, c627, hx1⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x15, (pick x15 (List.range 20) s185 [s72, s229, s436, s202] 15 5 6 (List.mem_range.2 hb15.1) hb15.2 hxa15 hxb15 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx15⟩])
  by_cases c628 : x5 ∈ s238
  exact fin M s239 [9] s238 [5] HN (by decide +kernel) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x9, (pick x9 (List.range 20) s239 [s3, s264, s156] 9 1 10 (List.mem_range.2 hb9.1) hb9.2 hxa9 hxb9 (by intro L hL; simp at hL; rcases hL with rfl | rfl | rfl <;> assumption) (by decide +kernel)), hx9⟩]) (by intro v hv; simp at hv; rcases hv with rfl; exacts [⟨x5, c628, hx5⟩])
  by_cases c629 : x8 ∈ s87
  exact sub27 M HN x1 hx1 hb1 hxa1 hxb1 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x8 hx8 hb8 hxa8 hxb8 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x17 hx17 hb17 hxa17 hxb17 x19 hx19 hb19 hxa19 hxb19 c12 c462 c611 c612 c627 c16 c17 c610 c628 c3 c4 c7 c5 c607 c608 c620 c629 c8 c461 c502 c505 c514 c609 c618 c18 c466 c601 c602 c624 c9 c10 c11 c509 c596 c621 c463 c507 c508
  exact sub28 M HN x0 hx0 hb0 hxa0 hxb0 x1 hx1 hb1 hxa1 hxb1 x2 hx2 hb2 hxa2 hxb2 x3 hx3 hb3 hxa3 hxb3 x4 hx4 hb4 hxa4 hxb4 x5 hx5 hb5 hxa5 hxb5 x7 hx7 hb7 hxa7 hxb7 x9 hx9 hb9 hxa9 hxb9 x11 hx11 hb11 hxa11 hxb11 x13 hx13 hb13 hxa13 hxb13 x14 hx14 hb14 hxa14 hxb14 x15 hx15 hb15 hxa15 hxb15 x16 hx16 hb16 hxa16 hxb16 x17 hx17 hb17 hxa17 hxb17 c6 c12 c462 c611 c612 c627 c20 c460 c595 c19 c21 c597 c605 c619 c512 c603 c604 c16 c17 c610 c628 c3 c4 c7 c2 c467 c622 c8 c461 c502 c505 c514 c609 c618 c18 c466 c601 c602 c624 c513 c599 c600 c613 c13 c14 c15 c598 c623 c9 c10 c11 c509 c596 c621
