import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26251

def EN : List (ℕ × ℕ) :=
  [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (6, 9), (7, 9)]

def EF : List (Fin 10 × Fin 10) :=
  [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (6, 9), (7, 9)]

set_option maxRecDepth 4000000 in
theorem nocol : ¬ ∃ c : Fin 10 → Fin 3, ∀ p ∈ EF, c p.1 ≠ c p.2 := by
  decide +kernel

theorem mapBack : ∀ p ∈ EF, (p.1.val, p.2.val) ∈ EN := by
  decide +kernel

end PEqualNP.Outside.L_lib_26251

theorem PEqualNP.Outside.L_lib_26251 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact PEqualNP.Outside.L_lib_26251.nocol
    ⟨fun i => col i.val, fun p hp => hcol (p.1.val, p.2.val) (PEqualNP.Outside.L_lib_26251.mapBack p hp)⟩
