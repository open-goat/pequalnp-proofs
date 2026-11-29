import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_153.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 15 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_clb_153.Helpers

theorem PEqualNP.Outside.L_clb_153 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (379 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((379 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_153.Helpers.circuit, ?_, by decide, by decide, 15, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_153.Helpers.circuit]
