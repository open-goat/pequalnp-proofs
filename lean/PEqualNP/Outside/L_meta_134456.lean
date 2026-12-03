import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_134456.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR circuit (annealing + exact suffix resynthesis, family six_mono_upper)
def circuit : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_134456.Helpers

theorem PEqualNP.Outside.L_meta_134456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (18368754481009059968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134456.Helpers.circuit, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_134456.Helpers.circuit]
