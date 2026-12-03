import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134787.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR/NOT circuit with a single NOT gate (exact SAT synthesis, family six_not_upper)
def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [9, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_134787.Helpers

theorem PEqualNP.Outside.L_meta_134787 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17940314296352820424 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134787.Helpers.circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134787.Helpers.circuit]
