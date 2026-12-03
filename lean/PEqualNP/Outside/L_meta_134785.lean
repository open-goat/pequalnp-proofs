import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134785.Helpers

open PEqualNP.CircuitLowerBounds

-- one explicit AND/OR/NOT circuit with a single NOT gate (exact SAT synthesis, family six_not_upper)
def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_134785.Helpers

theorem PEqualNP.Outside.L_meta_134785 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (11566264755211599874 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  refine ⟨PEqualNP.Outside.L_meta_134785.Helpers.circuit, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134785.Helpers.circuit]
