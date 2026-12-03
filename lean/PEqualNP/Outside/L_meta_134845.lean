import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134845
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17153873207768375263 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134845

open PEqualNP.Outside.L_meta_134845 in
theorem PEqualNP.Outside.L_meta_134845 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17153873207768375263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12
) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    exact checkRows _ _ _ _ _ _
