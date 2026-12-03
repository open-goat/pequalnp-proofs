import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134548
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (12442496616153006335 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134548

open PEqualNP.Outside.L_meta_134548 in
theorem PEqualNP.Outside.L_meta_134548 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12442496616153006335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
