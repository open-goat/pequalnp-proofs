import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134534
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (17149687373546063109 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134534

open PEqualNP.Outside.L_meta_134534 in
theorem PEqualNP.Outside.L_meta_134534 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149687373546063109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
