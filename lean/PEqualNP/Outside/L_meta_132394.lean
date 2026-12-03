import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132394
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (18254756217207442447 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132394

open PEqualNP.Outside.L_meta_132394 in
theorem PEqualNP.Outside.L_meta_132394 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254756217207442447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
