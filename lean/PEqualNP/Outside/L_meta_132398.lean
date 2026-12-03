import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132398
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (13811005691533426828 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_132398

open PEqualNP.Outside.L_meta_132398 in
theorem PEqualNP.Outside.L_meta_132398 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13811005691533426828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
