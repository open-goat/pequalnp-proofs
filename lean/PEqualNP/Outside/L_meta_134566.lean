import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134566
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

private theorem checkRows : ∀ a b c d e f : Bool,
    witness.eval [a,b,c,d,e,f] = (5909376555221709472 : Nat).testBit (tableIndex ![a,b,c,d,e,f]) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134566

open PEqualNP.Outside.L_meta_134566 in
theorem PEqualNP.Outside.L_meta_134566 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5909376555221709472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13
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
