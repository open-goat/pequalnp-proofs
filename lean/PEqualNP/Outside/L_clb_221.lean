import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_221
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [9, 11]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [5, 14]⟩,
        ⟨GateOp.or, [3, 12]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.or, [13, 17]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [4, 19]⟩,
        ⟨GateOp.or, [21, 23]⟩,
        ⟨GateOp.and, [20, 22]⟩,
        ⟨GateOp.or, [24, 25]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [26, 27]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_clb_221

theorem PEqualNP.Outside.L_clb_221 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 21 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (13740 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((13740 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_221.C, ?_, by decide, by decide, 28, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_221.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
