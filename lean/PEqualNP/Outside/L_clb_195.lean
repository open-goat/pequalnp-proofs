import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_195
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [7, 17]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [18, 19]⟩,
        ⟨GateOp.and, [18, 20]⟩,
        ⟨GateOp.or, [21, 23]⟩,
        ⟨GateOp.and, [22, 24]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_clb_195

theorem PEqualNP.Outside.L_clb_195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4701 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4701 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_195.C, ?_, by decide, by decide, 25, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_195.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
