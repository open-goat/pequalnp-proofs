import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_165
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [5, 11]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [3, 13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 9]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [7, 19]⟩,
        ⟨GateOp.and, [18, 20]⟩,
        ⟨GateOp.and, [2, 17]⟩,
        ⟨GateOp.or, [21, 22]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_clb_165

theorem PEqualNP.Outside.L_clb_165 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (858 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((858 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_165.C, ?_, by decide, by decide, 16, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_165.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
