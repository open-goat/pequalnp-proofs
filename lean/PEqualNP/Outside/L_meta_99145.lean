import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99145
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.not, [18]⟩], 0⟩
end PEqualNP.Outside.L_meta_99145

theorem PEqualNP.Outside.L_meta_99145 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (8726819496738815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18420002854105284608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99145.C0, ?_, by decide, ?_, 19, 13, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99145.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99145.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99145.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
