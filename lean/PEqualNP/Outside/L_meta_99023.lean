import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99023
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.and, [9, 15]⟩,
    ⟨GateOp.not, [15]⟩], 0⟩
end PEqualNP.Outside.L_meta_99023

theorem PEqualNP.Outside.L_meta_99023 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (240678006052294655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17917835691505545216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99023.C0, ?_, by decide, ?_, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99023.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99023.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99023.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
