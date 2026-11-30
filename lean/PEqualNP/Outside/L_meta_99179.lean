import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99179
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [5, 15]⟩,
    ⟨GateOp.or, [0, 16]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [9, 18]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.not, [20]⟩], 0⟩
end PEqualNP.Outside.L_meta_99179

theorem PEqualNP.Outside.L_meta_99179 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18825700913983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446723048985382080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99179.C0, ?_, by decide, ?_, 21, 15, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99179.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99179.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99179.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
