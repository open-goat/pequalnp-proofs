import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99175
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.not, [16]⟩], 0⟩
end PEqualNP.Outside.L_meta_99175

theorem PEqualNP.Outside.L_meta_99175 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (94005380994559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446650068317547008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99175.C0, ?_, by decide, ?_, 17, 15, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99175.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99175.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99175.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
