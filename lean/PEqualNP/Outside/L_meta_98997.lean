import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98997
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.not, [13]⟩], 0⟩
end PEqualNP.Outside.L_meta_98997

theorem PEqualNP.Outside.L_meta_98997 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87506751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (3939025088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98997.C0, ?_, by decide, ?_, 14, 12, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98997.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_98997.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_98997.C0.gates[k]'h).inputs, a < 5 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
