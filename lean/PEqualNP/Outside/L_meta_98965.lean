import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98965
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.not, [11]⟩], 0⟩
end PEqualNP.Outside.L_meta_98965

theorem PEqualNP.Outside.L_meta_98965 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (240678006052294655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18441339462956648584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98965.C0, ?_, by decide, ?_, 19, 18, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98965.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_98965.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_98965.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
