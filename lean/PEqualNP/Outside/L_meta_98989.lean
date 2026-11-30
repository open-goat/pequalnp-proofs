import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98989
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.and, [9, 11]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.and, [13, 5]⟩,
    ⟨GateOp.or, [0, 16]⟩,
    ⟨GateOp.and, [15, 4]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.not, [12]⟩], 0⟩
end PEqualNP.Outside.L_meta_98989

theorem PEqualNP.Outside.L_meta_98989 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6151740479777013759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446462508538440362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98989.C0, ?_, by decide, ?_, 20, 19, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98989.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_98989.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_98989.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
