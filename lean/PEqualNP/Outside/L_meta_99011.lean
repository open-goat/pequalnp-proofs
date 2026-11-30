import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99011
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [9, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.not, [16]⟩], 0⟩
end PEqualNP.Outside.L_meta_99011

theorem PEqualNP.Outside.L_meta_99011 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (73016475679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446743983513206752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99011.C0, ?_, by decide, ?_, 17, 11, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99011.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99011.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99011.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
