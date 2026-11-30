import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99157
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.and, [6, 11]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.and, [8, 14]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [7, 16]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.not, [18]⟩], 0⟩
end PEqualNP.Outside.L_meta_99157

theorem PEqualNP.Outside.L_meta_99157 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1251813088468926463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16186113673593356288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99157.C0, ?_, by decide, ?_, 19, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99157.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99157.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99157.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
