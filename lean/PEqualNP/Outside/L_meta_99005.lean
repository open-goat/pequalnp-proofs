import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99005

open PEqualNP.CircuitLowerBounds

def gs : List Gate :=
  [⟨.or, [0, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩,
   ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [9, 12]⟩]

lemma two (g : Gate) (hg : g ∈ gs) :
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma back : ∀ k : Fin gs.length, ∀ a ∈ (gs.get k).inputs, a < 5 + k.val := by decide

lemma first : ∀ x : Fin 5 → Bool, ((Circuit.mk gs 13).wires (List.ofFn x)).getD 11 false
    = (5578591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

lemma second : ∀ x : Fin 5 → Bool, ((Circuit.mk gs 13).wires (List.ofFn x)).getD 13 false
    = (3903381664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

end PEqualNP.Outside.L_meta_99005

theorem PEqualNP.Outside.L_meta_99005 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (5578591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (3903381664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨PEqualNP.Outside.L_meta_99005.gs, 13⟩, PEqualNP.Outside.L_meta_99005.two, by decide, ?_,
    11, 13, by decide, by decide, PEqualNP.Outside.L_meta_99005.first, PEqualNP.Outside.L_meta_99005.second⟩
  intro k g h a ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact PEqualNP.Outside.L_meta_99005.back ⟨k, hk⟩ a (by simpa using ha)
