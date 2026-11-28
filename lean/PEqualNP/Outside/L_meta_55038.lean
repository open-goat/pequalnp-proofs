import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55038_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.and, inputs := [2, 4] }, { op := GateOp.or, inputs := [3, 6] }, { op := GateOp.or, inputs := [4, 6] }, { op := GateOp.or, inputs := [7, 8] }, { op := GateOp.or, inputs := [2, 9] }, { op := GateOp.not, inputs := [10] }, { op := GateOp.and, inputs := [3, 11] }, { op := GateOp.or, inputs := [5, 12] }, { op := GateOp.or, inputs := [13, 14] }, { op := GateOp.not, inputs := [15] }],
    output := 16 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55038_aux

theorem PEqualNP.Outside.L_meta_55038 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164119 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_55038_aux.upperC, PEqualNP.Outside.L_meta_55038_aux.upper_mono, by decide, by decide +kernel⟩
