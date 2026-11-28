import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58683_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [1, 3] }, { op := GateOp.or, inputs := [2, 3] }, { op := GateOp.and, inputs := [0, 5] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [1, 7] }, { op := GateOp.and, inputs := [4, 7] }, { op := GateOp.or, inputs := [5, 7] }, { op := GateOp.or, inputs := [9, 11] }, { op := GateOp.or, inputs := [10, 12] }, { op := GateOp.not, inputs := [13] }, { op := GateOp.and, inputs := [8, 13] }, { op := GateOp.or, inputs := [4, 14] }, { op := GateOp.or, inputs := [15, 16] }, { op := GateOp.and, inputs := [17, 18] }],
    output := 19 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58683_aux

theorem PEqualNP.Outside.L_meta_58683 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583230 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58683_aux.upperC, PEqualNP.Outside.L_meta_58683_aux.upper_mono, by decide, by decide +kernel⟩
