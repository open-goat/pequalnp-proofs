import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58156_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def upperC : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 2] }, { op := GateOp.and, inputs := [1, 3] }, { op := GateOp.or, inputs := [1, 3] }, { op := GateOp.and, inputs := [2, 4] }, { op := GateOp.not, inputs := [5] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.and, inputs := [8, 10] }, { op := GateOp.or, inputs := [1, 11] }, { op := GateOp.and, inputs := [11, 12] }, { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.or, inputs := [9, 14] }, { op := GateOp.not, inputs := [16] }, { op := GateOp.and, inputs := [15, 17] }],
    output := 18 }

theorem upper_mono : FanInTwo upperC := by
  intro g hg
  simp only [upperC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58156_aux

theorem PEqualNP.Outside.L_meta_58156 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442165 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58156_aux.upperC, PEqualNP.Outside.L_meta_58156_aux.upper_mono, by decide, by decide +kernel⟩
