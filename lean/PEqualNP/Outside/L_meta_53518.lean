import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

-- Circuit adapted from lean/PEqualNP/Outside/L_meta_23632.lean at
-- 1536394820645c3d0a0c28ba0557bd43ceceb69b by changing the twin-column multiplicities.
-- The donor credits L_meta_5469.lean and L_meta_5475.lean for the live-set search.
theorem PEqualNP.Outside.L_meta_53518 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816956 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [18, 14]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩,
    ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
