import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_53513 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (816765 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [4, 19]⟩], 20⟩,
    ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
