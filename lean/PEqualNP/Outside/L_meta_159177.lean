import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159177

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.and, [4, 1]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159177

theorem PEqualNP.Outside.L_meta_159177 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (539025632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_159177.circ, PEqualNP.Outside.L_meta_159177.fan, ?_⟩
  decide
