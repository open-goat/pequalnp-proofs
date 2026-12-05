import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152400

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152400

theorem PEqualNP.Outside.L_meta_152400 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474908772250623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_152400.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152400.wit], by decide, ?_⟩
  decide +kernel
