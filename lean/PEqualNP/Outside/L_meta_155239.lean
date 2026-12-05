import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155239

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_155239

theorem PEqualNP.Outside.L_meta_155239 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687727173815488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155239.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155239.wit], by decide, ?_⟩
  decide +kernel
