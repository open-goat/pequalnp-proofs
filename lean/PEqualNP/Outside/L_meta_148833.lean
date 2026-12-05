import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148833

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_148833

theorem PEqualNP.Outside.L_meta_148833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446654940253236974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_148833.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148833.wit], by decide, ?_⟩
  decide +kernel
