import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158815

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_158815

theorem PEqualNP.Outside.L_meta_158815 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450605877883135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_158815.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158815.wit], by decide, ?_⟩
  decide +kernel
