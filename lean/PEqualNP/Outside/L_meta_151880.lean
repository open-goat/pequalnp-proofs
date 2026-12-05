import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151880

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_151880

theorem PEqualNP.Outside.L_meta_151880 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72340177099489024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151880.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151880.wit], by decide, ?_⟩
  decide +kernel
