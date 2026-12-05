import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148058

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_148058

theorem PEqualNP.Outside.L_meta_148058 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085191584293543935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_148058.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148058.wit], by decide, ?_⟩
  decide +kernel
