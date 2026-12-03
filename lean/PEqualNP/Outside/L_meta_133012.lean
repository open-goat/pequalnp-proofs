import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133012
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133012

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611767591745484229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133012.wit (by decide +kernel)
