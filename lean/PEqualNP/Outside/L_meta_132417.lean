import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132417
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 13]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132417

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13378147201069922544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132417.wit (by decide +kernel)
