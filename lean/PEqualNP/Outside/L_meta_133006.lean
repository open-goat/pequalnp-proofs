import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133006
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133006

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159817321362483951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133006.wit (by decide +kernel)
