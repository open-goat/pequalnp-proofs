import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133010
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133010

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229572937395735564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133010.wit (by decide +kernel)
