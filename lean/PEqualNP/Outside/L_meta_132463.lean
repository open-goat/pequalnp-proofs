import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132463
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132463

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6339946395579450248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132463.wit (by decide +kernel)
