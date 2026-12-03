import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131787
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131787

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441772013392498447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131787.wit (by decide +kernel)
