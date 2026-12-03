import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131588
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131588

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7234017921753476336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131588.wit (by decide +kernel)
