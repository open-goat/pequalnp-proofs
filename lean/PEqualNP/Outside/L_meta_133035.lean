import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133035
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133035

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13901158494616147404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133035.wit (by decide +kernel)
