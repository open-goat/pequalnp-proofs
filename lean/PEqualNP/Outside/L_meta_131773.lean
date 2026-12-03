import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131773
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131773

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131773 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18342189919558173957 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131773.wit (by decide +kernel)
