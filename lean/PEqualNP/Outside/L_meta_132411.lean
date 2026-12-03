import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132411
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132411

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527180724644610132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132411.wit (by decide +kernel)
