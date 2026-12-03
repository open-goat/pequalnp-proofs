import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134409
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134409

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13961459964217135360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134409.wit (by decide +kernel)
