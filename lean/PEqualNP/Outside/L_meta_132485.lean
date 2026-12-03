import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132485
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132485

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996645733927783050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132485.wit (by decide +kernel)
