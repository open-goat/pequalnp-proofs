import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132004
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132004

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528727242691047920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132004.wit (by decide +kernel)
