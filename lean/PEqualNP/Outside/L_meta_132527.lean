import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132527
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132527

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620576912763014304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132527.wit (by decide +kernel)
