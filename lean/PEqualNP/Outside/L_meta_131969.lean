import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131969
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131969

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131969.wit (by decide +kernel)
