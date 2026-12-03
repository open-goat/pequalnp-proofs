import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132961
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132961

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47294169916114380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132961.wit (by decide +kernel)
