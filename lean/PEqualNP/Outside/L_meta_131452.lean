import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131452
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131452

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035216432312403140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131452.wit (by decide +kernel)
