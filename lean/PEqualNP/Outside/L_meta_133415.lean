import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133415
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133415

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144176262230296567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133415.wit (by decide +kernel)
