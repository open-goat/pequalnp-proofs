import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132415
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132415

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212781193592625232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132415.wit (by decide +kernel)
