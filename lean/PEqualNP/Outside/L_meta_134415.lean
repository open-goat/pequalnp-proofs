import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134415
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134415

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9410541258888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134415.wit (by decide +kernel)
