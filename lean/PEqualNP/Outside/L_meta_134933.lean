import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134933
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134933

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901266282447096832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134933.wit (by decide +kernel)
