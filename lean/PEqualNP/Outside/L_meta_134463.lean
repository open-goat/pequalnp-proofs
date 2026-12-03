import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134463
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134463

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8141629238551511176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134463.wit (by decide +kernel)
