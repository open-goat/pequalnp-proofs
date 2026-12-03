import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132479
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132479

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (713037579454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132479.wit (by decide +kernel)
