import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134392
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134392

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230381219662831616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134392.wit (by decide +kernel)
