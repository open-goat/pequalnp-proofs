import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132503
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132503

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (273689699087604820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132503.wit (by decide +kernel)
