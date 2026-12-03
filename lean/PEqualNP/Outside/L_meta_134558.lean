import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134558
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134558

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17370930216021528830 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134558.wit (by decide +kernel)
