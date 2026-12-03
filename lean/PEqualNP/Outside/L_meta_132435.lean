import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132435
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132435

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4334780784918456552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132435.wit (by decide +kernel)
