import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132504
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132504

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12749971609892183808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132504.wit (by decide +kernel)
