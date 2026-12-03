import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132432
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132432

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254005306753020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132432.wit (by decide +kernel)
