import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134444
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134444

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564531952672165068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134444.wit (by decide +kernel)
