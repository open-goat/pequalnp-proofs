import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134447
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134447

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18303748257126412533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134447.wit (by decide +kernel)
