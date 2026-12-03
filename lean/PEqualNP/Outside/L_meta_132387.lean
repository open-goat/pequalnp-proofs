import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132387
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132387

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9835992940307498055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132387.wit (by decide +kernel)
