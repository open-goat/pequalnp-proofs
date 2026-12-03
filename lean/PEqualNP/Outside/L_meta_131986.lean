import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131986
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131986

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868867128466784458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131986.wit (by decide +kernel)
