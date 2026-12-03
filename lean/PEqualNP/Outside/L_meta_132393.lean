import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132393
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132393

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151337632326009032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132393.wit (by decide +kernel)
