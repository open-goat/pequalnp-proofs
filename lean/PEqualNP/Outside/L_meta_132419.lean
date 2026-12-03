import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132419
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132419

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852469707428268544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132419.wit (by decide +kernel)
