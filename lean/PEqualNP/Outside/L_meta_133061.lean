import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133061
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133061

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199955540490825856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133061.wit (by decide +kernel)
