import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131805
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131805

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4336045190704835072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131805.wit (by decide +kernel)
