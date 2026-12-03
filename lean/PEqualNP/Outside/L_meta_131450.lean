import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131450
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131450

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757328408082440191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131450.wit (by decide +kernel)
