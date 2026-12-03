import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133034
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133034

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410950028873990529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133034.wit (by decide +kernel)
