import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132351
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [6]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132351

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677691897260161584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132351.wit (by decide +kernel)
