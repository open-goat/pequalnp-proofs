import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134411
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134411

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743337923140849162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134411.wit (by decide +kernel)
