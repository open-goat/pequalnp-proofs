import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134528
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134528

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862196950961483005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134528.wit (by decide +kernel)
