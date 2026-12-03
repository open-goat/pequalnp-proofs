import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132433
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132433

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17194931118384676799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132433.wit (by decide +kernel)
