import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132970
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [8, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132970

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1295930569954693392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132970.wit (by decide +kernel)
