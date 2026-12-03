import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134793
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134793

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377742280177662907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134793.wit (by decide +kernel)
