import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134428
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134428

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445711995764211760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134428.wit (by decide +kernel)
