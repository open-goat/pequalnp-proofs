import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134399
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134399

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705755496279295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134399.wit (by decide +kernel)
