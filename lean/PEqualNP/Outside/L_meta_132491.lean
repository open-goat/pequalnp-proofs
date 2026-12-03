import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132491
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132491

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15132025113402851498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132491.wit (by decide +kernel)
