import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131768
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131768

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440622959329591520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131768.wit (by decide +kernel)
