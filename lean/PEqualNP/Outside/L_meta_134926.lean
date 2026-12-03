import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134926
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134926

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048803392794109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134926.wit (by decide +kernel)
