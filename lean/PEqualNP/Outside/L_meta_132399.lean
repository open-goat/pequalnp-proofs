import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132399
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132399

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369629823691163903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132399.wit (by decide +kernel)
