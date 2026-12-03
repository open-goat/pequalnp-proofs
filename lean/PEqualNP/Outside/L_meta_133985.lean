import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133985
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133985

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229721347574526095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133985.wit (by decide +kernel)
