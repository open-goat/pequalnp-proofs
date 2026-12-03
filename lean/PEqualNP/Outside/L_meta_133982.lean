import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133982
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133982

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746991575124327592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133982.wit (by decide +kernel)
