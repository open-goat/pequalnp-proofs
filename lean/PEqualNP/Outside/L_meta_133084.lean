import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133084
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [6]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133084

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167897705393966670 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133084.wit (by decide +kernel)
