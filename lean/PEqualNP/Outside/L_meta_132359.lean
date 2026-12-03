import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132359
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132359

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132359 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12392515703484841984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132359.wit (by decide +kernel)
