import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132428
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132428

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407599557081294663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132428.wit (by decide +kernel)
