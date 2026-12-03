import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132425
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132425

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107701389427535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132425.wit (by decide +kernel)
