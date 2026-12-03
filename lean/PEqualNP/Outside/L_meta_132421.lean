import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132421
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132421

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70951111678199944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132421.wit (by decide +kernel)
