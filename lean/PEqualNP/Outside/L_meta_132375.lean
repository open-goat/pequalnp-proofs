import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132375
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132375

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437737703114212339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132375.wit (by decide +kernel)
