import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132472
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132472

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132472 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11578946561236774540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132472.wit (by decide +kernel)
