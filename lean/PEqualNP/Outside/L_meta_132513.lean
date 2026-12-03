import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132513
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132513

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3477958469200642048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132513.wit (by decide +kernel)
