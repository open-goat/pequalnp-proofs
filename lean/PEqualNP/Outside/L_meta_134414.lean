import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134414
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134414

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690418486081748992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134414.wit (by decide +kernel)
