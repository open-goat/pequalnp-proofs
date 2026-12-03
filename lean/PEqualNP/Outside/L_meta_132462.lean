import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132462
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132462

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14423340939281891391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132462.wit (by decide +kernel)
