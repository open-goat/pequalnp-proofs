import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132376
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132376

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14472786600363401393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132376.wit (by decide +kernel)
