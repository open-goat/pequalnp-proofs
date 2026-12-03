import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132502
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132502

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821099004318976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132502.wit (by decide +kernel)
