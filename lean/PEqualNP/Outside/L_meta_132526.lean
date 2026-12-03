import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132526
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132526

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18325422109541531733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132526.wit (by decide +kernel)
