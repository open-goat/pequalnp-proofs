import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132436
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132436

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148804316876292288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132436.wit (by decide +kernel)
