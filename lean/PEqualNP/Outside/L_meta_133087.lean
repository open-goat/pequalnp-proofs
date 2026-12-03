import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133087
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133087

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083959766736764072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133087.wit (by decide +kernel)
