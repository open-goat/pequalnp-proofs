import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133432
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133432

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1069615505705098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133432.wit (by decide +kernel)
