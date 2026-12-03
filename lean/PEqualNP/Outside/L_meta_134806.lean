import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134806
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134806

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427584718317004711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134806.wit (by decide +kernel)
