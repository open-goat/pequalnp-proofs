import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134210
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134210

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689354130799785992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134210.wit (by decide +kernel)
