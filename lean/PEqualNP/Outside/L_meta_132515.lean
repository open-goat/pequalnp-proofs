import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132515
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132515

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838957879635978922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132515.wit (by decide +kernel)
