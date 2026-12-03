import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134936
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134936

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14621741014699397120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134936.wit (by decide +kernel)
