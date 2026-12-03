import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133049
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133049

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14609900129700850210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133049.wit (by decide +kernel)
