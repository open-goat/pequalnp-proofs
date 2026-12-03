import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133047
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133047

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264098200517492800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133047.wit (by decide +kernel)
