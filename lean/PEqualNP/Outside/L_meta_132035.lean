import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132035
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132035

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70425898733172730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132035.wit (by decide +kernel)
