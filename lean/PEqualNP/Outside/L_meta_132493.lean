import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132493
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132493

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766746467925099936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132493.wit (by decide +kernel)
