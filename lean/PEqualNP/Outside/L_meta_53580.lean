import PEqualNP.Defs.Represents

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def l53580Witness : Circuit :=
  ⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [19, 18]⟩
  ], 20⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem L_meta_53580 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (902957 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨l53580Witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [Monotone2, l53580Witness]

end PEqualNP.Outside
